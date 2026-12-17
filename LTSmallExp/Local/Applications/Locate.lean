import LTSmallExp.Local.Applications.Small
import LTSmallExp.Disks.Loc
import LTSmallExp.Local.Separation.Incompat

/-!
# (locate) and (first) (paper, lines 1009–1057)

**(extra) from the gain of `Π`.** If (locate) fails, the reduction applies to `ℬ = 𝒫 + εΠ` and
gives a local problem `Z` for `𝒞 = λℬ + ζ𝒟(·, Z)` with `λ > (1 + εa)/(1 + ε)`. Deleting the cores
of a set `J` costs at least `(λ - ζ) Σ_{i ∈ J} 𝒫(C_i)` in the price part, and gains at least
`(1 - o(a)) p_i^r` in `Π` per good site (`GoodSites.tmplInf_gain`). Since
`λ(1 + ε(1 - o(a))) - ζ ≥ 1 + 3εa/8`, this is (extra):
`Σ_{i ∈ J} p_i^r + e^{-3H₀} m₊ - e^{-F₀/2} m₋ ≤ 𝒞(Z) - 𝒞(Z - Σ_{i ∈ J} C_i)`.

**The moment bound.** (extra) for all `J` contradicts Lemma `incompat`, so for small `g`
`M_n(V) ≤ λ₀ (𝒫(V) + ε Π(V))` with `λ₀ = (1 + εa)/(1 + ε)` (`moment_le_locate`), where `Π` is
the minorant of `𝒜` with Lipschitz constant `B = g^{-6}` (`tmplInf`).

**(locate), (first).** `Π ≤ 𝒜` gives (locate) (`locate_aux`). Under the near-equality
`M_∞(V) ≥ (1 - εa) 𝒫(V)`, (locate) with slack `εa𝒫(V)` gives `𝒫(V) - Σ t_i^r ≤ 6a 𝒫(V)`;
discarding the templates with `𝒫(Y_i) > (1 + a^{1/2}) t_i^r`, of total weight at most
`6a^{1/2} 𝒫(V)`, gives (first) with `C = 12` (`first_aux`).

Constants: `ε = e^{-F₀}`, `a = e^{-J}`, `ζ = εa/8`, `B = g^{-6}`, `β = εB`; the local cores of
Lemma `loc` are taken with `ν' = min(ν/2, ν₀, 1/10)`, `ν₀` from Lemma `incompat`. The paper's
condition `b < b_*/4` is not needed: `b ≤ b_*` suffices.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos r_pos)

variable {g : ℝ}

section Extra

variable {bL csep ν' : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}

/-- For `2d < csep` the core disks are pairwise disjoint. -/
theorem localCores_ball_disjoint (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hsep : 2 * Disks.coreRad bL g < csep) (s : Finset (Fin m)) :
    (s : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) (Disks.coreRad bL g) :=
  fun i _ j _ hij => ball_disjoint_ball (by linarith [hc.sep i j hij])

theorem sum_coreAt_le (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hsep : 2 * Disks.coreRad bL g < csep) (hZ0 : ∀ y, 0 ≤ Z y) (s : Finset (Fin m)) (y : Plane) :
    ∑ i ∈ s, coreAt g bL Z x i y ≤ Z y :=
  sum_indicator_le s _ (localCores_ball_disjoint hc hsep s) hZ0 y

theorem sum_coreAt_nonneg (hZ0 : ∀ y, 0 ≤ Z y) (s : Finset (Fin m)) (y : Plane) :
    0 ≤ (∑ i ∈ s, coreAt g bL Z x i) y := by
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => Disks.core_nonneg hZ0 _ _ y

theorem isPot_sub_cores (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hsep : 2 * Disks.coreRad bL g < csep) (hZ : IsPot g Z) (s : Finset (Fin m)) :
    IsPot g (Z - ∑ i ∈ s, coreAt g bL Z x i) :=
  hZ.sub_of_le (Disks.isPot_finset_sum s fun i _ => Disks.isPot_core hZ _ _) fun y => by
    rw [Finset.sum_apply]; exact sum_coreAt_le hc hsep hZ.nonneg s y

/-- The cores of `s` carry their prices: `Σ_{i ∈ s} 𝒫(C_i) ≤ 𝒫(Z) - 𝒫(Z - Σ_{i ∈ s} C_i)`. -/
theorem sum_price_coreAt_le (hg : 0 < g) (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hsep : 2 * Disks.coreRad bL g < csep) (hZ : IsPot g Z) (s : Finset (Fin m)) :
    ∑ i ∈ s, price g (coreAt g bL Z x i) ≤
      price g Z - price g (Z - ∑ i ∈ s, coreAt g bL Z x i) := by
  have hZ' := isPot_sub_cores hc hsep hZ s
  have hdisj := localCores_ball_disjoint hc hsep s
  have h := sum_price_indicator_sub_le hg hZ hZ'
    (fun y => sub_le_self _ (sum_coreAt_nonneg hZ.nonneg s y)) s
    (fun i => ball (x i) (Disks.coreRad bL g)) (fun _ => measurableSet_ball) hdisj
  have hzero : ∀ i ∈ s, (ball (x i) (Disks.coreRad bL g)).indicator
      (Z - ∑ j ∈ s, coreAt g bL Z x j) = 0 := by
    intro i hi
    ext y
    by_cases hy : y ∈ ball (x i) (Disks.coreRad bL g)
    · rw [Set.indicator_of_mem hy]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_]
      · rw [coreAt_apply, Set.indicator_of_mem hy, sub_self]
      · rw [coreAt_apply, Set.indicator_of_notMem]
        exact Set.disjoint_left.1 (hdisj hi hj hji.symm) hy
    · rw [Set.indicator_of_notMem hy]; rfl
  calc ∑ i ∈ s, price g (coreAt g bL Z x i)
      = ∑ i ∈ s, (price g ((ball (x i) (Disks.coreRad bL g)).indicator Z) -
          price g ((ball (x i) (Disks.coreRad bL g)).indicator
            (Z - ∑ j ∈ s, coreAt g bL Z x j))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hzero i hi, price_eq_zero_of_ae hg (ae_eq_refl _), sub_zero]
        rfl
    _ ≤ _ := h

theorem admissible_coreAt (hg : 0 < g) (hZ : IsPot g Z) (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hν'1 : ν' ≤ 1 / 10) (i : Fin m) : Admissible g (coreAt g bL Z x i) :=
  (Disks.isPot_core hZ (x i) (Disks.coreRad bL g)).admissible fun h0 => by
    have h1 := price_eq_zero_of_ae hg h0
    have h2 := (abs_le.1 (hc.price i)).1
    change price g (coreAt g bL Z x i) = 0 at h1
    change -ν' ≤ price g (coreAt g bL Z x i) - 1 at h2
    linarith

/-- The coefficient of a good site: `λ(1 + ε(1 - η)) - ζ ≥ 1 + 3εa/8`. -/
theorem good_coeff {ε a lam ζ η : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hlam : (1 + ε * a) / (1 + ε) < lam) (hζ : ζ ≤ ε * a / 8) (hη : η ≤ a / 4) :
    1 + 3 * (ε * a) / 8 ≤ lam - ζ + lam * ε * (1 - η) := by
  set D := 1 + ε * (1 - η) with hD
  have hη1 : η ≤ 1 / 4 := by linarith
  have hD0 : 0 < D := by
    have : 0 ≤ ε * (1 - η) := mul_nonneg hε0.le (by linarith)
    linarith
  have h1 : (1 + ε * a / 2) * (1 + ε) ≤ (1 + ε * a) * D := by
    have e : (1 + ε * a) * D - (1 + ε * a / 2) * (1 + ε) =
        ε * ((a / 2 - η) + ε * a * (1 / 2 - η)) := by rw [hD]; ring
    have e2 : 0 ≤ ε * ((a / 2 - η) + ε * a * (1 / 2 - η)) :=
      mul_nonneg hε0.le (add_nonneg (by linarith)
        (mul_nonneg (mul_nonneg hε0.le ha0.le) (by linarith)))
    linarith
  have h2 : 1 + ε * a / 2 ≤ (1 + ε * a) / (1 + ε) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    exact h1
  have h3 : (1 + ε * a) / (1 + ε) * D ≤ lam * D := mul_le_mul_of_nonneg_right hlam.le hD0.le
  have h4 : lam - ζ + lam * ε * (1 - η) = lam * D - ζ := by rw [hD]; ring
  rw [h4]
  linarith

/-- The bookkeeping of (extra): other sites cost at most `e^{-F₀/2}` each, good sites gain at
least `e^{-3H₀}` each. -/
theorem extra_arith {ε a lam ζ η SG SO SJ dP dPi nG nO e₁ e₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hlam : (1 + ε * a) / (1 + ε) < lam) (hζ0 : 0 ≤ ζ)
    (hζ : ζ ≤ ε * a / 8) (hη : η ≤ a / 4) (hO : ε + ζ ≤ e₂) (hGd : e₁ ≤ ε * a / 8)
    (hSJ : SJ = SG + SO) (hSG2 : nG / 2 ≤ SG) (hSO1 : SO ≤ nO) (hSO0 : 0 ≤ SO) (hnG : 0 ≤ nG)
    (hnO : 0 ≤ nO) (hP : SJ ≤ dP) (hPi : (1 - η) * SG ≤ dPi) :
    SJ + (e₁ * nG - e₂ * nO) ≤ (lam - ζ) * dP + lam * ε * dPi := by
  have hεa0 : 0 < ε * a := mul_pos hε0 ha0
  have hlow : 1 / 2 ≤ (1 + ε * a) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hlow' : 1 - ε ≤ (1 + ε * a) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hεa : ε * a ≤ 1 := by nlinarith
  have hlz : 0 ≤ lam - ζ := by linarith
  have hSG0 : 0 ≤ SG := by linarith
  have i1 : (lam - ζ) * SJ ≤ (lam - ζ) * dP := mul_le_mul_of_nonneg_left hP hlz
  have i2 : lam * ε * ((1 - η) * SG) ≤ lam * ε * dPi :=
    mul_le_mul_of_nonneg_left hPi (mul_nonneg (by linarith) hε0.le)
  have hc' := good_coeff hε0 ha0 ha1 hlam hζ hη
  have i3 : SO - e₂ * nO ≤ (lam - ζ) * SO := by
    have e1 : (1 - lam + ζ) * SO ≤ (ε + ζ) * SO :=
      mul_le_mul_of_nonneg_right (by linarith) hSO0
    have e2 : (ε + ζ) * SO ≤ (ε + ζ) * nO := mul_le_mul_of_nonneg_left hSO1 (by linarith)
    have e3 : (ε + ζ) * nO ≤ e₂ * nO := mul_le_mul_of_nonneg_right hO hnO
    have e4 : (lam - ζ) * SO = SO - (1 - lam + ζ) * SO := by ring
    linarith
  have i4 : SG + e₁ * nG ≤ (lam - ζ + lam * ε * (1 - η)) * SG := by
    have e1 : 3 * (ε * a) / 8 * SG ≤ (lam - ζ + lam * ε * (1 - η) - 1) * SG :=
      mul_le_mul_of_nonneg_right (by linarith) hSG0
    have e2 : 3 * (ε * a) / 8 * (nG / 2) ≤ 3 * (ε * a) / 8 * SG :=
      mul_le_mul_of_nonneg_left hSG2 (by positivity)
    have e3 : e₁ * nG ≤ ε * a / 8 * nG := mul_le_mul_of_nonneg_right hGd hnG
    have e4 : ε * a / 8 * nG ≤ 3 * (ε * a) / 8 * (nG / 2) := by
      have := mul_nonneg hεa0.le hnG
      linarith
    have e5 : (lam - ζ + lam * ε * (1 - η) - 1) * SG =
        (lam - ζ + lam * ε * (1 - η)) * SG - SG := by ring
    linarith
  have e5 : (lam - ζ) * SJ + lam * ε * ((1 - η) * SG) =
      (lam - ζ) * SO + (lam - ζ + lam * ε * (1 - η)) * SG := by rw [hSJ]; ring
  linarith

/-- **(extra) from the gain** (paper, lines 1028–1050): for the local problem of
`𝒞 = λ(𝒫 + εΠ) + ζ𝒟(·, Z)` with `λ > (1 + εa)/(1 + ε)`, inequality (extra) holds for every set of
cores. -/
theorem extra_of_gain (hg : 0 < g) (hg1 : g ≤ 1 / 10) {ν b c₁ B ε a lam ζ : ℝ}
    (hZ : IsPot g Z) (hc : Disks.LocalCores g ν' bL csep Z m x)
    (hν'0 : 0 ≤ ν') (hν'1 : ν' ≤ 1 / 10) (hν : 2 * ν' ≤ ν) (hb : b ≤ bL)
    (hc₁ : 0 < c₁) (hL1 : c₁ / g ≤ L1 g) (hgg : g ^ (-(2 * g)) ≤ 2)
    (hsmall : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g) (hB : 1 ≤ g ^ 6 * B)
    (hB0 : 0 < B) (hA : 1 ≤ Scales.A g) (hd1 : Disks.coreRad bL g ≤ 1)
    (hsep : 2 * Disks.coreRad bL g < csep)
    (hcol : 10 * Scales.A g * Real.exp (3 * Scales.T g) ≤ Real.exp (100 * Scales.T g))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hlam : (1 + ε * a) / (1 + ε) < lam) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ ε * a / 8)
    (hη : gainErr g B ≤ a / 4) (hO : ε + ζ ≤ Real.exp (-(Scales.F₀ g / 2)))
    (hGd : Real.exp (-(3 * Scales.H₀ g)) ≤ ε * a / 8) (J : Finset (Fin m)) :
    Extra g bL (fun Y => lam * (price g Y + ε * tmplInf g ν b B Y) + ζ * priceDist g Y Z)
      Z x J := by
  classical
  set Z' := Z - ∑ i ∈ J, coreAt g bL Z x i with hZ'
  set G := J.filter (IsGood g bL Z x) with hG
  set O := J.filter fun i => ¬ IsGood g bL Z x i with hO'
  set η := gainErr g B with hηdef
  set P : Fin m → ℝ := fun i => poleAt g bL Z x i ^ r g with hP
  have hZ'p : IsPot g Z' := isPot_sub_cores hc hsep hZ J
  have hZ'Z : ∀ y, Z' y ≤ Z y := fun y => sub_le_self _ (sum_coreAt_nonneg hZ.nonneg J y)
  have hD : priceDist g Z' Z = price g Z - price g Z' := by
    rw [priceDist_comm]
    exact priceDist_eq_sub_of_le hg hZ.nonneg hZ.memLp hZ'p.nonneg hZ'p.memLp hZ'Z
  simp only [Extra, extraErr]
  rw [priceDist_self, hD]
  -- the price part
  have hF1 := sum_price_coreAt_le hg hc hsep hZ J
  have hF2 : ∑ i ∈ J, P i ≤ ∑ i ∈ J, price g (coreAt g bL Z x i) :=
    Finset.sum_le_sum fun i _ => pole_rpow_le_price hg (admissible_coreAt hg hZ hc hν'1 i)
  -- the gain part
  have hgood : GoodSites g bL Z x G :=
    ⟨hA, hd1, hc.pole_pos, hc.pole_le_one, fun i hi => (Finset.mem_filter.1 hi).2⟩
  have hgain := hgood.tmplInf_gain (ν := ν) (b := b) hg hg1 hZ hc hν'0 hν'1 hν hb hc₁ hL1 hgg
    hsmall hB hB0 hcol
  have hmono : tmplInf g ν b B Z' ≤ tmplInf g ν b B (Z - ∑ i ∈ G, coreAt g bL Z x i) := by
    refine tmplInf_mono hg hB0.le (hgood.isPot_deleted hZ) hZ'p fun y => ?_
    simp only [hZ', Pi.sub_apply, Finset.sum_apply]
    have : ∑ i ∈ G, coreAt g bL Z x i y ≤ ∑ i ∈ J, coreAt g bL Z x i y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => Disks.core_nonneg hZ.nonneg _ _ y
    linarith
  -- bounds on the weights
  have hP1 : ∀ i, P i ≤ 1 := fun i =>
    Real.rpow_le_one (hc.pole_pos i).le (hc.pole_le_one i) (r_pos hg).le
  have hP2 : ∀ i, 1 / 2 ≤ P i := fun i =>
    one_half_le_rpow_pole (hc.pole_pos i) (hc.pole_le_one i) (hc.log_pole i) (by linarith)
  set SG := ∑ i ∈ G, P i with hSG
  set SO := ∑ i ∈ O, P i with hSO
  have hSJ : ∑ i ∈ J, P i = SG + SO := (Finset.sum_filter_add_sum_filter_not J _ _).symm
  have hSG2 : (G.card : ℝ) / 2 ≤ SG := by
    have := Finset.sum_le_sum fun i (_ : i ∈ G) => hP2 i
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hSO1 : SO ≤ O.card := by
    have := Finset.sum_le_sum fun i (_ : i ∈ O) => hP1 i
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  have hSO0 : 0 ≤ SO := Finset.sum_nonneg fun i _ => by linarith [hP2 i]
  have e6 : lam * (price g Z + ε * tmplInf g ν b B Z) + ζ * 0 -
      (lam * (price g Z' + ε * tmplInf g ν b B Z') + ζ * (price g Z - price g Z')) =
      (lam - ζ) * (price g Z - price g Z') +
        lam * ε * (tmplInf g ν b B Z - tmplInf g ν b B Z') := by ring
  rw [e6]
  change ∑ i ∈ J, P i + (Real.exp (-(3 * Scales.H₀ g)) * G.card -
    Real.exp (-(Scales.F₀ g / 2)) * O.card) ≤ _
  exact extra_arith hε0 hε1 ha0 ha1 hlam hζ0 hζ hη hO hGd hSJ hSG2 hSO1 hSO0
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hF2.trans hF1) (by linarith)

end Extra

/-! ### The moment bound -/

section Moment

/-- One step of the proof of (locate) for fixed small `g`: if `M_n(V) > λ₀ (𝒫(V) + εΠ(V))`, the
reduction gives a local problem for which (extra) holds for every set of cores
(`extra_of_gain`), contradicting Lemma `incompat`. -/
theorem moment_le_of_smallG {ν ν' bL b csep cmax c₁ C₀ : ℝ} (hS : SmallG g ν bL csep c₁ C₀)
    (hc₁ : 0 < c₁) (hC₀ : 0 < C₀)
    (hmom : ∀ (n : ℕ∞) (X : Plane → ℝ), IsPot g X → moment n g X ≤ C₀ * price g X)
    (hν'0 : 0 ≤ ν') (hν'1 : ν' ≤ 1 / 10) (hν : 2 * ν' ≤ ν) (hb : b ≤ bL)
    (hloc : ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∃ (m : ℕ) (x : Fin m → Plane), Disks.LocalCores g ν' bL csep Z m x ∧
          ∃ i, cmax ≤ pole (Disks.core Z (x i) (Disks.coreRad bL g)))
    (hinc : ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∀ (m : ℕ) (x : Fin m → Plane), Disks.LocalCores g ν' bL csep Z m x →
          (∃ i, cmax ≤ pole (Disks.core Z (x i) (Disks.coreRad bL g))) →
          ¬ ∀ (J : Finset (Fin m)) (y : Plane),
              (∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) → Extra g bL Cs Z x J)
    (n : ℕ) {V : Plane → ℝ} (hV : IsPot g V) :
    moment n g V ≤ (1 + Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g)) /
        (1 + Real.exp (-Scales.F₀ g)) *
        (price g V + Real.exp (-Scales.F₀ g) * tmplInf g ν b (g ^ 6)⁻¹ V) := by
  set ε := Real.exp (-Scales.F₀ g) with hεdef
  set a := Real.exp (-Scales.J g) with hadef
  set B : ℝ := (g ^ 6)⁻¹ with hBdef
  have hg := hS.pos
  have hg1 : g ≤ 1 := by linarith [hS.le]
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_pos_of_pos hg _).le)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_pos_of_pos hg _).le)
  have hB0 : 0 < B := by positivity
  have hB : 1 ≤ g ^ 6 * B := by rw [hBdef, mul_inv_cancel₀ (by positivity)]
  set ζ := ε * a / 8 with hζdef
  have hζ0 : 0 < ζ := by positivity
  have hζε : ζ ≤ ε := by rw [hζdef]; nlinarith
  have hβ1 : ε * B < 1 := hS.beta_lt
  have heps : C₀ * (ε * B) + ε ≤ g ^ 10 := hS.eps_le
  have hη : gainErr g B ≤ a / 4 := hS.gainErr_le
  have hO : ε + ζ ≤ Real.exp (-(Scales.F₀ g / 2)) := by
    have : 2 * ε ≤ Real.exp (-(Scales.F₀ g / 2)) := hS.other
    linarith
  have hGd : Real.exp (-(3 * Scales.H₀ g)) ≤ ε * a / 8 := hS.good
  by_contra hfail
  rw [not_le] at hfail
  obtain ⟨lam, hlam, hlamC, _L, Z, hZ⟩ := reduction_of_lt hg hg1 n (Λ := Unit) (fun _ _ => ())
    (fun _ X => price g X + ε * tmplInf g ν b B X) (β := ε * B) (ζ := ζ) (C := C₀) hζ0
    (by positivity) hβ1
    (fun k hk _ X hX => by
      rw [price_rescale hk 0 hX.nonneg, tmplInf_rescale hg hB0.le hk hX]
      ring)
    (fun _ Y₁ Y₂ hY₁ hY₂ => by
      have h := abs_tmplInf_sub_le (ν := ν) (b := b) hg hB0.le hY₁ hY₂
      have e : price g Y₁ + ε * tmplInf g ν b B Y₁ - price g Y₁ -
          (price g Y₂ + ε * tmplInf g ν b B Y₂ - price g Y₂) =
          ε * (tmplInf g ν b B Y₁ - tmplInf g ν b B Y₂) := by ring
      rw [e, abs_mul, abs_of_pos hε0, mul_assoc]
      exact mul_le_mul_of_nonneg_left h hε0.le)
    (fun _ => by
      rw [price_eq_zero_of_ae hg (ae_eq_refl _), tmplInf_zero hg hB0.le]
      ring)
    (fun _ X hX => by
      have h1 := hmom n X hX
      have h2 := mul_nonneg (mul_nonneg hC₀.le hε0.le) (tmplInf_nonneg (ν := ν) (b := b) hg hB0.le hX)
      linarith)
    ⟨(), V, hV, hfail⟩
  have hlow : 1 - ε ≤ (1 + ε * a) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_pos hε0 ha0]
  have hεle : max (lam * (ε * B) + ζ) (1 - lam) ≤ g ^ 10 := by
    have h1 : lam * (ε * B) ≤ C₀ * (ε * B) :=
      mul_le_mul_of_nonneg_right hlamC (by positivity)
    have h2 : 0 ≤ C₀ * (ε * B) := by positivity
    exact max_le (by linarith) (by linarith)
  obtain ⟨m, x, hcores, hmax⟩ := hloc n _ lam _ Z hZ hεle
  exact hinc n _ lam _ Z hZ hεle m x hcores hmax fun J _ _ =>
    extra_of_gain hg hS.le hZ.admissible.isPot hcores hν'0 hν'1 hν hb hc₁ hS.L1_ge hS.rpow_le
      hS.small hB hB0 hS.A_ge hS.rad_le hS.rad_sep hS.collar hε0 hε1 ha0 ha1 hlam hζ0.le le_rfl
      hη hO hGd J

/-- **The moment bound behind (locate)** (paper, lines 1012–1050): for small `g`,
`M_n(V) ≤ λ₀ (𝒫(V) + ε Π(V))` for all potentials `V`, with `λ₀ = (1 + εa)/(1 + ε)`. -/
theorem moment_le_locate : ∃ bL : ℝ, 0 < bL ∧ ∀ b : ℝ, b ≤ bL → ∀ ν : ℝ, 0 < ν →
    ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (V : Plane → ℝ), IsPot g V →
      moment n g V ≤ (1 + Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g)) /
        (1 + Real.exp (-Scales.F₀ g)) *
        (price g V + Real.exp (-Scales.F₀ g) * tmplInf g ν b (g ^ 6)⁻¹ V) := by
  obtain ⟨bL, csep, cmax, hbL, hcsep, hcmax, hloc⟩ := Disks.loc
  obtain ⟨ν₀, hν₀, hinc⟩ := incompat_of_le hbL hcsep hcmax
  obtain ⟨c₁, C₁, hc₁, hC₁, hL1⟩ := LTFixedRank.L1_bounds
  obtain ⟨C₀, hC₀, hmom⟩ := moment_le_price
  refine ⟨bL, hbL, fun b hb ν hν => ?_⟩
  set ν' := min (min (ν / 2) ν₀) (1 / 10) with hν'
  have hν'0 : 0 < ν' := lt_min (lt_min (by linarith) hν₀) (by norm_num)
  have hν'1 : ν' ≤ 1 / 10 := min_le_right _ _
  have hν'2 : 2 * ν' ≤ ν := by
    have : ν' ≤ ν / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hν'ν₀ : ν' ≤ ν₀ := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [eventually_smallG hν hbL hcsep hc₁ hC₁ hC₀.le hL1, hloc ν' hν'0, hinc,
    self_mem_nhdsWithin] with g hS hlocg hincg (hg : 0 < g)
  intro n V hV
  exact moment_le_of_smallG hS hc₁ hC₀ (hmom g hg (by linarith [hS.le])) hν'0.le hν'1 hν'2 hb
    hlocg (hincg ν' hν'ν₀) n hV

end Moment

/-! ### (locate) and (first) -/

section Outputs

theorem PackedFam.sum_price_le_price {V : Plane → ℝ} {ν b : ℝ} {κ : Type*} [Fintype κ]
    {Y : κ → Plane → ℝ} {c : κ → Plane} {t : κ → ℝ} (hg : 0 < g) (hV : IsPot g V)
    (h : PackedFam g ν b V Y c t) : ∑ i, price g (Y i) ≤ price g V := by
  have hY : ∀ i, IsPot g (Y i) := fun i => (h.template i).isPot hg (h.t_pos i)
  have hS : IsPot g (∑ i, Y i) := Disks.isPot_finset_sum _ fun i _ => hY i
  calc ∑ i, price g (Y i) ≤ price g (∑ i, Y i) := sum_price_le_price_sum hg _ hY
    _ ≤ price g V := price_mono hg hS.nonneg hV.memLp hV.nonneg
        (fun y => by rw [Finset.sum_apply]; exact h.sum_le y) hS.measurable.aestronglyMeasurable

/-- A sublist of a packed list, as a packed list, with its labels. -/
theorem PackedList.exists_sub {V : Plane → ℝ} {ν b : ℝ} {m : ℕ} {Y : Fin m → Plane → ℝ}
    {c : Fin m → Plane} {t : Fin m → ℝ} (h : PackedList g ν b V m Y c t) (s : Finset (Fin m)) :
    ∃ (m' : ℕ) (Y' : Fin m' → Plane → ℝ) (c' : Fin m' → Plane) (t' : Fin m' → ℝ),
      PackedList g ν b V m' Y' c' t' ∧ ∑ i, t' i ^ r g = ∑ i ∈ s, t i ^ r g ∧
      ∀ i, ∃ j ∈ s, Y' i = Y j ∧ t' i = t j := by
  set e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, (fun i : s => Y i) ∘ e, (fun i : s => c i) ∘ e,
    (fun i : s => t i) ∘ e, ((h.fam.restrict s).comp_equiv e).list, ?_,
    fun i => ⟨e i, (e i).2, rfl, rfl⟩⟩
  exact (Equiv.sum_comp e (fun i : s => t i ^ r g)).trans
    (Finset.sum_coe_sort s (fun i => t i ^ r g))

/-- **(locate)** (paper, lines 1019–1022), with the supremum `𝒜(V)` replaced by a packed list
up to a slack `κ`. -/
theorem locate_aux : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b < b₁ → ∃ ν₁ : ℝ, 0 < ν₁ ∧
    ∀ ν : ℝ, 0 < ν → ν < ν₁ → ∀ᶠ g in 𝓝[>] 0, ∀ V : Plane → ℝ, IsPot g V → ∀ κ : ℝ, 0 < κ →
      ∃ m : ℕ, ∃ Y : Fin m → Plane → ℝ, ∃ c : Fin m → Plane, ∃ t : Fin m → ℝ,
        PackedList g ν b V m Y c t ∧
        momentSum ⊤ g V ≤ ENNReal.ofReal
          ((1 + Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g)) / (1 + Real.exp (-Scales.F₀ g)) *
              (price g V + Real.exp (-Scales.F₀ g) * ∑ i, t i ^ r g) + κ) := by
  obtain ⟨bL, hbL, h⟩ := moment_le_locate
  refine ⟨bL, hbL, fun b _ hb => ⟨1, one_pos, fun ν hν _ => ?_⟩⟩
  filter_upwards [h b hb.le ν hν, self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  intro V hV κ hκ
  set ε := Real.exp (-Scales.F₀ g) with hεdef
  set a := Real.exp (-Scales.J g) with hadef
  set lam₀ := (1 + ε * a) / (1 + ε) with hlam₀
  have hε0 : 0 < ε := Real.exp_pos _
  have hlam0 : 0 < lam₀ := by positivity
  obtain ⟨m, Y, c, t, hpk, hlt⟩ := exists_lt_tmplSup (g := g) (ν := ν) (b := b) hV.nonneg
    (δ := κ / (lam₀ * ε)) (by positivity)
  refine ⟨m, Y, c, t, hpk, momentSum_top_le_of_moment_le hg0 hV fun n => ?_⟩
  have h1 := hg n V hV
  have h2 := tmplInf_le_tmplSup (ν := ν) (b := b) (B := (g ^ 6)⁻¹) hg0 (by positivity) hV
  have h3 : lam₀ * (ε * (κ / (lam₀ * ε))) = κ := by
    have hl : lam₀ ≠ 0 := hlam0.ne'
    have he : ε ≠ 0 := hε0.ne'
    field_simp
  calc moment n g V ≤ lam₀ * (price g V + ε * tmplInf g ν b (g ^ 6)⁻¹ V) := h1
    _ ≤ lam₀ * (price g V + ε * (∑ i, t i ^ r g + κ / (lam₀ * ε))) := by
        gcongr
        linarith
    _ = lam₀ * (price g V + ε * ∑ i, t i ^ r g) + lam₀ * (ε * (κ / (lam₀ * ε))) := by ring
    _ = lam₀ * (price g V + ε * ∑ i, t i ^ r g) + κ := by rw [h3]

/-- The bookkeeping of (first): from (locate) with slack `εa𝒫` and `M ≥ (1 - εa) 𝒫`,
`𝒫 - Σ t_i^r ≤ 6a 𝒫`. -/
theorem first_arith {ε a P S : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ha0 : 0 < a) (hP : 0 < P)
    (h : (1 - ε * a) * P ≤ (1 + ε * a) / (1 + ε) * (P + ε * S) + ε * a * P) :
    P - S ≤ 6 * a * P := by
  have hq : (1 + ε * a) / (1 + ε) * (1 + ε) = 1 + ε * a :=
    div_mul_cancel₀ _ (by positivity : (1 : ℝ) + ε ≠ 0)
  have h1 : (1 - ε * a) * P * (1 + ε) ≤ (1 + ε * a) * (P + ε * S) + ε * a * P * (1 + ε) := by
    have := mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ 1 + ε)
    calc (1 - ε * a) * P * (1 + ε)
        ≤ ((1 + ε * a) / (1 + ε) * (P + ε * S) + ε * a * P) * (1 + ε) := this
      _ = (1 + ε * a) / (1 + ε) * (1 + ε) * (P + ε * S) + ε * a * P * (1 + ε) := by ring
      _ = (1 + ε * a) * (P + ε * S) + ε * a * P * (1 + ε) := by rw [hq]
  have h2 : ε * ((1 - 3 * a - 2 * ε * a) * P) ≤ ε * ((1 + ε * a) * S) := by linarith
  have h3 := le_of_mul_le_mul_left h2 hε0
  have h4 : (1 + ε * a) * ((1 - 6 * a) * P) ≤ (1 + ε * a) * S := by
    have e1 := mul_nonneg (mul_nonneg ha0.le (sub_nonneg.2 hε1)) hP.le
    have e2 := mul_nonneg (mul_nonneg (mul_nonneg hε0.le ha0.le) ha0.le) hP.le
    linarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  linarith

/-- **(first)** (paper, lines 1051–1057), with `C = 12`. -/
theorem first_aux : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b < b₁ → ∃ ν₁ : ℝ, 0 < ν₁ ∧
    ∀ ν : ℝ, 0 < ν → ν < ν₁ → ∃ C : ℝ, ∀ᶠ g in 𝓝[>] 0,
      ∀ V : Plane → ℝ, IsPot g V → BddAbove (Set.range V) → HasCompactSupport V →
        0 < price g V →
        ENNReal.ofReal ((1 - Real.exp (-(Scales.F₀ g + Scales.J g))) * price g V) ≤
          momentSum ⊤ g V →
        ∃ m : ℕ, ∃ Y : Fin m → Plane → ℝ, ∃ c : Fin m → Plane, ∃ t : Fin m → ℝ,
          PackedList g ν b V m Y c t ∧
          price g V - ∑ i, t i ^ r g ≤ C * Real.exp (-(Scales.J g / 2)) * price g V ∧
          ∀ i, price g (Y i) ≤ (1 + Real.exp (-(Scales.J g / 2))) * t i ^ r g := by
  classical
  obtain ⟨b₁, hb₁, hloc⟩ := locate_aux
  refine ⟨b₁, hb₁, fun b hb hbb => ?_⟩
  obtain ⟨ν₁, hν₁, hloc'⟩ := hloc b hb hbb
  refine ⟨ν₁, hν₁, fun ν hν hνν => ⟨12, ?_⟩⟩
  filter_upwards [hloc' ν hν hνν, self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  intro V hV _ _ hP hM
  set ε := Real.exp (-Scales.F₀ g) with hεdef
  set a := Real.exp (-Scales.J g) with hadef
  set w := Real.exp (-(Scales.J g / 2)) with hwdef
  have hJ0 : 0 < Scales.J g := Real.rpow_pos_of_pos hg0 _
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_pos_of_pos hg0 _).le)
  have ha0 : 0 < a := Real.exp_pos _
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have haw : a = w * w := by rw [hadef, hwdef, ← Real.exp_add]; ring_nf
  obtain ⟨m, Y, c, t, hpk, hmom⟩ := hg V hV (ε * a * price g V) (by positivity)
  set S := ∑ i, t i ^ r g with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hpk.t_pos i).le _
  have hlow : (1 - ε * a) * price g V ≤
      (1 + ε * a) / (1 + ε) * (price g V + ε * S) + ε * a * price g V := by
    have h1 := hM.trans hmom
    have e : Real.exp (-(Scales.F₀ g + Scales.J g)) = ε * a := by
      rw [hεdef, hadef, ← Real.exp_add]; ring_nf
    rw [e] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hPS : price g V - S ≤ 6 * a * price g V := first_arith hε0 hε1 ha0 hP hlow
  have hex : ∑ i, (price g (Y i) - t i ^ r g) ≤ price g V - S := by
    have := hpk.fam.sum_price_le_price hg0 hV
    rw [Finset.sum_sub_distrib]
    linarith
  set D := Finset.univ.filter fun i => (1 + w) * t i ^ r g < price g (Y i) with hD
  set K := Finset.univ.filter fun i => ¬ (1 + w) * t i ^ r g < price g (Y i) with hK
  have hDex : w * ∑ i ∈ D, t i ^ r g ≤ ∑ i, (price g (Y i) - t i ^ r g) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ D, w * t i ^ r g ≤ ∑ i ∈ D, (price g (Y i) - t i ^ r g) :=
          Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.1 hi).2
            linarith
      _ ≤ ∑ i, (price g (Y i) - t i ^ r g) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
            linarith [(hpk.template i).rpow_le_price hg0 (hpk.t_pos i)]
  have hDS : ∑ i ∈ D, t i ^ r g ≤ 6 * w * price g V := by
    have h1 : w * ∑ i ∈ D, t i ^ r g ≤ w * (6 * w * price g V) := by
      have := hDex.trans (hex.trans hPS)
      rw [haw] at this
      linarith
    exact le_of_mul_le_mul_left h1 hw0
  have hsplit : ∑ i ∈ D, t i ^ r g + ∑ i ∈ K, t i ^ r g = S :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  obtain ⟨m', Y', c', t', hpk', hsum', hlab⟩ := hpk.exists_sub K
  refine ⟨m', Y', c', t', hpk', ?_, fun i => ?_⟩
  · rw [hsum']
    have haw' : a * price g V ≤ w * price g V := by
      refine mul_le_mul_of_nonneg_right ?_ hP.le
      rw [haw]
      nlinarith
    linarith
  · obtain ⟨j, hj, hYj, htj⟩ := hlab i
    rw [hYj, htj]
    exact not_lt.1 (Finset.mem_filter.1 hj).2

end Outputs

end LTSmallExp.Local
