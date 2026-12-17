import LTSmallExp.Local.Matrix.Deletion.Field

/-!
# Deletion with a confined low frequency space at a fixed coupling (paper, lines 743–790)

`extra_le_of_lowFreq` assembles the deletion of the cores of `J` at a fixed `g`: the common
exterior is `Y' = rulePot Y U θ` with `U = u_S 1_S + u_D 1_D`, `θ = θ_S 1_S + θ_D 1_D`, where
`S = ⋃_J B(x_i, csep/4)` and `D = B(c, ρ)`. Above `k₀` the neutral count of (drop) survives the
enlargement (`posDim_neutralOn_le_twoStep`); below `k₀` the charges are confined to a space `V`
of zero sums on which `A - B ≤ -λ`, and the low frequency bound for the exterior field gives
`n₊(B_Z(k) - penalty) ≤ N_{Y'}(k) + |J| - dim V` (`posDim_sub_penalty_le_negCount`). The
bookkeeping `extra_le_of_counts` and the price of the enlargement (`priceDist_twoStep_le`)
conclude:
`Σ_J p_i^r + E_J ≤ (|J| - dim V) k₀^r + Π + ∫_{k₀}^1 ξ_J d(k^r) + Λ L₁ (2e^{-2/g} + u_S + u_D) |S ∪ D|`
for any `Λ ≥ max(0, λ + ε)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul negCount)
open LTFixedRank.Exps (r)

namespace Deletion

open Point Matrix

variable {m : ℕ} {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

/-- **Deletion with a confined low frequency space** (lines 743–788) at a fixed coupling. -/
theorem extra_le_of_lowFreq {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) (hg : 0 < g) (hg1 : g ≤ 1) (H : Hyp g ν b csep n Cs lam ε Z m x)
    (hν : ν ≤ 1 / 8) (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m))
    (hJ : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4) {c : Plane}
    (hJy : ∀ i ∈ J, dist (x i) c ≤ Real.exp (2 * Scales.T g))
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosSemidef) (hBJ : ∀ i j, B i j ≠ 0 → i ∈ J ∧ j ∈ J)
    {V : Submodule ℝ (Fin m → ℝ)} (hVJ : V ≤ supportedOn J) (hVsum : ∀ v ∈ V, ∑ i, v i = 0)
    {lam' e₀ : ℝ} (hlam' : 0 < lam')
    (hquot : ∀ v ∈ V, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤ -(lam' * (v ⬝ᵥ v)))
    (he₀ : e₀ ≤ g * lam' / 4) (he₀' : e₀ ≤ 1 / 8) (hgl : g * lam' ≤ 1 / 4) {k₀ : ℝ}
    (hk₀ : 0 < k₀) (hk₀1 : k₀ < 1)
    (hiii : ∀ k, 0 < k → k ≤ k₀ →
      ∀ u : L2, restr (coreSet g b x J) (measurableSet_coreSet g b x J) u = u →
      ∑ i, chargeCoord g b Z x u i = 0 →
      ⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 ≤
        2 * g * (chargeCoord g b Z x u ⬝ᵥ
            (staticMat (markAt g b Z x) x *ᵥ chargeCoord g b Z x u)) -
          neutralGap g b Z x J u +
          e₀ * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x J u))
    (hP1 : ∀ u : L2, (1 - ν) * neutralSq g b Z x J u ≤ neutralGap g b Z x J u)
    (hP2 : ∀ u : L2, restr (coreSet g b x J) (measurableSet_coreSet g b x J) u = u →
      ‖u‖ ^ 2 ≤ 8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x J u))
    {ρ θS θD uS uD : ℝ} (hθS₁ : Drop.thetaC K Cf g b csep ≤ θS)
    (hθS₂ : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ θS)
    (huS₁ : Drop.uC Cf g b csep ≤ uS)
    (huS₂ : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ uS)
    (hθD : 0 ≤ θD) (huD : 0 ≤ uD) (hθ : θS + θD ≤ 1 / 2)
    (he₁ : 2 * Real.exp (-2 / g) + uS + uD ≤ 1)
    (hYD : ∀ᵐ y, y ∈ ball c ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ Real.exp (-2 / g))
    (hLF : ∀ k, 0 < k → k ≤ k₀ → ∀ f : L2, chargeOn g b Z x J f ∈ V →
      2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
          chargeOn g b Z x J f i) ≤
        g * lam' / 4 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f) +
          (θD * (∫ y in ball c ρ,
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
            uD * ∫ y in ball c ρ, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlamΛ : lam + ε ≤ Λ) :
    ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
      ((J.card - Module.finrank ℝ V : ℕ) : ℝ) * k₀ ^ r g + penCost g n b Z x B k₀ +
        dkr (r g) (dropPen g b Z x J 0) k₀ 1 +
        Λ * (L1 g * ((2 * Real.exp (-2 / g) + uS + uD) *
          volume.real (Drop.bigSet x J (csep / 4) ∪ ball c ρ))) := by
  have hZ : IsPot g Z := H.local_problem.admissible.isPot
  have hd0 := Disks.coreRad_pos b g
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set S := Drop.bigSet x J (csep / 4)
  have hS : MeasurableSet S := Drop.measurableSet_bigSet x J _
  have hθS0 : 0 ≤ θS := le_trans (by unfold Drop.thetaC; positivity) hθS₁
  have huS0 : 0 ≤ uS := le_trans (by unfold Drop.uC; positivity) huS₁
  set U := twoStep S (ball c ρ) uS uD
  set θ := twoStep S (ball c ρ) θS θD
  have hU : IsPot g U := isPot_twoStep hS measurableSet_ball (Drop.volume_bigSet_ne_top x J _)
    measure_ball_lt_top.ne huS0 huD
  have hθm : Measurable θ := measurable_twoStep hS measurableSet_ball
  have hθ0 : ∀ y, 0 ≤ θ y := twoStep_nonneg hθS0 hθD
  have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => (twoStep_le hθS0 hθD y).trans hθ
  have hY' : IsPot g (rulePot Y U θ) :=
    isPot_rulePot hY hU hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hYY' : ∀ z, Y z ≤ rulePot Y U θ z :=
    le_rulePot_left hY.nonneg hU.nonneg hθ0 fun y => (hθ1 y).trans_lt (by norm_num)
  have hhigh : ∀ k, 0 < k → posDim (bsMul Z k) (neutralOn g b Z x J) ≤
      negCount (rulePot Y U θ) k := fun k hk =>
    posDim_neutralOn_le_twoStep hK0 hK hCf0 hCf hg hZ H.cores (by linarith) hcsep hd hρT J hJ
      c ρ hθS₁ huS₁ hθD huD hθ hk
  have hlow : ∀ k, 0 < k → k ≤ k₀ →
      posDim (bsMul Z k - penalty g B (chargeVec g b Z x)) ⊤ ≤
        negCount (rulePot Y U θ) k + ((J.card - Module.finrank ℝ V : ℕ) : ℕ∞) :=
    fun k hk hkk₀ =>
      posDim_sub_penalty_le_negCount hK0 hK hCf0 hCf hg hZ H.cores hν hcsep hd hρT J hBJ hVJ
        hVsum hlam' hquot he₀ he₀' hgl hk (hiii k hk hkk₀) hP1 hP2 hθS₂ huS₂ hθD huD hθ
        (hLF k hk hkk₀)
  have hmain := extra_le_of_counts hg hg1 H hd4 J hJy hY' hYY' hB hk₀ hk₀1 hhigh hlow
  have hYS : ∀ᵐ y, y ∈ S ∪ ball c ρ → Y y ≤ Real.exp (-2 / g) := by
    have hS' : ∀ i ∈ J, ∀ᵐ y, y ∈ ball (x i) (csep / 4) → Y y ≤ Real.exp (-2 / g) :=
      fun i hi => Drop.indicator_compl_le H.cores (by linarith) hρT hi
    filter_upwards [(Filter.eventually_all_finset J).2 hS', hYD] with y hyS hyD hy
    rcases hy with hy | hy
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      exact hyS i hi hyi
    · exact hyD hy
  have hprice := priceDist_twoStep_le hg hY hS measurableSet_ball
    (Drop.volume_bigSet_ne_top x J _) measure_ball_lt_top.ne hθS0 hθD hθ huS0 huD hYS he₁
  have hP0 := priceDist_nonneg g (rulePot Y U θ) Y
  have h1 : (lam + ε) * priceDist g (rulePot Y U θ) Y ≤ Λ * priceDist g (rulePot Y U θ) Y :=
    mul_le_mul_of_nonneg_right hlamΛ hP0
  have h2 : Λ * priceDist g (rulePot Y U θ) Y ≤
      Λ * (L1 g * ((2 * Real.exp (-2 / g) + uS + uD) * volume.real (S ∪ ball c ρ))) :=
    mul_le_mul_of_nonneg_left hprice hΛ
  linarith

end Deletion

end LTSmallExp.Local
