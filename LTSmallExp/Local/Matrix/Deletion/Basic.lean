import LTSmallExp.Local.Matrix.Drop
import LTSmallExp.Local.Separation.Drop
import LTSmallExp.Local.Matrix.Iteration.Penalty

/-!
# Deleting cores with a larger common exterior (paper, lines 582–600 and 743–790)

The argument of (drop) (`Matrix/Drop.lean`) compares the capped counts of `Z` with those of an
enlarged exterior `Y' = rulePot Y U θ`, `Y = Z 1_{Aᶜ}`, and then applies (vp), (lip) and (extra).
A low frequency comparison needs a larger common exterior, paying the extra price once
(lines 591–592). This file collects the parts of (drop) that hold for any such exterior.

* `twoStep S D a a' = a 1_S + a' 1_D`, the shape of the rule data: `S = ⋃_J B(x_i, csep/4)` the
  disks about the deleted cores and `D = B(c, ρ)` a disk about the centre of the deletion.
* `extra_le_dkr_add_price` (bookkeeping): if `Y ≤ Y'` and `N_Z^n ≤ N_{Y'}^n + ξ` on `(0, 1)` for a
  measurable bounded `ξ ≥ 0`, then `Σ_J p_i^r + E_J ≤ ∫_0^1 ξ d(k^r) + (λ + ε) 𝒟(Y', Y)`.
* `posDim_neutralOn_le_twoStep`: the neutral count of (drop) survives an enlargement of the rule
  data (`Drop.key_ineq` and the source rule).
* `priceDist_twoStep_le`: `𝒟(Y', Y) ≤ L₁ (2e^{-2/g} + u_S + u_D) |S ∪ D|` if `Y ≤ e^{-2/g}` on
  `S ∪ D`.
* `indicator_compl_le_ball`: `Y ≤ e^{-2/g}` a.e. on `B(c, ρ)` if every core meeting the disk is
  deleted and some site is within `e^{100T}`.
* `abs_inner_bsMul_compl_sub_le`: the cross term between a core and the exterior for inputs
  that need not be neutral, `2⟪B_Z w, f 1_{D_i}⟫ = 2ψ(x_i) √(4πg) a_i + O(osc_i √g ‖f 1_{D_i}‖)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul freeKernel besselK0 negCount)
open LTFixedRank.Exps (r)

namespace Deletion

open Point

/-- The near-field constant `K` of `lintegral_freeKernel_sub_sq_le`. -/
abbrev NearBound (K : ℝ) : Prop :=
  ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
    ∫⁻ z in ball x₀ d,
        ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
      ENNReal.ofReal (K * d ^ 2)

/-- The far-field constant `Cf` of `far_lipschitz`. -/
abbrev FarBound (Cf : ℝ) : Prop :=
  ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
    0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
    ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
      |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
        (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
          Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y

/-! ### Step functions -/

section TwoStep

/-- `a 1_S + a' 1_D`. -/
def twoStep (S D : Set Plane) (a a' : ℝ) : Plane → ℝ :=
  S.indicator (fun _ => a) + D.indicator (fun _ => a')

variable {S D : Set Plane} {a a' : ℝ}

theorem twoStep_apply (y : Plane) :
    twoStep S D a a' y = S.indicator (fun _ => a) y + D.indicator (fun _ => a') y := rfl

theorem measurable_twoStep (hS : MeasurableSet S) (hD : MeasurableSet D) :
    Measurable (twoStep S D a a') :=
  (measurable_const.indicator hS).add (measurable_const.indicator hD)

theorem twoStep_nonneg (ha : 0 ≤ a) (ha' : 0 ≤ a') (y : Plane) : 0 ≤ twoStep S D a a' y :=
  add_nonneg (indicator_nonneg (fun _ _ => ha) y) (indicator_nonneg (fun _ _ => ha') y)

theorem twoStep_le (ha : 0 ≤ a) (ha' : 0 ≤ a') (y : Plane) : twoStep S D a a' y ≤ a + a' :=
  add_le_add (indicator_le_self' (fun _ _ => ha) y) (indicator_le_self' (fun _ _ => ha') y)

theorem twoStep_of_notMem {y : Plane} (hy : y ∉ S ∪ D) : twoStep S D a a' y = 0 := by
  rw [twoStep_apply, indicator_of_notMem (fun h => hy (Or.inl h)),
    indicator_of_notMem (fun h => hy (Or.inr h)), add_zero]

theorem isPot_twoStep {γ : ℝ} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hSf : volume S ≠ ⊤) (hDf : volume D ≠ ⊤) (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    IsPot γ (twoStep S D a a') :=
  ⟨measurable_twoStep hS hD, twoStep_nonneg ha ha',
    (memLp_indicator_const _ hS.nullMeasurableSet a (Or.inr hSf)).add
      (memLp_indicator_const _ hD.nullMeasurableSet a' (Or.inr hDf))⟩

theorem integral_twoStep_mul (hS : MeasurableSet S) (hD : MeasurableSet D) {F : Plane → ℝ}
    (hFS : IntegrableOn F S) (hFD : IntegrableOn F D) :
    ∫ y, twoStep S D a a' y * F y = a * (∫ y in S, F y) + a' * ∫ y in D, F y := by
  have e : (fun y => twoStep S D a a' y * F y) =
      fun y => S.indicator (fun y => a * F y) y + D.indicator (fun y => a' * F y) y := by
    funext y
    simp only [twoStep, Pi.add_apply, add_mul]
    congr 1
    · by_cases h : y ∈ S <;> simp [h]
    · by_cases h : y ∈ D <;> simp [h]
  rw [e, integral_add (IntegrableOn.integrable_indicator (hFS.const_mul a) hS)
    (IntegrableOn.integrable_indicator (hFD.const_mul a') hD), integral_indicator hS,
    integral_indicator hD, integral_const_mul, integral_const_mul]

/-- `∫ a₀ 1_S F ≤ ∫ (a 1_S + a' 1_D) F` for `F ≥ 0`, `a₀ ≤ a` and `a' ≥ 0`. -/
theorem integral_indicator_mul_le_twoStep (hS : MeasurableSet S) (hD : MeasurableSet D)
    {a₀ : ℝ} (ha₀ : a₀ ≤ a) (ha' : 0 ≤ a') {F : Plane → ℝ} (hF0 : ∀ y, 0 ≤ F y)
    (hFS : IntegrableOn F S) (hFD : IntegrableOn F D) :
    ∫ y, S.indicator (fun _ => a₀) y * F y ≤ ∫ y, twoStep S D a a' y * F y := by
  rw [integral_twoStep_mul hS hD hFS hFD]
  have e : ∫ y, S.indicator (fun _ => a₀) y * F y = a₀ * ∫ y in S, F y := by
    have e' : (fun y => S.indicator (fun _ => a₀) y * F y) = S.indicator (fun y => a₀ * F y) := by
      funext y
      by_cases hy : y ∈ S <;> simp [hy]
    rw [e', integral_indicator hS, integral_const_mul]
  rw [e]
  have h1 : 0 ≤ ∫ y in S, F y := setIntegral_nonneg hS fun y _ => hF0 y
  have h2 : 0 ≤ ∫ y in D, F y := setIntegral_nonneg hD fun y _ => hF0 y
  have h3 : a₀ * (∫ y in S, F y) ≤ a * ∫ y in S, F y := mul_le_mul_of_nonneg_right ha₀ h1
  have h4 : 0 ≤ a' * ∫ y in D, F y := mul_nonneg ha' h2
  linarith

end TwoStep

/-! ### Bookkeeping -/

section Bookkeeping

variable {m : ℕ} {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

/-- **Bookkeeping** (the end of (drop), lines 593–600): if `Y = Z 1_{Aᶜ} ≤ Y'` and
`N_Z^n(k) ≤ N_{Y'}^n(k) + ξ(k)` on `(0, 1)` for a measurable `ξ` with `0 ≤ ξ ≤ B` on `(0, 1]`,
then `Σ_J p_i^r + E_J ≤ ∫_0^1 ξ d(k^r) + (λ + ε) 𝒟(Y', Y)`, by (extra), (vp) at `Y'`, the
Lipschitz property between `Y'` and `Y`, capping and the layer cake formula. -/
theorem extra_le_dkr_add_price (hg : 0 < g) (H : Hyp g ν b csep n Cs lam ε Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (J : Finset (Fin m)) {y : Plane}
    (hJy : ∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) {Y' : Plane → ℝ}
    (hY' : IsPot g Y') (hYY' : ∀ z, (coreSet g b x J)ᶜ.indicator Z z ≤ Y' z) {ξ : ℝ → ℝ}
    {B : ℝ} (hξm : AEStronglyMeasurable ξ (volume.restrict (Ioc 0 1)))
    (hξ0 : ∀ k ∈ Ioc (0 : ℝ) 1, 0 ≤ ξ k) (hξB : ∀ k ∈ Ioc (0 : ℝ) 1, ξ k ≤ B)
    (hcount : ∀ k : ℝ, 0 < k → k < 1 →
      (capCount (n : ℕ∞) Z k : ℝ≥0∞) ≤ capCount (n : ℕ∞) Y' k + ENNReal.ofReal (ξ k)) :
    ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
      dkr (r g) ξ 0 1 + (lam + ε) * priceDist g Y' ((coreSet g b x J)ᶜ.indicator Z) := by
  have hP := H.local_problem
  have hZ : IsPot g Z := hP.admissible.isPot
  have hext : Extra g b Cs Z x J := H.extra J y hJy
  unfold Extra at hext
  rw [Drop.sub_sum_coreAt H.cores hd J] at hext
  set Y := (coreSet g b x J)ᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator (measurableSet_coreSet g b x J).compl
  have hvp := hP.vp Y' hY'
  have hlip := (abs_le.1 (hP.lip Y' Y hY' hY)).2
  have hD : priceDist g Y' Y = price g Y' - price g Y :=
    priceDist_eq_sub_of_le hg hY'.nonneg hY'.memLp hY.nonneg hY.memLp hYY'
  have hmom := Drop.moment_sub_le_dkr hg hZ hY' hP.pole_eq.le
    (momentSum_coe_ne_top_of_isPot hg hY' n) hξm hξ0 hξB hcount
  rw [hD]
  rw [hD] at hlip
  linarith

end Bookkeeping

/-! ### The deleted potential near the centre -/

section Geometry

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- `Z 1_{Aᶜ} ≤ e^{-2/g}` a.e. on `B(c, ρ)` if the cores of all sites within `R ≥ ρ + d` of `c`
are deleted and some site is within `e^{100T} - ρ` of `c`: there it is the diffuse remainder. -/
theorem indicator_compl_le_ball (H : Disks.LocalCores g ν b csep Z m x) {J : Finset (Fin m)}
    {c : Plane} {R ρ : ℝ} (hJR : sitesNear x c R ⊆ J) (hρR : ρ + Disks.coreRad b g ≤ R)
    (i₀ : Fin m) (hT : dist (x i₀) c + ρ ≤ Real.exp (100 * Scales.T g)) :
    ∀ᵐ y, y ∈ ball c ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ Real.exp (-2 / g) := by
  filter_upwards [H.diffuse_small i₀] with y hy hyB
  by_cases hyA : y ∈ coreSet g b x J
  · have hyA' : y ∉ (coreSet g b x J)ᶜ := fun h => h hyA
    rw [indicator_of_notMem hyA']
    exact (Real.exp_pos _).le
  · rw [indicator_of_mem hyA]
    have hyc := mem_ball.1 hyB
    have hdist : dist y (x i₀) < Real.exp (100 * Scales.T g) := by
      have := dist_triangle y c (x i₀)
      rw [dist_comm c (x i₀)] at this
      linarith
    have hdiff : Disks.diffuse Z x (Disks.coreRad b g) y = Z y := by
      simp only [Disks.diffuse, Pi.sub_apply, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun j _ => ?_, sub_zero]
      show (ball (x j) (Disks.coreRad b g)).indicator Z y = 0
      refine indicator_of_notMem (fun hyj => ?_) Z
      by_cases hjJ : j ∈ J
      · exact hyA (mem_iUnion₂.2 ⟨j, hjJ, hyj⟩)
      · have hjR : ¬ dist (x j) c ≤ R := fun h =>
          hjJ (hJR (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        have h3 := mem_ball.1 hyj
        have h4 := dist_triangle (x j) y c
        rw [dist_comm (x j) y] at h4
        linarith
    rw [← hdiff]
    exact hy hdist

end Geometry

/-! ### The neutral count and the price with enlarged rule data -/

section Enlarged

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem integrableOn_bigSet {F : Plane → ℝ} (x : Fin m → Plane) (J : Finset (Fin m)) (ρ : ℝ)
    (hF : ∀ i ∈ J, IntegrableOn F (ball (x i) ρ)) : IntegrableOn F (Drop.bigSet x J ρ) :=
  integrableOn_finset_iUnion.2 hF

/-- **The neutral count with enlarged rule data** (lines 586–592): `N_Z^J(k) ≤ N_{Y'}(k)` for
`Y' = rulePot Y U θ`, `U = u_S 1_S + u_D 1_D`, `θ = θ_S 1_S + θ_D 1_D`, as soon as `u_S`, `θ_S`
dominate the constants of (drop) and `θ_S + θ_D ≤ 1/2`. -/
theorem posDim_neutralOn_le_twoStep {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν ≤ 1 / 4) (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m))
    (hJ : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4) (c : Plane) (ρ : ℝ)
    {θS θD uS uD : ℝ} (hθS : Drop.thetaC K Cf g b csep ≤ θS) (huS : Drop.uC Cf g b csep ≤ uS)
    (hθD : 0 ≤ θD) (huD : 0 ≤ uD) (hθ : θS + θD ≤ 1 / 2) {k : ℝ} (hk : 0 < k) :
    posDim (bsMul Z k) (neutralOn g b Z x J) ≤
      negCount (rulePot ((coreSet g b x J)ᶜ.indicator Z)
        (twoStep (Drop.bigSet x J (csep / 4)) (ball c ρ) uS uD)
        (twoStep (Drop.bigSet x J (csep / 4)) (ball c ρ) θS θD)) k := by
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith [Disks.coreRad_pos b g]
  have hblock : ∀ f ∈ neutralOn g b Z x J,
      ⟪bsMul Z k (restr (coreSet g b x J) (measurableSet_coreSet g b x J) f),
          restr (coreSet g b x J) (measurableSet_coreSet g b x J) f⟫ ≤
        1 / 2 * ‖restr (coreSet g b x J) (measurableSet_coreSet g b x J) f‖ ^ 2 :=
    fun f hf => by
      have h := inner_bsMul_neutral_le hg hZ H (by linarith) hd4 J hk hf
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have hc : Disks.coreRad b g * (J.card : ℝ) / csep * (16 * g) ≤ 1 / 4 := by
        calc Disks.coreRad b g * (J.card : ℝ) / csep * (16 * g)
            = 16 * g * Disks.coreRad b g * J.card / csep := by ring
          _ ≤ 1 / 4 := hJ
      linarith
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set S := Drop.bigSet x J (csep / 4)
  have hS : MeasurableSet S := Drop.measurableSet_bigSet x J (csep / 4)
  have hπg : 0 ≤ 64 * π * g := mul_nonneg (by positivity) hg.le
  have hu₀ : 0 ≤ Drop.uC Cf g b csep := mul_nonneg hπg (sq_nonneg _)
  have hθ₀ : 0 ≤ Drop.thetaC K Cf g b csep := mul_nonneg hπg (sq_nonneg _)
  have huS0 : 0 ≤ uS := hu₀.trans huS
  have hθS0 : 0 ≤ θS := hθ₀.trans hθS
  set U := twoStep S (ball c ρ) uS uD
  set θ := twoStep S (ball c ρ) θS θD
  have hU : IsPot g U := isPot_twoStep hS measurableSet_ball
    (Drop.volume_bigSet_ne_top x J (csep / 4)) measure_ball_lt_top.ne huS0 huD
  have hθm : Measurable θ := measurable_twoStep hS measurableSet_ball
  have hθ0 : ∀ y, 0 ≤ θ y := twoStep_nonneg hθS0 hθD
  have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => (twoStep_le hθS0 hθD y).trans hθ
  refine iSup_le fun E => iSup_le fun hEN => iSup_le fun hE => ?_
  set R := restr Aᶜ hA.compl
  have hinj : Function.Injective ((R : L2 →ₗ[ℝ] L2).domRestrict E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ hRf
    have hRf' : R f = 0 := hRf
    by_contra hne
    have hf0 : f ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hE f hf hf0
    have hfv : restr A hA f = f := by
      have := restr_add_restr_compl hA f
      rwa [show restr Aᶜ hA.compl f = 0 from hRf', add_zero] at this
    have h2 := hblock f (hEN hf)
    rw [hfv] at h2
    nlinarith [sq_nonneg ‖f‖]
  set F := LinearMap.range ((R : L2 →ₗ[ℝ] L2).domRestrict E)
  have hF : ∀ w ∈ F, w ≠ 0 → ‖w‖ ^ 2 < ⟪bsMul Y k w, w⟫ + (∫ y, θ y * w y ^ 2) +
      ∫ y, U y * srcPot k (fun z => √(Y z) * w z) y ^ 2 := by
    rintro w ⟨⟨f, hf⟩, rfl⟩ hw0
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hw0 (by simp)
    have h := Drop.key_ineq hK0 hK hCf0 hCf hg hZ H hν hcsep hd hρT J hJ hk (hEN hf)
      (hE f hf hf0)
    refine h.trans_le (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact integral_indicator_mul_le_twoStep hS measurableSet_ball hθS hθD (fun y => sq_nonneg _)
        (Lp.memLp (R f)).integrable_sq.integrableOn (Lp.memLp (R f)).integrable_sq.integrableOn
    · have hs := Drop.memLp_sqrt_mul hg hY (R f)
      have hr := Drop.one_lt_exponent hg
      exact integral_indicator_mul_le_twoStep hS measurableSet_ball huS huD
        (fun y => sq_nonneg _)
        (integrableOn_bigSet x J _ fun i _ => integrableOn_srcPot_sq hk hr hs (x i) _)
        (integrableOn_srcPot_sq hk hr hs c ρ)
  have h := LTSmallExp.rule hg hY hU hθm hθ0 (θ₀ := 1 / 2) (by norm_num) hθ1 hk F hF
  rwa [LinearMap.finrank_range_of_inj hinj] at h

/-- **The price of the common exterior** (lines 595–597): for `Y' = rulePot Y U θ` with
`U = u_S 1_S + u_D 1_D`, `θ = θ_S 1_S + θ_D 1_D`, `θ_S + θ_D ≤ 1/2`, `Y ≤ e^{-2/g}` a.e. on
`S ∪ D` and `e₁ = 2e^{-2/g} + u_S + u_D ≤ 1`: `𝒟(Y', Y) ≤ L₁ e₁ |S ∪ D|`. -/
theorem priceDist_twoStep_le (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) {S D : Set Plane}
    (hS : MeasurableSet S) (hD : MeasurableSet D) (hSf : volume S ≠ ⊤) (hDf : volume D ≠ ⊤)
    {θS θD uS uD : ℝ} (hθS : 0 ≤ θS) (hθD : 0 ≤ θD) (hθ : θS + θD ≤ 1 / 2) (huS : 0 ≤ uS)
    (huD : 0 ≤ uD) (hYS : ∀ᵐ y, y ∈ S ∪ D → Y y ≤ Real.exp (-2 / g))
    (he₁ : 2 * Real.exp (-2 / g) + uS + uD ≤ 1) :
    priceDist g (rulePot Y (twoStep S D uS uD) (twoStep S D θS θD)) Y ≤
      L1 g * ((2 * Real.exp (-2 / g) + uS + uD) * volume.real (S ∪ D)) := by
  set U := twoStep S D uS uD
  set θ := twoStep S D θS θD
  have hU : IsPot g U := isPot_twoStep hS hD hSf hDf huS huD
  have hθm : Measurable θ := measurable_twoStep hS hD
  have hθ0 : ∀ y, 0 ≤ θ y := twoStep_nonneg hθS hθD
  have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => (twoStep_le hθS hθD y).trans hθ
  have hY' := isPot_rulePot hY hU hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hYY' : ∀ y, Y y ≤ rulePot Y U θ y :=
    le_rulePot_left hY.nonneg hU.nonneg hθ0 fun y => (hθ1 y).trans_lt (by norm_num)
  have hon : ∀ᵐ y, y ∈ S ∪ D → rulePot Y U θ y ≤ 2 * Real.exp (-2 / g) + uS + uD := by
    filter_upwards [hYS] with y hy hyS
    have hYy := hy hyS
    have h0 := hY.nonneg y
    have hθy := hθ1 y
    have hθy0 := hθ0 y
    have hUy : U y ≤ uS + uD := twoStep_le huS huD y
    have h1 : Y y / (1 - θ y) ≤ 2 * Y y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [rulePot]
    linarith
  have hoff : ∀ y, y ∉ S ∪ D → rulePot Y U θ y = Y y := by
    intro y hy
    have hUy : U y = 0 := twoStep_of_notMem hy
    have hθy : θ y = 0 := twoStep_of_notMem hy
    rw [rulePot, hUy, hθy, sub_zero, div_one, add_zero]
  exact Drop.priceDist_le_of_eq_off hg hY hY' (hS.union hD)
    (measure_union_lt_top hSf.lt_top hDf.lt_top).ne he₁ hYY' hoff hon

end Enlarged

/-! ### The cross term of a charged core -/

section Cross

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- If `C = 0` off `D` and `|ψ - c| ≤ η` on `D`, then `|∫ √C f ψ - c ∫ √C f| ≤ η ∫ √C |f|`. -/
theorem abs_integral_sqrt_mul_sub_le {C f ψ : Plane → ℝ} {D : Set Plane}
    (hCD : ∀ y, y ∉ D → C y = 0)
    (hint : Integrable fun y => √(C y) * f y * ψ y) (hint' : Integrable fun y => √(C y) * f y)
    (hint'' : Integrable fun y => √(C y) * |f y|) {c η : ℝ}
    (hosc : ∀ y ∈ D, |ψ y - c| ≤ η) :
    |(∫ y, √(C y) * f y * ψ y) - c * ∫ y, √(C y) * f y| ≤ η * ∫ y, √(C y) * |f y| := by
  have e : (∫ y, √(C y) * f y * ψ y) - c * ∫ y, √(C y) * f y =
      ∫ y, √(C y) * f y * (ψ y - c) := by
    have h1 : ∫ y, √(C y) * f y * c = c * ∫ y, √(C y) * f y := by
      rw [integral_mul_const, mul_comm]
    rw [← h1, ← integral_sub hint (hint'.mul_const c)]
    congr 1
    funext y
    ring
  rw [e, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ (hint''.const_mul η) fun y => ?_)
  · refine (hint.sub (hint'.mul_const c)).abs.congr (Eventually.of_forall fun y => ?_)
    show |√(C y) * f y * ψ y - √(C y) * f y * c| = |√(C y) * f y * (ψ y - c)|
    congr 1
    ring
  · by_cases hy : y ∈ D
    · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have := hosc y hy
      have h0 : 0 ≤ √(C y) * |f y| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      nlinarith
    · rw [hCD y hy, Real.sqrt_zero]
      simp

/-- The charge of an input on a core: `∫ √C_i f = √(4πg) ⟪w_i, f⟫`. -/
theorem integral_sqrt_coreAt_mul (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (f : L2) :
    ∫ y, √(coreAt g b Z x i y) * f y = √(4 * π * g) * ⟪chargeVec g b Z x i, f⟫ := by
  have hC : IsPot g (coreAt g b Z x i) := isPot_coreAt hZ i
  have hq : √(4 * π * g) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [chargeVec, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    Sources.inner_eq_integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg
    (integrable_coreAt hg hZ i)] with y hy
  rw [hy]

/-- **The cross term on one core for a charged input**: with `w = f 1_{Aᶜ}`, `ψ = G_k(√Y w)`,
`a_i = ⟪w_i, f⟫` and `i ∈ J`:
`|⟪B_Z(k) w, f 1_{D_i}⟫ - ψ(x_i) √(4πg) a_i| ≤ 2(α ‖w‖_{L²(B_i)} + β ‖ψ‖_{L²(B_i)}) √(8πg) ‖f 1_{D_i}‖`.
The proof is that of `Drop.abs_inner_bsMul_compl_le`, with the oscillation taken about `ψ(x_i)`
instead of neutrality. -/
theorem abs_inner_bsMul_compl_sub_le {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν ≤ 1) (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J)
    {k : ℝ} (hk : 0 < k) (f : L2) :
    |⟪bsMul Z k (restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f),
        restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f⟫ -
      srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
        (√(4 * π * g) * ⟪chargeVec g b Z x i, f⟫)| ≤
      2 * (Drop.alphaC K Cf g b csep *
          √(∫ y in ball (x i) (csep / 4),
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
        Drop.betaC Cf g b csep *
          √(∫ y in ball (x i) (csep / 4),
            srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2)) *
        √(8 * π * g) * ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f‖ := by
  set d := Disks.coreRad b g with hd_def
  set ρ := csep / 4 with hρ_def
  have hd0 : 0 < d := Disks.coreRad_pos b g
  have hρ0 : 0 < ρ := by positivity
  have hdρ : d ≤ ρ / 4 := by rw [hρ_def]; linarith
  have hdρ' : d + ρ ≤ csep := by rw [hρ_def]; linarith
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set w := restr Aᶜ hA.compl f
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set s : Plane → ℝ := fun z => √(Y z) * w z
  set Ψ := srcPot k s
  set vi := restr (ball (x i) d) measurableSet_ball f
  set C := coreAt g b Z x i
  have hC : IsPot g C := isPot_coreAt hZ i
  set r := 2 * (1 + g) / (2 + g)
  have hr : 1 < r := Drop.one_lt_exponent hg
  have hs : MemLp s (ENNReal.ofReal r) := Drop.memLp_sqrt_mul hg hY w
  have hsrc : (fun z => √(Z z) * w z) =ᵐ[volume] s := by
    filter_upwards [coeFn_restr hA.compl f] with z hz
    show √(Z z) * w z = √(Y z) * w z
    rw [hz]
    by_cases hzA : z ∈ A
    · have hzA' : z ∉ Aᶜ := fun h => h hzA
      rw [indicator_of_notMem hzA', mul_zero, mul_zero]
    · have hzA' : z ∈ Aᶜ := hzA
      rw [indicator_of_mem hzA']
      show √(Z z) * f z = √(Aᶜ.indicator Z z) * f z
      rw [indicator_of_mem hzA']
  have hae : (fun y => √(Z y) * vi y * srcPot k (fun z => √(Z z) * w z) y) =ᵐ[volume]
      fun y => √(C y) * f y * Ψ y := by
    filter_upwards [sqrt_mul_restr_ae (g := g) (b := b) (Z := Z) (x := x) i f] with y hy
    rw [hy, srcPot_congr_ae hsrc y]
  have e1 : ⟪bsMul Z k w, vi⟫ = ∫ y, √(C y) * f y * Ψ y := by
    rw [inner_bsMul_eq_integral hg hZ hk w vi]
    exact integral_congr_ae hae
  have hint : Integrable fun y => √(C y) * f y * Ψ y :=
    (Drop.integrable_sqrt_mul_srcPot hg hZ hk w vi).congr hae
  have hCsq : MemLp (fun y => √(C y)) 2 volume :=
    memLp_sqrt_of_integrable hC.measurable.aestronglyMeasurable hC.nonneg
      (integrable_coreAt hg hZ i)
  have hint' : Integrable fun y => √(C y) * f y := hCsq.integrable_mul (Lp.memLp f)
  have hint'' : Integrable fun y => √(C y) * |f y| := hCsq.integrable_mul (Lp.memLp f).abs
  set η := Real.exp (-1 / g)
  have hη0 : 0 < η := Real.exp_pos _
  have hYle : ∀ᵐ y, y ∈ ball (x i) ρ → Y y ≤ η ^ 2 := by
    filter_upwards [Drop.indicator_compl_le H hdρ' hρT hi] with y hy hyB
    have e : η ^ 2 = Real.exp (-2 / g) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact hy hyB
  set a := √(∫ y in ball (x i) ρ, w y ^ 2)
  set bb := √(∫ y in ball (x i) ρ, Ψ y ^ 2)
  have hw2 : Integrable fun y => w y ^ 2 := (Lp.memLp w).integrable_sq
  have hs2le : ∀ᵐ y ∂(volume.restrict (ball (x i) ρ)), s y ^ 2 ≤ η ^ 2 * w y ^ 2 := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hYle] with y hy hyB
    show (√(Y y) * w y) ^ 2 ≤ η ^ 2 * w y ^ 2
    rw [mul_pow, Real.sq_sqrt (hY.nonneg y)]
    exact mul_le_mul_of_nonneg_right (hy hyB) (sq_nonneg _)
  have hs2 : IntegrableOn (fun y => s y ^ 2) (ball (x i) ρ) := by
    refine Integrable.mono' (hw2.integrableOn.const_mul (η ^ 2))
      (hs.aestronglyMeasurable.pow 2).restrict ?_
    filter_upwards [hs2le] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  have hints2 : ∫ y in ball (x i) ρ, s y ^ 2 ≤ η ^ 2 * ∫ y in ball (x i) ρ, w y ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono_ae hs2 (hw2.integrableOn.const_mul (η ^ 2)) hs2le
  have hsqs : √(∫ y in ball (x i) ρ, s y ^ 2) ≤ η * a := by
    calc √(∫ y in ball (x i) ρ, s y ^ 2) ≤ √(η ^ 2 * ∫ y in ball (x i) ρ, w y ^ 2) :=
          Real.sqrt_le_sqrt hints2
      _ = η * a := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη0.le]
  have habs : ∫ y in ball (x i) ρ, |s y| ≤ ρ * √Drop.unitArea * (η * a) := by
    have h1int : IntegrableOn (fun _ : Plane => (1 : ℝ)) (ball (x i) ρ) :=
      integrableOn_const measure_ball_lt_top.ne
    have h1 := Drop.abs_setIntegral_mul_le (A := ball (x i) ρ) (a := fun _ => (1 : ℝ))
      (s := fun y => |s y|) aestronglyMeasurable_const
      (continuous_abs.comp_aestronglyMeasurable hs.aestronglyMeasurable).restrict
      (by simpa using h1int) (by simpa only [sq_abs] using hs2)
    simp only [one_mul, one_pow, sq_abs, setIntegral_const, smul_eq_mul, mul_one] at h1
    rw [Drop.volume_real_ball (x i) hρ0.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hρ0.le] at h1
    calc ∫ y in ball (x i) ρ, |s y| ≤ |(∫ y in ball (x i) ρ, |s y|)| := le_abs_self _
      _ ≤ ρ * √Drop.unitArea * √(∫ y in ball (x i) ρ, s y ^ 2) := h1
      _ ≤ ρ * √Drop.unitArea * (η * a) :=
          mul_le_mul_of_nonneg_left hsqs (mul_nonneg hρ0.le (Real.sqrt_nonneg _))
  have hbb0 : 0 ≤ bb := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hα0 := Drop.alphaC_nonneg (K := K) (g := g) (b := b) hCf0.le hcsep.le
  have hβ0 := Drop.betaC_nonneg (g := g) (b := b) (csep := csep) hCf0.le
  set P := Drop.alphaC K Cf g b csep * a + Drop.betaC Cf g b csep * bb
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hα0 ha0) (mul_nonneg hβ0 hbb0)
  set c₀ := (2 * π)⁻¹ * besselK0 (k * ρ) * (∫ z in ball (x i) ρ, s z) +
    srcPot k ((ball (x i) ρ)ᶜ.indicator s) (x i)
  have hosc : ∀ y ∈ ball (x i) d, |Ψ y - c₀| ≤ P := by
    intro y hy
    have hy4 : y ∈ ball (x i) (ρ / 4) := ball_subset_ball hdρ hy
    have h := Drop.abs_srcPot_sub_le hK0 hK hCf hk hρ0 hr hs hs2 hy4
    have hdist : dist y (x i) ≤ d := (mem_ball.1 hy).le
    refine h.trans ?_
    have hint_abs0 : 0 ≤ ∫ z in ball (x i) ρ, |s z| := integral_nonneg fun _ => abs_nonneg _
    have hCρ : 0 ≤ Cf / ρ := div_nonneg hCf0.le hρ0.le
    have hCρ2 : 0 ≤ Cf / ρ ^ 2 := div_nonneg hCf0.le (sq_nonneg _)
    calc √K * ρ * √(∫ z in ball (x i) ρ, s z ^ 2) +
          (Cf / ρ ^ 2 * bb + Cf / ρ * ∫ z in ball (x i) ρ, |s z|) * dist y (x i)
        ≤ √K * ρ * (η * a) +
          (Cf / ρ ^ 2 * bb + Cf / ρ * (ρ * √Drop.unitArea * (η * a))) * d := by
          gcongr
      _ = P := by
          simp only [P, Drop.alphaC, Drop.betaC, η, d, ρ]
          field_simp
          ring
  have hosc2 : ∀ y ∈ ball (x i) d, |Ψ y - Ψ (x i)| ≤ 2 * P := by
    intro y hy
    have h1 := hosc y hy
    have h2 := hosc (x i) (mem_ball_self hd0)
    calc |Ψ y - Ψ (x i)| = |(Ψ y - c₀) - (Ψ (x i) - c₀)| := by ring_nf
      _ ≤ |Ψ y - c₀| + |Ψ (x i) - c₀| := abs_sub _ _
      _ ≤ 2 * P := by linarith
  rw [e1, ← integral_sqrt_coreAt_mul hg hZ i f]
  refine (abs_integral_sqrt_mul_sub_le (D := ball (x i) d) (fun y hy => coreAt_of_notMem hy)
    hint hint' hint'' hosc2).trans ?_
  have hm := integral_sqrt_coreAt_mul_abs_le (b := b) (x := x) hg hZ i f
  have hmass : √(mass C) ≤ √(8 * π * g) := Real.sqrt_le_sqrt (mass_coreAt_le H hg hν i)
  calc 2 * P * ∫ y, √(C y) * |f y| ≤ 2 * P * (√(8 * π * g) * ‖vi‖) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hmass (norm_nonneg _)))
          (by linarith)
    _ = _ := by ring

end Cross

end Deletion

end LTSmallExp.Local
