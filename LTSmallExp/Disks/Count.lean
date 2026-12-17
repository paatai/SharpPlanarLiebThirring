import LTSmallExp.Variation.Sources
import LTSmallExp.Disks.Defs

/-!
# Counting after a split of the potential (paper, lines 241–289)

Split a potential at a measurable set `E`: `Z = Z 1_E + Y`, `Y = Z 1_{Eᶜ}`, and an input as
`φ = 1_E φ + f`, `f = 1_{Eᶜ} φ`. With the inner source `σ = √Z 1_E φ`,

    ⟪B_Z(k) φ, φ⟫ = ⟨σ, G_k σ⟩ + 2 ∫ √Y f G_k σ + ⟪B_Y(k) f, f⟫,    ‖φ‖² = ‖1_E φ‖² + ‖f‖²

(`inner_bsMul_split`, `norm_sq_split`).

* `negCount_le_of_split`: if, on the inputs annihilated by `m` continuous linear functionals, the
  form `⟪B_Z(k) φ, φ⟫ - ‖φ‖²` is at most `⟪B_Y(k) f, f⟫ - ‖f‖² + ∫ θ f² + ∫ U ψ_f²`
  (`ψ_f = G_k(√Y f)`), and is `≤ 0` when `f = 0`, then `N_Z(k) ≤ N_{Y'}(k) + m` with
  `Y' = Y/(1 - θ) + U`. The outer parts of a positive space annihilated by the functionals form a
  space of inputs of `Y` of the same dimension, to which the rule (rule) applies.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul negCount L2 mulL2)

variable {γ k : ℝ}

/-- Multiplication by `1_E` on `L²`. -/
def restrictL2 (E : Set Plane) (hE : MeasurableSet E) : L2 →L[ℝ] L2 :=
  mulL2 (b := 1) (E.indicator 1) (measurable_one.indicator hE) fun x => by
    by_cases hx : x ∈ E <;> simp [hx]

theorem coeFn_restrictL2 (E : Set Plane) (hE : MeasurableSet E) (φ : L2) :
    (restrictL2 E hE φ : Plane → ℝ) =ᵐ[volume] E.indicator φ := by
  unfold restrictL2
  filter_upwards [LTFixedRank.coeFn_mulL2 (b := 1) (measurable_one.indicator hE) (fun x => by
    by_cases hx : x ∈ E <;> simp [hx]) φ] with x hx
  rw [hx]
  by_cases h : x ∈ E <;> simp [h]

theorem restrictL2_add_compl (E : Set Plane) (hE : MeasurableSet E) (φ : L2) :
    restrictL2 E hE φ + restrictL2 Eᶜ hE.compl φ = φ := by
  ext1
  filter_upwards [Lp.coeFn_add (restrictL2 E hE φ) (restrictL2 Eᶜ hE.compl φ),
    coeFn_restrictL2 E hE φ, coeFn_restrictL2 Eᶜ hE.compl φ] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Set.indicator_self_add_compl_apply]

theorem norm_sq_split (E : Set Plane) (hE : MeasurableSet E) (φ : L2) :
    ‖φ‖ ^ 2 = ‖restrictL2 E hE φ‖ ^ 2 + ‖restrictL2 Eᶜ hE.compl φ‖ ^ 2 := by
  rw [Sources.norm_sq_eq_integral, Sources.norm_sq_eq_integral, Sources.norm_sq_eq_integral]
  have hint : Integrable fun x : Plane => φ x ^ 2 := (Lp.memLp φ).integrable_sq
  have h1 : ∫ x, restrictL2 E hE φ x ^ 2 = ∫ x in E, φ x ^ 2 := by
    rw [← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictL2 E hE φ] with x hx
    rw [hx]
    by_cases h : x ∈ E <;> simp [h]
  have h2 : ∫ x, restrictL2 Eᶜ hE.compl φ x ^ 2 = ∫ x in Eᶜ, φ x ^ 2 := by
    rw [← integral_indicator hE.compl]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictL2 Eᶜ hE.compl φ] with x hx
    rw [hx]
    by_cases h : x ∈ Eᶜ <;> simp [h]
  rw [h1, h2, integral_add_compl hE hint]

theorem srcPot_congr_ae {s t : Plane → ℝ} (h : s =ᵐ[volume] t) (x : Plane) :
    srcPot k s x = srcPot k t x := by
  unfold srcPot
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem sqrt_indicator_compl_mul (Z : Plane → ℝ) (E : Set Plane) (φ : Plane → ℝ) (x : Plane) :
    √(Eᶜ.indicator Z x) * Eᶜ.indicator φ x = √(Z x) * Eᶜ.indicator φ x := by
  by_cases h : x ∈ Eᶜ <;> simp [h]

/-- The form of `B_Z(k)` split at `E`: `⟪B_Z φ, φ⟫ = ⟨σ, G_k σ⟩ + 2 ∫ √Y f G_k σ + ⟪B_Y f, f⟫`
with `σ = √Z 1_E φ`, `Y = Z 1_{Eᶜ}`, `f = 1_{Eᶜ} φ`. -/
theorem inner_bsMul_split (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) {E : Set Plane}
    (hE : MeasurableSet E) (hk : 0 < k) (φ : L2) :
    ⟪bsMul Z k φ, φ⟫_ℝ =
      (∫ x, √(Z x) * E.indicator φ x * srcPot k (fun y => √(Z y) * E.indicator φ y) x) +
      2 * (∫ x, √(Eᶜ.indicator Z x) * restrictL2 Eᶜ hE.compl φ x *
          srcPot k (fun y => √(Z y) * E.indicator φ y) x) +
      ⟪bsMul (Eᶜ.indicator Z) k (restrictL2 Eᶜ hE.compl φ), restrictL2 Eᶜ hE.compl φ⟫_ℝ := by
  set a := restrictL2 E hE φ with ha
  set b := restrictL2 Eᶜ hE.compl φ with hb
  have hY : IsPot γ (Eᶜ.indicator Z) := hZ.indicator hE.compl
  set B := bsMul Z k with hB
  have hBpos : B.IsPositive :=
    LTFixedRank.Cells.bsMul_isPositive' hγ hZ.measurable hZ.nonneg hZ.memLp hk
  set σ : Plane → ℝ := fun y => √(Z y) * E.indicator φ y with hσ
  have hBa : (B a : Plane → ℝ) =ᵐ[volume] fun x => √(Z x) * srcPot k σ x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZ.memLp hZ.measurable hZ.nonneg hk a]
      with x hx
    rw [hx]
    congr 1
    refine srcPot_congr_ae ?_ x
    filter_upwards [coeFn_restrictL2 E hE φ] with y hy
    rw [hy]
  have hsb : (fun y => √(Z y) * b y) =ᵐ[volume] fun y => √(Eᶜ.indicator Z y) * b y := by
    filter_upwards [coeFn_restrictL2 Eᶜ hE.compl φ] with y hy
    rw [hy, sqrt_indicator_compl_mul]
  have hBb : (B b : Plane → ℝ) =ᵐ[volume]
      fun x => √(Z x) * srcPot k (fun y => √(Eᶜ.indicator Z y) * b y) x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZ.memLp hZ.measurable hZ.nonneg hk b]
      with x hx
    rw [hx]
    congr 1
    exact srcPot_congr_ae hsb x
  have hBYb : (bsMul (Eᶜ.indicator Z) k b : Plane → ℝ) =ᵐ[volume]
      fun x => √(Eᶜ.indicator Z x) * srcPot k (fun y => √(Eᶜ.indicator Z y) * b y) x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hY.memLp hY.measurable hY.nonneg hk b]
      with x hx
    rw [hx]
    rfl
  have e1 : ⟪B a, a⟫_ℝ = ∫ x, √(Z x) * E.indicator φ x * srcPot k σ x := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBa, coeFn_restrictL2 E hE φ] with x h1 h2
    rw [h1, h2]
    ring
  have e2 : ⟪B a, b⟫_ℝ = ∫ x, √(Eᶜ.indicator Z x) * b x * srcPot k σ x := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBa, coeFn_restrictL2 Eᶜ hE.compl φ] with x h1 h2
    rw [h1, h2, sqrt_indicator_compl_mul]
    ring
  have e3 : ⟪B b, b⟫_ℝ = ⟪bsMul (Eᶜ.indicator Z) k b, b⟫_ℝ := by
    rw [Sources.inner_eq_integral_mul, Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBb, hBYb, coeFn_restrictL2 Eᶜ hE.compl φ] with x h1 h2 h3
    rw [h1, h2, h3, mul_comm (√(Z x)), mul_comm (√(Eᶜ.indicator Z x)), mul_assoc, mul_assoc,
      sqrt_indicator_compl_mul]
  have hsym : ⟪B b, a⟫_ℝ = ⟪B a, b⟫_ℝ := by
    rw [hBpos.inner_left_eq_inner_right, real_inner_comm]
  have hφ : φ = a + b := (restrictL2_add_compl E hE φ).symm
  conv_lhs => rw [hφ]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym, e1, e2, e3]
  ring

/-- **Counting after a split.** If, on the inputs annihilated by the functionals `ℓ i`, the form
of `Z` is at most the form of `Y = Z 1_{Eᶜ}` at the outer input `f = 1_{Eᶜ} φ` plus
`∫ θ f² + ∫ U ψ_f²`, and is `≤ 0` when `f = 0`, then `N_Z(k) ≤ N_{Y'}(k) + m`,
`Y' = Y/(1 - θ) + U`. -/
theorem negCount_le_of_split (hγ : 0 < γ) {Z U θ : Plane → ℝ} (hZ : IsPot γ Z) (hU : IsPot γ U)
    (hθm : Measurable θ) (hθ0 : ∀ x, 0 ≤ θ x) {θ₀ : ℝ} (hθ₀ : θ₀ < 1) (hθ1 : ∀ x, θ x ≤ θ₀)
    {E : Set Plane} (hE : MeasurableSet E) (hk : 0 < k) {m : ℕ} (ℓ : Fin m → L2 →L[ℝ] ℝ)
    (hform : ∀ φ : L2, (∀ i, ℓ i φ = 0) →
      ⟪bsMul Z k φ, φ⟫_ℝ - ‖φ‖ ^ 2 ≤
        ⟪bsMul (Eᶜ.indicator Z) k (restrictL2 Eᶜ hE.compl φ), restrictL2 Eᶜ hE.compl φ⟫_ℝ -
          ‖restrictL2 Eᶜ hE.compl φ‖ ^ 2 + (∫ x, θ x * restrictL2 Eᶜ hE.compl φ x ^ 2) +
          ∫ x, U x * srcPot k (fun y => √(Eᶜ.indicator Z y) * restrictL2 Eᶜ hE.compl φ y) x ^ 2)
    (hzero : ∀ φ : L2, (∀ i, ℓ i φ = 0) → restrictL2 Eᶜ hE.compl φ = 0 →
      ⟪bsMul Z k φ, φ⟫_ℝ ≤ ‖φ‖ ^ 2) :
    negCount Z k ≤ negCount (rulePot (Eᶜ.indicator Z) U θ) k + m := by
  by_cases h0 : Z =ᵐ[volume] 0
  · rw [negCount_eq_zero_of_ae h0]
    exact bot_le
  have hZa := hZ.admissible h0
  set R := restrictL2 Eᶜ hE.compl with hR
  set Y := Eᶜ.indicator Z with hYdef
  have hY : IsPot γ Y := hZ.indicator hE.compl
  have key : (negCount Z k : ℝ≥0∞) ≤ ((negCount (rulePot Y U θ) k + m : ℕ∞) : ℝ≥0∞) := by
    refine negCount_le_of_posSpace hγ hZa hk fun E₀ hfin _ hpos => ?_
    set L : E₀ →ₗ[ℝ] (Fin m → ℝ) :=
      (LinearMap.pi fun i => ((ℓ i : L2 →L[ℝ] ℝ) : L2 →ₗ[ℝ] ℝ)).comp E₀.subtype with hL
    set V : Submodule ℝ L2 := (LinearMap.ker L).map E₀.subtype with hV
    have hVmem : ∀ v ∈ V, v ∈ E₀ ∧ ∀ i, ℓ i v = 0 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
      refine ⟨w.2, fun i => ?_⟩
      have := congr_fun (LinearMap.mem_ker.1 hw) i
      simpa [hL] using this
    have hinj : Function.Injective ((R : L2 →ₗ[ℝ] L2).domRestrict V) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hne
      have hv0 : (v : L2) ≠ 0 := fun h => hne (Subtype.ext h)
      obtain ⟨hvE, hvℓ⟩ := hVmem v v.2
      have h1 := hpos v hvE hv0
      have h2 := hzero v hvℓ hv
      linarith
    set F := LinearMap.range ((R : L2 →ₗ[ℝ] L2).domRestrict V) with hFdef
    have hF : ∀ f ∈ F, f ≠ 0 → ‖f‖ ^ 2 < ⟪bsMul Y k f, f⟫_ℝ + (∫ x, θ x * f x ^ 2) +
        ∫ x, U x * srcPot k (fun y => √(Y y) * f y) x ^ 2 := by
      intro f hf hf0
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hf
      have hv0 : (v : L2) ≠ 0 := by
        intro h
        apply hf0
        rw [LinearMap.domRestrict_apply, h, map_zero]
      obtain ⟨hvE, hvℓ⟩ := hVmem v v.2
      have h1 := hpos v hvE hv0
      have h2 := hform v hvℓ
      simp only [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe] at h2 ⊢
      linarith
    have hrule := rule hγ hY hU hθm hθ0 hθ₀ hθ1 hk F hF
    have hrank := LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank ℝ (LinearMap.range L) ≤ m :=
      (Submodule.finrank_le _).trans (by simp)
    have hVk : Module.finrank ℝ V = Module.finrank ℝ (LinearMap.ker L) :=
      (Submodule.equivMapOfInjective _ E₀.injective_subtype _).finrank_eq.symm
    have hFV : Module.finrank ℝ F = Module.finrank ℝ V := LinearMap.finrank_range_of_inj hinj
    have hle : (Module.finrank ℝ E₀ : ℕ∞) ≤ negCount (rulePot Y U θ) k + m := by
      have h3 : Module.finrank ℝ E₀ ≤ Module.finrank ℝ F + m := by omega
      calc (Module.finrank ℝ E₀ : ℕ∞) ≤ (Module.finrank ℝ F : ℕ∞) + m := by exact_mod_cast h3
        _ ≤ negCount (rulePot Y U θ) k + m := by gcongr
    exact_mod_cast hle
  exact_mod_cast key

end LTSmallExp.Disks
