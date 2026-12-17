import LTSmallExp.Disks.Unit
import LTSmallExp.Disks.EmptyGap
import LTSmallExp.Trace.CircleMean

/-!
# Lemma `empty`: the count after the charge and the angular modes (paper, lines 345–366)

Split at `E = B(x, a)`: `X = Z 1_E`, `Y = Z 1_{Eᶜ}`, and an input `φ` into `1_E φ` and
`f = 1_{Eᶜ} φ`; `σ = √Z 1_E φ`, `ψ_φ = G_k(√Y f)`.

* `negCount_le_of_split'`: `negCount_le_of_split` for linear (not necessarily continuous)
  functionals.
* `cross_eq`: the cross term is symmetric, `∫ √Y f G_k σ = ∫ σ ψ_φ`.
* `modeFun`: the functional `φ ↦ ∫_0^{2π} ψ_φ(c + ρ e(θ)) w(θ) dθ`, linear in `φ`.
* `negCount_le_of_density`: if on the inputs annihilated by `m` linear functionals the inner form
  has the gap `⟨σ, G_k σ⟩ ≤ (1 - η) ‖1_E φ‖²` and `∫ X ψ_φ² ≤ η ∫ U ψ_φ²`, then
  `N_Z(k) ≤ N_{Y + U}(k) + m`: by `2 |∫ σ ψ_φ| ≤ η ‖1_E φ‖² + η⁻¹ ∫ X ψ_φ²` the form of `Z` is at
  most the form of `Y` at `f` plus `∫ U ψ_φ²`.
* `negCount_le_of_modes`: the same with the `2m + 1` functionals given by the charge
  `∫ √Z 1_E φ` and the angular modes `cos(jθ)`, `sin(jθ)`, `j < m`, of `ψ_φ` on the circle of
  radius `ρ` about `x`.
-/

open MeasureTheory Metric Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul negCount L2)
open LTSmallExp.Trace (circlePt)

variable {γ k : ℝ}

/-- **Counting after a split**, for linear functionals: `negCount_le_of_split` with `ℓ i` linear
maps. -/
theorem negCount_le_of_split' (hγ : 0 < γ) {Z U θ : Plane → ℝ} (hZ : IsPot γ Z) (hU : IsPot γ U)
    (hθm : Measurable θ) (hθ0 : ∀ x, 0 ≤ θ x) {θ₀ : ℝ} (hθ₀ : θ₀ < 1) (hθ1 : ∀ x, θ x ≤ θ₀)
    {E : Set Plane} (hE : MeasurableSet E) (hk : 0 < k) {m : ℕ} (ℓ : Fin m → L2 →ₗ[ℝ] ℝ)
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
    set L : E₀ →ₗ[ℝ] (Fin m → ℝ) := (LinearMap.pi fun i => ℓ i).comp E₀.subtype with hL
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

/-- **The cross term is symmetric**: `∫ √Y f G_k σ = ∫ σ G_k(√Y f)` with `σ = √Z 1_E φ`,
`Y = Z 1_{Eᶜ}`, `f = 1_{Eᶜ} φ`. -/
theorem cross_eq (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z) {E : Set Plane}
    (hE : MeasurableSet E) (hk : 0 < k) (φ : L2) :
    ∫ x, √(Eᶜ.indicator Z x) * restrictL2 Eᶜ hE.compl φ x *
        srcPot k (fun y => √(Z y) * E.indicator φ y) x =
      ∫ x, √(Z x) * E.indicator φ x *
        srcPot k (fun y => √(Eᶜ.indicator Z y) * restrictL2 Eᶜ hE.compl φ y) x := by
  set a := restrictL2 E hE φ with ha
  set b := restrictL2 Eᶜ hE.compl φ with hb
  set B := bsMul Z k with hB
  have hBpos : B.IsPositive :=
    LTFixedRank.Cells.bsMul_isPositive' hγ hZ.measurable hZ.nonneg hZ.memLp hk
  have hBa : (B a : Plane → ℝ) =ᵐ[volume]
      fun x => √(Z x) * srcPot k (fun y => √(Z y) * E.indicator φ y) x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZ.memLp hZ.measurable hZ.nonneg hk a]
      with x hx
    rw [hx]
    congr 1
    refine srcPot_congr_ae ?_ x
    filter_upwards [coeFn_restrictL2 E hE φ] with y hy
    rw [hy]
  have hBb : (B b : Plane → ℝ) =ᵐ[volume]
      fun x => √(Z x) * srcPot k (fun y => √(Eᶜ.indicator Z y) * b y) x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZ.memLp hZ.measurable hZ.nonneg hk b]
      with x hx
    rw [hx]
    congr 1
    refine srcPot_congr_ae ?_ x
    filter_upwards [coeFn_restrictL2 Eᶜ hE.compl φ] with y hy
    rw [hy, sqrt_indicator_compl_mul]
  have e1 : ⟪B a, b⟫_ℝ = ∫ x, √(Eᶜ.indicator Z x) * b x *
      srcPot k (fun y => √(Z y) * E.indicator φ y) x := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBa, coeFn_restrictL2 Eᶜ hE.compl φ] with x h1 h2
    rw [h1, h2, sqrt_indicator_compl_mul]
    ring
  have e2 : ⟪B b, a⟫_ℝ = ∫ x, √(Z x) * E.indicator φ x *
      srcPot k (fun y => √(Eᶜ.indicator Z y) * b y) x := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBb, coeFn_restrictL2 E hE φ] with x h1 h2
    rw [h1, h2]
    ring
  rw [← e1, ← e2, hBpos.inner_left_eq_inner_right]
  exact real_inner_comm _ _

/-! ### Mode functionals -/

theorem srcPot_restrict_add (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) {F : Set Plane}
    (hF : MeasurableSet F) (hk : 0 < k) (φ φ' : L2) (p : Plane) :
    srcPot k (fun y => √(Y y) * restrictL2 F hF (φ + φ') y) p =
      srcPot k (fun y => √(Y y) * restrictL2 F hF φ y) p +
        srcPot k (fun y => √(Y y) * restrictL2 F hF φ' y) p := by
  have hr := one_lt_pot_exponent hγ
  have h1 := memLp_sqrt_pot_mul hγ hY (Lp.memLp (restrictL2 F hF φ))
  have h2 := memLp_sqrt_pot_mul hγ hY (Lp.memLp (restrictL2 F hF φ'))
  rw [srcPot_congr_ae (t := fun y => √(Y y) * restrictL2 F hF φ y +
    √(Y y) * restrictL2 F hF φ' y)]
  · unfold srcPot
    rw [← integral_add
      (integrable_freeKernel_mul_of_abs_le hk hr h1 h1.aestronglyMeasurable (fun _ => le_rfl) p)
      (integrable_freeKernel_mul_of_abs_le hk hr h2 h2.aestronglyMeasurable (fun _ => le_rfl) p)]
    congr 1
    funext y
    ring
  · rw [map_add]
    filter_upwards [Lp.coeFn_add (restrictL2 F hF φ) (restrictL2 F hF φ')] with y hy
    rw [hy, Pi.add_apply, mul_add]

theorem srcPot_restrict_smul {Y : Plane → ℝ} {F : Set Plane} (hF : MeasurableSet F) (c : ℝ)
    (φ : L2) (p : Plane) :
    srcPot k (fun y => √(Y y) * restrictL2 F hF (c • φ) y) p =
      c * srcPot k (fun y => √(Y y) * restrictL2 F hF φ y) p := by
  rw [srcPot_congr_ae (t := fun y => c * (√(Y y) * restrictL2 F hF φ y)), srcPot_const_mul]
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (restrictL2 F hF φ)] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]
  ring

theorem continuous_srcPot_restrict (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y)
    {F : Set Plane} (hF : MeasurableSet F) (hk : 0 < k) (φ : L2) :
    Continuous (srcPot k (fun y => √(Y y) * restrictL2 F hF φ y)) :=
  continuous_srcPot hk (one_lt_pot_exponent hγ) (memLp_sqrt_pot_mul hγ hY (Lp.memLp _))

theorem continuous_circle_mul {ψ : Plane → ℝ} (hψ : Continuous ψ) (c : Plane) (ρ : ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) : Continuous fun θ => ψ (c + ρ • circlePt θ) * w θ := by
  have := Trace.continuous_circlePt
  fun_prop

/-- The functional `φ ↦ ∫_0^{2π} ψ_φ(c + ρ e(θ)) w(θ) dθ`, `ψ_φ = G_k(√Y 1_F φ)`. -/
def modeFun (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) {F : Set Plane} (hF : MeasurableSet F)
    (hk : 0 < k) (c : Plane) (ρ : ℝ) (w : ℝ → ℝ) (hw : Continuous w) : L2 →ₗ[ℝ] ℝ where
  toFun φ := ∫ θ in (0 : ℝ)..(2 * π),
    srcPot k (fun y => √(Y y) * restrictL2 F hF φ y) (c + ρ • circlePt θ) * w θ
  map_add' φ φ' := by
    have hc : ∀ φ : L2, Continuous fun θ =>
        srcPot k (fun y => √(Y y) * restrictL2 F hF φ y) (c + ρ • circlePt θ) * w θ := fun φ =>
      continuous_circle_mul (continuous_srcPot_restrict hγ hY hF hk φ) c ρ hw
    simp only [srcPot_restrict_add hγ hY hF hk, add_mul]
    exact intervalIntegral.integral_add ((hc φ).intervalIntegrable _ _)
      ((hc φ').intervalIntegrable _ _)
  map_smul' r φ := by
    simp only [srcPot_restrict_smul hF, RingHom.id_apply, smul_eq_mul, mul_assoc]
    exact intervalIntegral.integral_const_mul _ _

theorem modeFun_apply (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) {F : Set Plane}
    (hF : MeasurableSet F) (hk : 0 < k) (c : Plane) (ρ : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (φ : L2) :
    modeFun hγ hY hF hk c ρ w hw φ = ∫ θ in (0 : ℝ)..(2 * π),
      srcPot k (fun y => √(Y y) * restrictL2 F hF φ y) (c + ρ • circlePt θ) * w θ := rfl

/-! ### The count -/

/-- **The count after a density bound**: if on the inputs annihilated by `ℓ` the inner form has
the gap `⟨σ, G_k σ⟩ ≤ (1 - η) ‖1_E φ‖²` and `∫ X ψ_φ² ≤ η ∫ U ψ_φ²`, then
`N_Z(k) ≤ N_{Y + U}(k) + m`. -/
theorem negCount_le_of_density (hγ : 0 < γ) {Z U : Plane → ℝ} (hZ : IsPot γ Z) (hU : IsPot γ U)
    (x : Plane) (a : ℝ) (hk : 0 < k) {m : ℕ} (ℓ : Fin m → L2 →ₗ[ℝ] ℝ) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ φ : L2, (∀ i, ℓ i φ = 0) →
      ∫ y, √(Z y) * (ball x a).indicator φ y *
          srcPot k (fun z => √(Z z) * (ball x a).indicator φ z) y ≤
        (1 - η) * ∫ y, (ball x a).indicator φ y ^ 2)
    (hdens : ∀ φ : L2, (∀ i, ℓ i φ = 0) →
      ∫ y, core Z x a y * srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
          restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z) y ^ 2 ≤
        η * ∫ y, U y * srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
          restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z) y ^ 2) :
    negCount Z k ≤ negCount (rulePot ((ball x a)ᶜ.indicator Z) U 0) k + m := by
  have hEm : MeasurableSet (ball x a) := measurableSet_ball
  have hY : IsPot γ ((ball x a)ᶜ.indicator Z) := hZ.indicator hEm.compl
  have hr := one_lt_pot_exponent hγ
  have hX := isPot_core hZ x a
  have hXi : Integrable (core Z x a) :=
    (integrable_indicator_iff hEm).2 (((hZ.locallyIntegrable hγ).integrableOn_isCompact
      (isCompact_closedBall x a)).mono_set ball_subset_closedBall)
  have hform : ∀ φ : L2, (∀ i, ℓ i φ = 0) →
      ⟪bsMul Z k φ, φ⟫_ℝ - ‖φ‖ ^ 2 ≤
        ⟪bsMul ((ball x a)ᶜ.indicator Z) k (restrictL2 (ball x a)ᶜ hEm.compl φ),
            restrictL2 (ball x a)ᶜ hEm.compl φ⟫_ℝ -
          ‖restrictL2 (ball x a)ᶜ hEm.compl φ‖ ^ 2 +
          (∫ y, (0 : Plane → ℝ) y * restrictL2 (ball x a)ᶜ hEm.compl φ y ^ 2) +
          ∫ y, U y * srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
            restrictL2 (ball x a)ᶜ hEm.compl φ z) y ^ 2 := by
    intro φ hφ
    have hsplit := inner_bsMul_split hγ hZ hEm hk φ
    rw [cross_eq hγ hZ hEm hk φ] at hsplit
    have hnorm := norm_sq_split (ball x a) hEm φ
    rw [norm_sq_restrictL2] at hnorm
    have hg := hgap φ hφ
    have hd := hdens φ hφ
    have hsrc := memLp_sqrt_pot_mul hγ hY (Lp.memLp (restrictL2 (ball x a)ᶜ hEm.compl φ))
    set ψ := srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
      restrictL2 (ball x a)ᶜ hEm.compl φ z) with hψ
    set u : Plane → ℝ := (ball x a).indicator φ with hu
    have h0 : ∫ y, (0 : Plane → ℝ) y * restrictL2 (ball x a)ᶜ hEm.compl φ y ^ 2 = 0 := by simp
    rw [h0, hsplit, hnorm]
    obtain ⟨M, hM⟩ := srcPot_bounded hk hr hsrc
    have hψc : Continuous ψ := continuous_srcPot hk hr hsrc
    have huL : MemLp u 2 volume := memLp_indicator_L2 _ hEm φ
    have hu2 : Integrable fun y => u y ^ 2 := huL.integrable_sq
    have hXψ : Integrable fun y => core Z x a y * ψ y ^ 2 := by
      refine (hXi.mul_const (M ^ 2)).mono'
        (hX.measurable.aestronglyMeasurable.mul (hψc.aestronglyMeasurable.pow 2))
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hX.nonneg y), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM y) 2) (hX.nonneg y)
    have hpt : ∀ y, 2 * |√(Z y) * u y * ψ y| ≤
        η * u y ^ 2 + η⁻¹ * (core Z x a y * ψ y ^ 2) := by
      intro y
      have e : √(Z y) * u y * ψ y = u y * (√(core Z x a y) * ψ y) := by
        by_cases hy : y ∈ ball x a
        · simp only [hu, core, Set.indicator_of_mem hy]
          ring
        · simp [hu, Set.indicator_of_notMem hy]
      have hsq : core Z x a y * ψ y ^ 2 = |√(core Z x a y) * ψ y| ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (hX.nonneg y)]
      rw [e, hsq, abs_mul, ← sq_abs (u y)]
      set A := |u y|
      set B := |√(core Z x a y) * ψ y|
      have h1 : 0 ≤ η⁻¹ * (η * A - B) ^ 2 := by positivity
      have e2 : η⁻¹ * (η * A - B) ^ 2 = η * A ^ 2 + η⁻¹ * B ^ 2 - 2 * (A * B) := by
        field_simp
        ring
      linarith
    have hcross : Integrable fun y => √(Z y) * u y * ψ y := by
      refine (((hu2.const_mul η).add (hXψ.const_mul η⁻¹)).div_const 2).mono'
        ((hZ.measurable.sqrt.aestronglyMeasurable.mul huL.aestronglyMeasurable).mul
          hψc.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      have := hpt y
      simp only [Pi.add_apply]
      linarith
    have hI₂ : 2 * (∫ y, √(Z y) * u y * ψ y) ≤
        η * (∫ y, u y ^ 2) + η⁻¹ * ∫ y, core Z x a y * ψ y ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hu2.const_mul η) (hXψ.const_mul η⁻¹)]
      exact integral_mono (hcross.const_mul 2) ((hu2.const_mul η).add (hXψ.const_mul η⁻¹))
        fun y => (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le).trans (hpt y)
    have hU' : η⁻¹ * ∫ y, core Z x a y * ψ y ^ 2 ≤ ∫ y, U y * ψ y ^ 2 := by
      rw [inv_mul_le_iff₀ hη]
      exact hd
    linarith
  have hzero : ∀ φ : L2, (∀ i, ℓ i φ = 0) → restrictL2 (ball x a)ᶜ hEm.compl φ = 0 →
      ⟪bsMul Z k φ, φ⟫_ℝ ≤ ‖φ‖ ^ 2 := by
    intro φ hφ hf0
    have h := hform φ hφ
    have hψ0 : ∀ y, srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) * (0 : L2) z) y = 0 :=
      fun y => by
        rw [srcPot_congr_ae (t := 0)]
        · exact srcPot_zero k y
        · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with z hz
          simp
    rw [hf0] at h
    simp only [hψ0] at h
    simp at h
    linarith
  exact negCount_le_of_split' hγ hZ hU measurable_zero (fun _ => le_rfl)
    (by norm_num : (1 / 2 : ℝ) < 1) (fun _ => by norm_num) hEm hk ℓ hform hzero

/-- **The count after the charge and the angular modes**: with the charge `∫ √Z 1_E φ` and the
modes `cos(jθ)`, `sin(jθ)`, `j < m`, of `ψ_φ` on the circle of radius `ρ` about `x`,
`N_Z(k) ≤ N_{Y + U}(k) + 2m + 1` as soon as the neutral gap and the density bound hold. -/
theorem negCount_le_of_modes (hγ : 0 < γ) {Z U : Plane → ℝ} (hZ : IsPot γ Z) (hU : IsPot γ U)
    (x : Plane) (a ρ : ℝ) (hk : 0 < k) (m : ℕ) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ φ : L2, ∫ y, √(Z y) * (ball x a).indicator φ y = 0 →
      ∫ y, √(Z y) * (ball x a).indicator φ y *
          srcPot k (fun z => √(Z z) * (ball x a).indicator φ z) y ≤
        (1 - η) * ∫ y, (ball x a).indicator φ y ^ 2)
    (hdens : ∀ φ : L2, (∀ j : ℕ, j < m →
        (∫ θ in (0 : ℝ)..(2 * π), srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
          restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z) (x + ρ • circlePt θ) *
            Real.cos (j * θ)) = 0 ∧
        (∫ θ in (0 : ℝ)..(2 * π), srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
          restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z) (x + ρ • circlePt θ) *
            Real.sin (j * θ)) = 0) →
      ∫ y, core Z x a y * srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
          restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z) y ^ 2 ≤
        η * ∫ y, U y * srcPot k (fun z => √((ball x a)ᶜ.indicator Z z) *
          restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z) y ^ 2) :
    negCount Z k ≤ negCount (rulePot ((ball x a)ᶜ.indicator Z) U 0) k + (m + m + 1 : ℕ) := by
  have hEm : MeasurableSet (ball x a) := measurableSet_ball
  have hY : IsPot γ ((ball x a)ᶜ.indicator Z) := hZ.indicator hEm.compl
  have hw : MemLp (fun y => (fun _ : Plane => (1 : ℝ)) y * √(Z y) * (ball x a).indicator 1 y) 2
      volume :=
    memLp_weight hZ.measurable hZ.nonneg (hZ.locallyIntegrable hγ) measurable_const (c := 1)
      (fun _ _ => by simp)
  set charge : L2 →ₗ[ℝ] ℝ := (weightFunctional Z x a (fun _ => 1) : L2 →ₗ[ℝ] ℝ) with hcharge
  have hch : ∀ φ : L2, charge φ = ∫ y, √(Z y) * (ball x a).indicator φ y := fun φ => by
    rw [hcharge, ContinuousLinearMap.coe_coe, weightFunctional_apply (P := fun _ => (1 : ℝ)) hw φ]
    simp
  set cosF : Fin m → L2 →ₗ[ℝ] ℝ := fun j =>
    modeFun hγ hY hEm.compl hk x ρ (fun θ => Real.cos ((j : ℕ) * θ)) (by fun_prop) with hcosF
  set sinF : Fin m → L2 →ₗ[ℝ] ℝ := fun j =>
    modeFun hγ hY hEm.compl hk x ρ (fun θ => Real.sin ((j : ℕ) * θ)) (by fun_prop) with hsinF
  have hle := negCount_le_of_density hγ hZ hU x a hk (Matrix.vecCons charge (Fin.append cosF sinF))
    hη (fun φ hφ => hgap φ (by rw [← hch]; simpa using hφ 0)) (fun φ hφ => hdens φ fun j hj => by
      have hc := hφ (Fin.succ (Fin.castAdd m ⟨j, hj⟩))
      have hs := hφ (Fin.succ (Fin.natAdd m ⟨j, hj⟩))
      simp only [Matrix.cons_val_succ, Fin.append_left, Fin.append_right, hcosF, hsinF,
        modeFun_apply] at hc hs
      exact ⟨hc, hs⟩)
  exact hle

end LTSmallExp.Disks
