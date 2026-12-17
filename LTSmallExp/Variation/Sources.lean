import LTSmallExp.Variation.PosSpace
import LTSmallExp.Foundations.SourcePot
import LTFixedRank.Spectral.Resolvent.Kernel
import LTFixedRank.Selection.Cells.BsMul

/-!
# Source coordinates and the rule (rule) (paper, lines 216–228)

An input of a potential `W` at momentum `k` is a vector `g ∈ L²`; its source is `√W g`, its
penalty `‖g‖²`, and the form `⟪B_W(k) g, g⟫ - ‖g‖²` is the `G_k`-energy of the source less the
penalty. Its positive spaces count `N_W(k)` (`Variation/PosSpace.lean`).

* `finrank_le_negCount_of_map`: if a linear map `Φ` into `L²` makes the form of `W` positive at
  the image of every nonzero vector of `F`, then `dim F ≤ N_W(k)` (`Φ` is injective on `F`).
* `rule` (lines 222–228): for potentials `Y, U`, a measurable density `0 ≤ θ ≤ θ₀ < 1`, and a
  space `F` of inputs of `Y` with `‖f‖² < ⟪B_Y(k) f, f⟫ + ∫ θ f² + ∫ U ψ_f²` for `0 ≠ f ∈ F`,
  where `ψ_f = G_k(√Y f)` (`srcPot`), we have `dim F ≤ N_{Y'}(k)` for `Y' = Y/(1 - θ) + U`
  (`rulePot`).

Proof of `rule`. The inputs `√(1 - θ) f` for `Y/(1 - θ)` and `√U ψ_f` for `U` have the sum of
sources `s = √Y f + U ψ_f = √Y' g`, `g = (√Y f + U ψ_f)/√Y'`, and penalties
`∫ (1 - θ) f² + ∫ U ψ_f² ≥ ‖g‖²` (Cauchy–Schwarz: minimizing the penalties for a given sum). The
energy of `s` is `⟪B_Y f, f⟫ + 2 ∫ U ψ_f² + ⟨U ψ_f, U ψ_f⟩_k ≥ ⟪B_Y f, f⟫ + 2 ∫ U ψ_f²`, since
`G_k(√Y f) = ψ_f` and the self-energy is nonnegative. So the form of `Y'` at `g` is at least
`⟪B_Y f, f⟫ - ‖f‖² + ∫ θ f² + ∫ U ψ_f² > 0`. All pairings are values of the quadratic form of
`B = B_{Y'}(k)`: `g = m₁ f + m₂ B(m₁ f)` with the multipliers `m₁ = √Y/√Y'` and `m₂ = U/Y'`
(`ruleMul₁`, `ruleMul₂`), and `B(m₁ f) = √Y' ψ_f`; in particular `∫ Y' ψ_f² < ∞`.
-/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp

open LTFixedRank (bsMul negCount L2 freeKernel mulL2)

variable {γ k : ℝ}

namespace Sources

theorem inner_eq_integral_mul (f g : L2) : ⟪f, g⟫_ℝ = ∫ x : Plane, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Real.inner_apply _ _

theorem norm_sq_eq_integral (f : L2) : ‖f‖ ^ 2 = ∫ x : Plane, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul]
  simp only [sq]

end Sources

/-! ### Positive images -/

/-- If a linear map `Φ` into `L²` carries every nonzero vector `v` of `F` to an input `g = Φ v`
of `W` with `‖g‖² < ⟪B_W(k) g, g⟫`, then `dim F ≤ N_W(k)`. -/
theorem finrank_le_negCount_of_map (hγ : 0 < γ) {W : Plane → ℝ} (hW : IsPot γ W) (hk : 0 < k)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : V →ₗ[ℝ] L2) (F : Submodule ℝ V)
    (hF : ∀ v ∈ F, v ≠ 0 → ‖Φ v‖ ^ 2 < ⟪bsMul W k (Φ v), Φ v⟫_ℝ) :
    (Module.finrank ℝ F : ℕ∞) ≤ negCount W k := by
  have hinj : Function.Injective (Φ.domRestrict F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h
    have hv0 : (v : V) ≠ 0 := fun h' => h (Subtype.ext h')
    have h1 := hF v v.2 hv0
    have hv' : Φ v = 0 := hv
    rw [hv', map_zero, inner_zero_right, norm_zero] at h1
    norm_num at h1
  have hE : IsPosSpace (bsMul W k) (LinearMap.range (Φ.domRestrict F)) := by
    intro u hu hu0
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hu
    have hv0 : (v : V) ≠ 0 := by
      intro h
      apply hu0
      rw [LinearMap.domRestrict_apply, h, map_zero]
    exact hF v v.2 hv0
  rw [← LinearMap.finrank_range_of_inj hinj]
  by_cases h0 : W =ᵐ[volume] 0
  · have hbot : LinearMap.range (Φ.domRestrict F) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      by_contra hne
      have h1 := hE u hu hne
      rw [LTFixedRank.Cells.bsMul_eq_zero_of_ae h0, zero_apply, inner_zero_left] at h1
      exact absurd h1 (not_lt.2 (sq_nonneg _))
    rw [hbot, finrank_bot]
    simp
  · exact finrank_le_negCount hγ (hW.admissible h0) hk hE

/-! ### The rule (rule) -/

/-- The potential `Y' = Y/(1 - θ) + U` of the rule (rule). -/
def rulePot (Y U θ : Plane → ℝ) (x : Plane) : ℝ := Y x / (1 - θ x) + U x

/-- The multiplier `√Y/√Y'` of the rule. -/
def ruleMul₁ (Y U θ : Plane → ℝ) (x : Plane) : ℝ := √(Y x) / √(rulePot Y U θ x)

/-- The multiplier `U/Y'` of the rule. -/
def ruleMul₂ (Y U θ : Plane → ℝ) (x : Plane) : ℝ := U x / rulePot Y U θ x

section Rule

variable {Y U θ : Plane → ℝ} {θ₀ : ℝ}

/-- `Y/(1 - θ) + U` is a potential for potentials `Y, U` and measurable `θ ≤ θ₀ < 1`. -/
theorem isPot_rulePot (hY : IsPot γ Y) (hU : IsPot γ U) (hθm : Measurable θ) (hθ₀ : θ₀ < 1)
    (hθ1 : ∀ x, θ x ≤ θ₀) : IsPot γ (rulePot Y U θ) := by
  have hpos : ∀ x, 0 < 1 - θ x := fun x => by linarith [hθ1 x]
  have h1 : IsPot γ (fun x => Y x / (1 - θ x)) := by
    refine (hY.const_mul (c := (1 - θ₀)⁻¹) (by rw [inv_nonneg]; linarith)).of_le
      (hY.measurable.div (measurable_const.sub hθm))
      (fun x => div_nonneg (hY.nonneg x) (hpos x).le) (fun x => ?_)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith [hθ1 x]))
      (hY.nonneg x)
  exact h1.add hU

theorem rulePot_nonneg (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x) (hθ1 : ∀ x, θ x < 1)
    (x : Plane) : 0 ≤ rulePot Y U θ x :=
  add_nonneg (div_nonneg (hY0 x) (by linarith [hθ1 x])) (hU0 x)

theorem le_rulePot_left (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x) (hθ0 : ∀ x, 0 ≤ θ x)
    (hθ1 : ∀ x, θ x < 1) (x : Plane) : Y x ≤ rulePot Y U θ x :=
  (le_div_self (hY0 x) (by linarith [hθ1 x]) (by linarith [hθ0 x])).trans
    (le_add_of_nonneg_right (hU0 x))

theorem le_rulePot_right (hY0 : ∀ x, 0 ≤ Y x) (hθ1 : ∀ x, θ x < 1) (x : Plane) :
    U x ≤ rulePot Y U θ x :=
  le_add_of_nonneg_left (div_nonneg (hY0 x) (by linarith [hθ1 x]))

theorem sqrt_rulePot_mul_ruleMul₁ (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x)
    (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x < 1) (x : Plane) :
    √(rulePot Y U θ x) * ruleMul₁ Y U θ x = √(Y x) := by
  have hle := le_rulePot_left hY0 hU0 hθ0 hθ1 x
  rw [ruleMul₁]
  rcases eq_or_lt_of_le (rulePot_nonneg hY0 hU0 hθ1 x) with h | h
  · rw [← h, Real.sqrt_zero, zero_mul, le_antisymm (h ▸ hle) (hY0 x), Real.sqrt_zero]
  · exact mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne'

theorem ruleMul₂_mul_rulePot (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x) (hθ1 : ∀ x, θ x < 1)
    (x : Plane) : ruleMul₂ Y U θ x * rulePot Y U θ x = U x := by
  have hle := le_rulePot_right (U := U) hY0 hθ1 x
  rw [ruleMul₂]
  rcases eq_or_lt_of_le (rulePot_nonneg hY0 hU0 hθ1 x) with h | h
  · rw [← h, mul_zero, le_antisymm (h ▸ hle) (hU0 x)]
  · exact div_mul_cancel₀ _ h.ne'

theorem abs_ruleMul₁_le (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x) (hθ0 : ∀ x, 0 ≤ θ x)
    (hθ1 : ∀ x, θ x < 1) (x : Plane) : |ruleMul₁ Y U θ x| ≤ 1 := by
  rw [ruleMul₁, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (le_rulePot_left hY0 hU0 hθ0 hθ1 x))
    (Real.sqrt_nonneg _)

theorem abs_ruleMul₂_le (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x) (hθ1 : ∀ x, θ x < 1)
    (x : Plane) : |ruleMul₂ Y U θ x| ≤ 1 := by
  rw [ruleMul₂, abs_of_nonneg (div_nonneg (hU0 x) (rulePot_nonneg hY0 hU0 hθ1 x))]
  exact div_le_one_of_le₀ (le_rulePot_right hY0 hθ1 x) (rulePot_nonneg hY0 hU0 hθ1 x)

/-- Minimizing the penalties for a given sum of sources, pointwise: with `w = Y'(x)`,
`(m₁ F + m₂ √w P)² = (√Y F + U P)²/w ≤ (1 - θ) F² + U P²` (Cauchy–Schwarz). -/
theorem sq_ruleMul_le (hY0 : ∀ x, 0 ≤ Y x) (hU0 : ∀ x, 0 ≤ U x) (hθ1 : ∀ x, θ x < 1)
    (x : Plane) (F P : ℝ) :
    (ruleMul₁ Y U θ x * F + ruleMul₂ Y U θ x * (√(rulePot Y U θ x) * P)) ^ 2 ≤
      (1 - θ x) * F ^ 2 + U x * P ^ 2 := by
  have hs : 0 < 1 - θ x := by linarith [hθ1 x]
  have hu := hU0 x
  have hrhs : 0 ≤ (1 - θ x) * F ^ 2 + U x * P ^ 2 := by positivity
  rcases eq_or_lt_of_le (rulePot_nonneg hY0 hU0 hθ1 x) with h | h
  · rw [ruleMul₁, ruleMul₂, ← h, Real.sqrt_zero, div_zero, div_zero, zero_mul, zero_mul,
      add_zero]
    norm_num
    exact hrhs
  · obtain ⟨r, hr0, hrw⟩ : ∃ r, 0 < r ∧ r ^ 2 = rulePot Y U θ x :=
      ⟨√(rulePot Y U θ x), Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
    have hsr : √(rulePot Y U θ x) = r := by rw [← hrw, Real.sqrt_sq hr0.le]
    rw [ruleMul₁, ruleMul₂, hsr, ← hrw]
    rw [rulePot] at hrw
    set s := 1 - θ x
    set c := √(Y x)
    have hc : c ^ 2 = Y x := Real.sq_sqrt (hY0 x)
    rw [← hc] at hrw
    have e : c / r * F + U x / r ^ 2 * (r * P) = (c * F + U x * P) / r := by
      field_simp
    rw [e, div_pow, div_le_iff₀ (by positivity), hrw]
    have key : ((s * F ^ 2 + U x * P ^ 2) * (c ^ 2 / s + U x)) - (c * F + U x * P) ^ 2 =
        U x / s * (s * F - c * P) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg (div_nonneg hu hs.le) (sq_nonneg (s * F - c * P))]

end Rule

theorem measurable_rulePot {Y U θ : Plane → ℝ} (hY : Measurable Y) (hU : Measurable U)
    (hθ : Measurable θ) : Measurable (rulePot Y U θ) :=
  (hY.div (measurable_const.sub hθ)).add hU

theorem measurable_ruleMul₁ {Y U θ : Plane → ℝ} (hY : Measurable Y) (hU : Measurable U)
    (hθ : Measurable θ) : Measurable (ruleMul₁ Y U θ) :=
  hY.sqrt.div (measurable_rulePot hY hU hθ).sqrt

theorem measurable_ruleMul₂ {Y U θ : Plane → ℝ} (hY : Measurable Y) (hU : Measurable U)
    (hθ : Measurable θ) : Measurable (ruleMul₂ Y U θ) :=
  hU.div (measurable_rulePot hY hU hθ)

/-- **The rule (rule)** (paper, lines 222–228). Let `Y, U` be potentials, `θ` measurable with
`0 ≤ θ ≤ θ₀ < 1`, `k > 0`, and `F` a space of inputs of `Y` such that for `0 ≠ f ∈ F`,
`‖f‖² < ⟪B_Y(k) f, f⟫ + ∫ θ f² + ∫ U ψ_f²`, `ψ_f = G_k(√Y f)`. Then `dim F ≤ N_{Y'}(k)` for
`Y' = Y/(1 - θ) + U`: the increase `∫ θ f² + ∫ U ψ_f²` of the form is covered by replacing `Y`
by `Y'`. -/
theorem rule (hγ : 0 < γ) {Y U θ : Plane → ℝ} (hY : IsPot γ Y) (hU : IsPot γ U)
    (hθm : Measurable θ) (hθ0 : ∀ x, 0 ≤ θ x) {θ₀ : ℝ} (hθ₀ : θ₀ < 1) (hθ1 : ∀ x, θ x ≤ θ₀)
    (hk : 0 < k) (F : Submodule ℝ L2)
    (hF : ∀ f ∈ F, f ≠ 0 → ‖f‖ ^ 2 < ⟪bsMul Y k f, f⟫_ℝ + (∫ x, θ x * f x ^ 2) +
      ∫ x, U x * srcPot k (fun y => √(Y y) * f y) x ^ 2) :
    (Module.finrank ℝ F : ℕ∞) ≤ negCount (rulePot Y U θ) k := by
  have hθlt : ∀ x, θ x < 1 := fun x => (hθ1 x).trans_lt hθ₀
  have hW : IsPot γ (rulePot Y U θ) := isPot_rulePot hY hU hθm hθ₀ hθ1
  have hm₁m := measurable_ruleMul₁ hY.measurable hU.measurable hθm
  have hm₂m := measurable_ruleMul₂ hY.measurable hU.measurable hθm
  have hm₁b := abs_ruleMul₁_le hY.nonneg hU.nonneg hθ0 hθlt
  have hm₂b := abs_ruleMul₂_le hY.nonneg hU.nonneg hθlt
  set M₁ := mulL2 (ruleMul₁ Y U θ) hm₁m hm₁b
  set M₂ := mulL2 (ruleMul₂ Y U θ) hm₂m hm₂b
  set B := bsMul (rulePot Y U θ) k with hB
  have hBpos : B.IsPositive :=
    LTFixedRank.Cells.bsMul_isPositive' hγ hW.measurable hW.nonneg hW.memLp hk
  refine finrank_le_negCount_of_map hγ hW hk
    ((M₁ + M₂.comp (B.comp M₁) : L2 →L[ℝ] L2) : L2 →ₗ[ℝ] L2) F fun f hf hf0 => ?_
  have hFf := hF f hf hf0
  set ψ := srcPot k (fun y => √(Y y) * f y) with hψ
  set a := M₁ f with ha
  set b := M₂ (B a) with hb
  have hg : ((M₁ + M₂.comp (B.comp M₁) : L2 →L[ℝ] L2) : L2 →ₗ[ℝ] L2) f = a + b := rfl
  rw [hg]
  -- the fields of the inputs
  have hBa : (B a : Plane → ℝ) =ᵐ[volume] fun x => √(rulePot Y U θ x) * ψ x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hW.memLp hW.measurable hW.nonneg hk a]
      with x hx
    rw [hx]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [LTFixedRank.coeFn_mulL2 hm₁m hm₁b f] with y hy
    rw [hy, ← mul_assoc (√(rulePot Y U θ y)),
      sqrt_rulePot_mul_ruleMul₁ hY.nonneg hU.nonneg hθ0 hθlt]
  have hBY : (bsMul Y k f : Plane → ℝ) =ᵐ[volume] fun x => √(Y x) * ψ x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hY.memLp hY.measurable hY.nonneg hk f]
      with x hx
    rw [hx]
    rfl
  have hbae : (b : Plane → ℝ) =ᵐ[volume]
      fun x => ruleMul₂ Y U θ x * (√(rulePot Y U θ x) * ψ x) := by
    filter_upwards [LTFixedRank.coeFn_mulL2 hm₂m hm₂b (B a), hBa] with x hx hx'
    rw [hx, hx']
  -- integrability
  have hWψ : Integrable fun x => rulePot Y U θ x * ψ x ^ 2 := by
    refine (Lp.memLp (B a)).integrable_sq.congr ?_
    filter_upwards [hBa] with x hx
    rw [hx, mul_pow, Real.sq_sqrt (hW.nonneg x)]
  have hUψ : Integrable fun x => U x * ψ x ^ 2 := by
    refine (hWψ.bdd_mul (c := 1) hm₂m.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hm₂b x)).congr
      (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_assoc, ruleMul₂_mul_rulePot hY.nonneg hU.nonneg hθlt]
  have hf2 : Integrable fun x : Plane => f x ^ 2 := (Lp.memLp f).integrable_sq
  have hθf : Integrable fun x => θ x * f x ^ 2 :=
    hf2.bdd_mul (c := 1) hθm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ0 x)]; exact (hθlt x).le)
  -- the pairings
  have hE1 : ⟪B a, a⟫_ℝ = ⟪bsMul Y k f, f⟫_ℝ := by
    rw [Sources.inner_eq_integral_mul, Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBa, hBY, LTFixedRank.coeFn_mulL2 hm₁m hm₁b f] with x h1 h2 h3
    rw [h1, h2, h3, ← sqrt_rulePot_mul_ruleMul₁ hY.nonneg hU.nonneg hθ0 hθlt x]
    ring
  have hE2 : ⟪B a, b⟫_ℝ = ∫ x, U x * ψ x ^ 2 := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hBa, hbae] with x h1 h2
    rw [h1, h2]
    have hw : √(rulePot Y U θ x) ^ 2 = rulePot Y U θ x := Real.sq_sqrt (hW.nonneg x)
    have hu := ruleMul₂_mul_rulePot hY.nonneg hU.nonneg hθlt x
    linear_combination (ruleMul₂ Y U θ x * ψ x ^ 2) * hw + ψ x ^ 2 * hu
  have hE3 : ‖a + b‖ ^ 2 ≤ ‖f‖ ^ 2 - (∫ x, θ x * f x ^ 2) + ∫ x, U x * ψ x ^ 2 := by
    rw [Sources.norm_sq_eq_integral, Sources.norm_sq_eq_integral]
    refine (integral_mono_ae (Lp.memLp (a + b)).integrable_sq ((hf2.sub hθf).add hUψ)
      ?_).trans_eq ?_
    · filter_upwards [Lp.coeFn_add a b, LTFixedRank.coeFn_mulL2 hm₁m hm₁b f, hbae]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
      have := sq_ruleMul_le hY.nonneg hU.nonneg hθlt x (f x) (ψ x)
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
    · exact (integral_add (hf2.sub hθf) hUψ).trans (by rw [integral_sub' hf2 hθf])
  have hsym : ⟪B b, a⟫_ℝ = ⟪B a, b⟫_ℝ := by
    rw [hBpos.inner_left_eq_inner_right, real_inner_comm]
  have hbb : 0 ≤ ⟪B b, b⟫_ℝ := hBpos.inner_nonneg_left b
  have hexp : ⟪B (a + b), a + b⟫_ℝ = ⟪B a, a⟫_ℝ + ⟪B a, b⟫_ℝ + ⟪B b, a⟫_ℝ + ⟪B b, b⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  rw [hexp]
  linarith

end LTSmallExp
