import LTSmallExp.Local.Matrix.Point
import LTSmallExp.Variation.LocalProblem
import LTSmallExp.Variation.TotalMoment
import LTSmallExp.Disks.Average
import LTSmallExp.Selection.Asymp
import LTSmallExp.Foundations.Maximal
import LTFixedRank.Screen.Component.CapEnergyH1

/-!
# (drop) (paper, lines 582–600)

For a local problem `Z` with cores `C_i` (`Disks.LocalCores`) and a set `J` of at most `e^{5T}`
cores, `𝒞(Z) - 𝒞(Z - Σ_J C_i) ≤ ∫_0^1 ξ_J d(k^r) + e^{-c/g}`, where `ξ_J(k) = N_Z(k) - N_Z^J(k)`
and `N_Z^J(k)` is the largest dimension of a positive space of `B_Z(k)` inside the inputs neutral
on the cores of `J`. Plan: `docs/blueprint/local-matrix.md` §5.

* Positive dimensions: `posDim (B_Z(k)) ⊤ = N_Z(k)` is finite, both counts decrease in `k`, and
  `0 ≤ ξ_J ≤ |J|` (codimension `|J|`); so `ξ_J` is measurable and bounded.
* Geometry: `Y = Z - Σ_J C_i = Z 1_{Aᶜ}` (`A` the union of the core disks of `J`), and
  `Y ≤ e^{-2/g}` a.e. on the disks `B_i = B(x_i, ρ₀)`, `ρ₀ = csep/4`.
* Neutral count: for `f` neutral on `J`, `v = f 1_A`, `w = f 1_{Aᶜ}`, `ψ = G_k(√Y w)`:
  `⟪B_Z f, f⟫ = ⟪B_Z v, v⟫ + 2⟪B_Z w, v⟫ + ⟪B_Y w, w⟫`; the neutral block is `≤ ‖v‖²/2`
  (`Point.inner_bsMul_neutral_le`), and by neutrality the cross term only sees the oscillation of
  `ψ` on the core disks, which is bounded by the near field (log kernel, `Y` small on `B_i`) and
  the far field (`far_lipschitz`). Completing squares gives the hypothesis of the source rule
  `rule` (`Variation/Sources.lean`) with `θ = θ₀ 1_{∪B_i}`, `U = u₀ 1_{∪B_i}`, both exponentially
  small, so `N_Z^J(k) ≤ N_{Y'}(k)` with `Y' = rulePot Y U θ` (`posDim_neutralOn_le`).
* Price: `𝒟(Y', Y) ≤ L₁ e₁ |J| ρ₀² |B_1|` with `e₁ = 2e^{-2/g} + u₀`; capping and the layer cake
  formula give `M_n(Z) - M_n(Y') ≤ ∫_0^1 ξ_J d(k^r)`; then (vp) at `Y'` and the Lipschitz
  property between `Y'` and `Y` (`drop_fixed`). With `λ + ε ≤ 1 + C` (`Disks.lam_add_eps_le`)
  and `L₁ ≤ C/g`, the price term is `≤ e^{-c/g}` for `c = min(1, b)`, `ν₀ = 1/4` (`drop_main`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul freeKernel besselK0 negCount)
open LTFixedRank.Exps (r)

namespace Drop

open Point

/-! ### Positive dimensions -/

section PosDim

variable {T : L2 →L[ℝ] L2} {W W' E : Submodule ℝ L2}

theorem le_posDim (hEW : E ≤ W) (hE : IsPosSpace T E) :
    (Module.finrank ℝ E : ℕ∞) ≤ posDim T W :=
  le_iSup_of_le E (le_iSup_of_le hEW (le_iSup_of_le hE le_rfl))

theorem posDim_mono (h : W ≤ W') : posDim T W ≤ posDim T W' :=
  iSup_le fun _ => iSup_le fun hEW => iSup_le fun hE => le_posDim (hEW.trans h) hE

theorem penalty_zero {ι : Type*} [Fintype ι] (g : ℝ) (w : ι → L2) :
    penalty g (0 : Matrix ι ι ℝ) w = 0 := by
  simp [penalty]

variable {γ k : ℝ} {X : Plane → ℝ}

/-- `posDim (B_X(k)) ⊤ = N_X(k)`. -/
theorem posDim_top_eq (hγ : 0 < γ) (hX : Admissible γ X) (hk : 0 < k) :
    posDim (bsMul X k) ⊤ = negCount X k := by
  refine le_antisymm (iSup_le fun E => iSup_le fun _ => iSup_le fun hE =>
    finrank_le_negCount hγ hX hk hE) ?_
  refine ENat.forall_natCast_le_iff_le.1 fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · obtain ⟨E, hE, hpos⟩ := (le_negCount_iff_posSpace hγ hX hk hj1).1 hj
    exact hE ▸ le_posDim le_top hpos

/-- Positive spaces of `B_X(k')` are positive spaces of `B_X(k)` for `k ≤ k'`. -/
theorem posDim_bsMul_anti (hγ : 0 < γ) (hX : Admissible γ X) {k' : ℝ} (hk : 0 < k)
    (hkk : k ≤ k') (W : Submodule ℝ L2) : posDim (bsMul X k') W ≤ posDim (bsMul X k) W :=
  iSup_le fun _ => iSup_le fun hEW => iSup_le fun hE => le_posDim hEW fun u hu hu0 =>
    (hE u hu hu0).trans_le (LTFixedRank.inner_bsMul_anti hγ
      (⟨hX.1, hX.2.1, hX.2.2.1⟩ : LTFixedRank.BSData γ X) hk hkk u)

/-- `N_X(k) < ∞` for `k > 0`: otherwise `N_X = ∞` on `(0, k]` and `M_∞(X) = ∞`. -/
theorem negCount_ne_top (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hX : Admissible γ X) (hk : 0 < k) :
    negCount X k ≠ ⊤ := by
  intro htop
  have hlc := momentSum_eq_lintegral_capCount' hγ hX.isPot ⊤
  have hle := momentSum_top_le hγ hγ1 hX
  have hr := LTFixedRank.Exps.r_pos hγ
  have hinf : ∫⁻ k' in Ioi (0 : ℝ), (capCount ⊤ X k' : ℝ≥0∞) *
      ENNReal.ofReal (r γ * k' ^ (r γ - 1)) = ⊤ := by
    refine eq_top_iff.2 ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ioc (0 : ℝ) k, (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ENNReal.top_mul (ENNReal.ofReal_pos.2 hk).ne']
      _ ≤ ∫⁻ k' in Ioc (0 : ℝ) k, (capCount ⊤ X k' : ℝ≥0∞) *
            ENNReal.ofReal (r γ * k' ^ (r γ - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun k' hk' => ?_
          have h1 : negCount X k' = ⊤ :=
            top_le_iff.1 (htop ▸ negCount_anti X hk'.1.le hk'.2)
          have h2 : 0 < ENNReal.ofReal (r γ * k' ^ (r γ - 1)) :=
            ENNReal.ofReal_pos.2 (mul_pos hr (Real.rpow_pos_of_pos hk'.1 _))
          rw [capCount, h1, min_self, ENat.toENNReal_top, ENNReal.top_mul h2.ne']
      _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self
  rw [hlc, hinf, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- **Codimension `|J|`**: `posDim T ⊤ ≤ posDim T (neutralOn J) + |J|`. -/
theorem posDim_top_le_add {m : ℕ} (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (J : Finset (Fin m)) (T : L2 →L[ℝ] L2) :
    posDim T ⊤ ≤ posDim T (neutralOn g b Z x J) + J.card := by
  refine iSup_le fun E => iSup_le fun _ => iSup_le fun hE => ?_
  by_cases hfin : FiniteDimensional ℝ E
  · let L : E →ₗ[ℝ] (J → ℝ) :=
      LinearMap.pi fun j : J => (innerₛₗ ℝ (sqrtL2 (coreAt g b Z x j))).comp E.subtype
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ J.card := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h3 : (Module.finrank ℝ (LinearMap.ker L) : ℕ∞) ≤ posDim T (neutralOn g b Z x J) := by
      set K' := (LinearMap.ker L).map E.subtype
      have hK'E : K' ≤ E := Submodule.map_subtype_le E _
      have hK'N : K' ≤ neutralOn g b Z x J := by
        rintro u ⟨e, he, rfl⟩
        refine Submodule.mem_iInf _ |>.2 fun i => Submodule.mem_iInf _ |>.2 fun hi => ?_
        rw [mem_neutral_iff]
        have := congrFun (LinearMap.mem_ker.1 he) ⟨i, hi⟩
        simpa [L] using this
      have hrank : Module.finrank ℝ K' = Module.finrank ℝ (LinearMap.ker L) :=
        (Submodule.equivMapOfInjective E.subtype E.injective_subtype _).finrank_eq.symm
      rw [← hrank]
      exact le_posDim hK'N (hE.mono hK'E)
    calc (Module.finrank ℝ E : ℕ∞)
        = (Module.finrank ℝ (LinearMap.ker L) : ℕ∞) + Module.finrank ℝ (LinearMap.range L) := by
          rw [← h1]; push_cast; ring
      _ ≤ posDim T (neutralOn g b Z x J) + J.card := add_le_add h3 (by exact_mod_cast h2)
  · rw [Module.finrank_of_not_finite hfin]
    simp

end PosDim

/-! ### Analytic lemmas -/

section Analytic

/-- Hölder: `√Y w ∈ L^r` with `r = 2(1+γ)/(2+γ) > 1` for a potential `Y` and `w ∈ L²`. -/
theorem memLp_sqrt_mul {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) (w : L2) :
    MemLp (fun y => √(Y y) * w y) (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) := by
  have h1 : MemLp (fun y => √(Y y)) (ENNReal.ofReal (2 * (1 + γ))) := by
    have h := hY.memLp.norm_rpow_div (ENNReal.ofReal (1 / 2))
    have e1 : (fun y => ‖Y y‖ ^ (ENNReal.ofReal (1 / 2)).toReal) = fun y => √(Y y) := by
      funext y
      rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_eq_abs, abs_of_nonneg (hY.nonneg y),
        Real.sqrt_eq_rpow]
    have e2 : ENNReal.ofReal (1 + γ) / ENNReal.ofReal (1 / 2) =
        ENNReal.ofReal (2 * (1 + γ)) := by
      rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
      congr 1
      ring
    rwa [e1, e2] at h
  have hT : Real.HolderTriple (2 * (1 + γ)) 2 (2 * (1 + γ) / (2 + γ)) := by
    refine ⟨?_, by positivity, by norm_num⟩
    field_simp
    ring
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * (1 + γ))) 2
      (ENNReal.ofReal (2 * (1 + γ) / (2 + γ))) := by
    simpa using hT.ennrealOfReal
  exact h1.mul (Lp.memLp w)

theorem one_lt_exponent {γ : ℝ} (hγ : 0 < γ) : 1 < 2 * (1 + γ) / (2 + γ) := by
  rw [one_lt_div (by linarith)]
  linarith

/-- Cauchy–Schwarz on a set. -/
theorem abs_setIntegral_mul_le {A : Set Plane} {a s : Plane → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict A))
    (hs : AEStronglyMeasurable s (volume.restrict A))
    (ha2 : IntegrableOn (fun z => a z ^ 2) A) (hs2 : IntegrableOn (fun z => s z ^ 2) A) :
    |∫ z in A, a z * s z| ≤ √(∫ z in A, a z ^ 2) * √(∫ z in A, s z ^ 2) := by
  have hma : MemLp a 2 (volume.restrict A) := (memLp_two_iff_integrable_sq ha).2 ha2
  have hms : MemLp s 2 (volume.restrict A) := (memLp_two_iff_integrable_sq hs).2 hs2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict A)
    Real.HolderConjugate.two_two (f := fun z => |a z|) (g := fun z => |s z|)
    (Eventually.of_forall fun z => abs_nonneg _) (Eventually.of_forall fun z => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hma.abs) (by rw [ENNReal.ofReal_ofNat]; exact hms.abs)
  have e : ∀ u : Plane → ℝ, ∫ z in A, |u z| ^ (2 : ℝ) = ∫ z in A, u z ^ 2 := fun u => by
    congr 1
    funext z
    rw [Real.rpow_two, sq_abs]
  rw [e, e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  refine abs_integral_le_integral_abs.trans (le_of_eq_of_le ?_ h)
  congr 1
  funext z
  rw [abs_mul]

/-- **Near field, pointwise**: for `y ∈ B = B(c, ρ)` and `g₀ = (2π)⁻¹ K₀(kρ)`,
`|G_k * (s 1_B)(y) - g₀ ∫_B s| ≤ √K ρ ‖s‖_{L²(B)}`. -/
theorem abs_near_le {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    {k ρ r : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) {c : Plane}
    (hs2 : IntegrableOn (fun z => s z ^ 2) (ball c ρ)) {y : Plane} (hy : y ∈ ball c ρ) :
    |srcPot k ((ball c ρ).indicator s) y - (2 * π)⁻¹ * besselK0 (k * ρ) * ∫ z in ball c ρ, s z| ≤
      √K * ρ * √(∫ z in ball c ρ, s z ^ 2) := by
  set g₀ := (2 * π)⁻¹ * besselK0 (k * ρ)
  rw [srcPot_indicator_sub hk hr hs measurableSet_ball (integrableOn_ball_of_memLp hr.le hs c ρ)
    g₀ y]
  set a : Plane → ℝ := fun z => freeKernel k (y - z) - g₀
  have ham : Measurable a :=
    ((measurable_freeKernel k).comp (measurable_const.sub measurable_id)).sub_const _
  have heq : (fun z => ENNReal.ofReal ((freeKernel k (z - y) - g₀) ^ 2)) =
      fun z => ENNReal.ofReal (a z ^ 2) := by
    funext z
    simp only [a]
    rw [← LTFixedRank.freeKernel_neg k (z - y), neg_sub]
  have hlint : ∫⁻ z in ball c ρ, ENNReal.ofReal (a z ^ 2) ≤ ENNReal.ofReal (K * ρ ^ 2) := by
    have h := hK hk hρ hy
    rwa [heq] at h
  have ha2 : IntegrableOn (fun z => a z ^ 2) (ball c ρ) := by
    refine ⟨(ham.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hint : ∫ z in ball c ρ, a z ^ 2 ≤ K * ρ ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      ha2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
  refine (abs_setIntegral_mul_le ham.aestronglyMeasurable hs.aestronglyMeasurable.restrict ha2
    hs2).trans ?_
  have : √(∫ z in ball c ρ, a z ^ 2) ≤ √K * ρ := by
    have h := Real.sqrt_le_sqrt hint
    rwa [Real.sqrt_mul hK0.le, Real.sqrt_sq hρ.le] at h
  exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)

/-- **Oscillation of a potential on a small disk**: near field plus (far). For `y ∈ B(c, ρ/4)`,
`|ψ(y) - c₀| ≤ √K ρ ‖s‖_{L²(B)} + (C ρ⁻² ‖ψ‖_{L²(B)} + C ρ⁻¹ ∫_B |s|) |y - c|` with
`c₀ = g₀ ∫_B s + ψ_far(c)`. -/
theorem abs_srcPot_sub_le {K Cf : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    (hCf : ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
      0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
      ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
        |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
          (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
            Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y)
    {k ρ r : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) {c : Plane}
    (hs2 : IntegrableOn (fun z => s z ^ 2) (ball c ρ)) {y : Plane} (hy : y ∈ ball c (ρ / 4)) :
    |srcPot k s y - ((2 * π)⁻¹ * besselK0 (k * ρ) * (∫ z in ball c ρ, s z) +
        srcPot k ((ball c ρ)ᶜ.indicator s) c)| ≤
      √K * ρ * √(∫ z in ball c ρ, s z ^ 2) +
        (Cf / ρ ^ 2 * √(∫ z in ball c ρ, srcPot k s z ^ 2) +
          Cf / ρ * ∫ z in ball c ρ, |s z|) * dist y c := by
  have hyB : y ∈ ball c ρ := ball_subset_ball (by linarith) hy
  have hc : c ∈ ball c (ρ / 4) := mem_ball_self (by linarith)
  have hnear := abs_near_le hK0 hK hk hρ hr hs hs2 hyB
  have hfar := hCf k ρ r s c hk hρ hr hs y hy c hc
  rw [srcPot_eq_add hk hr hs measurableSet_ball y]
  set N := srcPot k ((ball c ρ).indicator s) y
  set F₁ := srcPot k ((ball c ρ)ᶜ.indicator s) y
  set F₂ := srcPot k ((ball c ρ)ᶜ.indicator s) c
  set I := ∫ z in ball c ρ, s z
  set g₀ := (2 * π)⁻¹ * besselK0 (k * ρ)
  have e : F₁ + N - (g₀ * I + F₂) = (N - g₀ * I) + (F₁ - F₂) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hnear hfar)

/-- The form `⟪B_X(k) u, u'⟫` is the integral of an integrable function. -/
theorem integrable_sqrt_mul_srcPot {γ k : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X)
    (hk : 0 < k) (u u' : L2) :
    Integrable fun y => √(X y) * u' y * srcPot k (fun z => √(X z) * u z) y := by
  have h : Integrable ((bsMul X k u : Plane → ℝ) * (u' : Plane → ℝ)) :=
    (Lp.memLp (bsMul X k u)).integrable_mul (Lp.memLp u')
  refine h.congr ?_
  filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hX.memLp hX.measurable hX.nonneg hk u]
    with y hy
  rw [Pi.mul_apply, hy, srcPot]
  ring

/-- **Neutral sources only see the oscillation**: if `∫ √C f = 0`, `C = 0` off `D` and
`|ψ - c| ≤ η` on `D`, then `|∫ √C f ψ| ≤ η ∫ √C |f|`. -/
theorem abs_integral_sqrt_mul_le {C f ψ : Plane → ℝ} {D : Set Plane}
    (hCD : ∀ y, y ∉ D → C y = 0) (hneu : ∫ y, √(C y) * f y = 0)
    (hint : Integrable fun y => √(C y) * f y * ψ y) (hint' : Integrable fun y => √(C y) * f y)
    (hint'' : Integrable fun y => √(C y) * |f y|) {c η : ℝ}
    (hosc : ∀ y ∈ D, |ψ y - c| ≤ η) :
    |∫ y, √(C y) * f y * ψ y| ≤ η * ∫ y, √(C y) * |f y| := by
  have e : ∫ y, √(C y) * f y * ψ y = ∫ y, √(C y) * f y * (ψ y - c) := by
    have h1 : ∫ y, √(C y) * f y * c = 0 := by rw [integral_mul_const, hneu, zero_mul]
    rw [← sub_zero (∫ y, √(C y) * f y * ψ y), ← h1, ← integral_sub hint (hint'.mul_const c)]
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

end Analytic

/-! ### The deleted potential -/

section Geometry

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem sum_indicator_eq {ι : Type*} (s : Finset ι) {D : ι → Set Plane}
    (hdisj : (s : Set ι).PairwiseDisjoint D) (F : Plane → ℝ) (y : Plane) :
    ∑ i ∈ s, (D i).indicator F y = (⋃ i ∈ s, D i).indicator F y := by
  by_cases hy : y ∈ ⋃ i ∈ s, D i
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    rw [indicator_of_mem hy, Finset.sum_eq_single i (fun j hj hji => indicator_of_notMem
      (fun hyj => Disjoint.ne_of_mem (hdisj hj hi hji) hyj hyi rfl) F) (fun h => absurd hi h),
      indicator_of_mem hyi]
  · rw [indicator_of_notMem hy]
    exact Finset.sum_eq_zero fun i hi =>
      indicator_of_notMem (fun hyi => hy (mem_iUnion₂.2 ⟨i, hi, hyi⟩)) F

/-- `Z - Σ_J C_i = Z 1_{Aᶜ}`, `A` the union of the core disks of `J`. -/
theorem sub_sum_coreAt (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (J : Finset (Fin m)) :
    Z - ∑ i ∈ J, coreAt g b Z x i = (coreSet g b x J)ᶜ.indicator Z := by
  funext y
  rw [Pi.sub_apply, Finset.sum_apply, indicator_compl, Pi.sub_apply]
  congr 1
  exact sum_indicator_eq J (fun i _ j _ hij => disjoint_ball_core H hd hij) Z y

/-- `Z 1_{Aᶜ} ≤ e^{-2/g}` a.e. on `B(x_i, ρ)` for `i ∈ J`, if `d + ρ ≤ csep` and `ρ < e^{100T}`:
there it is the diffuse remainder. -/
theorem indicator_compl_le (H : Disks.LocalCores g ν b csep Z m x) {ρ : ℝ}
    (hdρ : Disks.coreRad b g + ρ ≤ csep) (hρT : ρ < Real.exp (100 * Scales.T g))
    {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J) :
    ∀ᵐ y, y ∈ ball (x i) ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ Real.exp (-2 / g) := by
  filter_upwards [H.diffuse_small i] with y hy hyB
  by_cases hyA : y ∈ coreSet g b x J
  · have hyA' : y ∉ (coreSet g b x J)ᶜ := fun h => h hyA
    rw [indicator_of_notMem hyA']
    exact (Real.exp_pos _).le
  · rw [indicator_of_mem hyA]
    have hdist : dist y (x i) < Real.exp (100 * Scales.T g) := (mem_ball.1 hyB).trans hρT
    have hdiff : Disks.diffuse Z x (Disks.coreRad b g) y = Z y := by
      simp only [Disks.diffuse, Pi.sub_apply, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun j _ => ?_, sub_zero]
      show (ball (x j) (Disks.coreRad b g)).indicator Z y = 0
      refine indicator_of_notMem (fun hyj => ?_) Z
      by_cases hij : j = i
      · subst hij
        exact hyA (mem_iUnion₂.2 ⟨j, hi, hyj⟩)
      · have h1 := H.sep i j (Ne.symm hij)
        have h2 := mem_ball.1 hyB
        have h3 := mem_ball.1 hyj
        have h4 := dist_triangle_left (x i) (x j) y
        linarith
    rw [← hdiff]
    exact hy hdist

theorem norm_sq_restr_coreSet (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (I : Finset (Fin m)) (f : L2) :
    ‖restr (coreSet g b x I) (measurableSet_coreSet g b x I) f‖ ^ 2 =
      ∑ i ∈ I, ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f‖ ^ 2 := by
  have hdisj : (I : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) (Disks.coreRad b g) :=
    fun i _ j _ hij => disjoint_ball_core H hd hij
  have hsum : restr (coreSet g b x I) (measurableSet_coreSet g b x I) f =
      ∑ i ∈ I, restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f :=
    restr_biUnion I (fun i => measurableSet_ball) hdisj f
  rw [hsum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => inner_restr_restr_of_disjoint _ _
    (disjoint_ball_core H hd (Ne.symm hji)) f f) (fun h => absurd hi h),
    real_inner_self_eq_norm_sq]

/-- `|B(0, 1)|`. -/
def unitArea : ℝ := (volume (ball (0 : Plane) 1)).toReal

theorem unitArea_nonneg : 0 ≤ unitArea := ENNReal.toReal_nonneg

theorem volume_real_ball (c : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball c ρ) = ρ ^ 2 * unitArea := by
  rw [measureReal_def, volume_ball_plane c hρ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- The union of the disks `B(x_i, ρ)`, `i ∈ J`. -/
def bigSet (x : Fin m → Plane) (J : Finset (Fin m)) (ρ : ℝ) : Set Plane := ⋃ i ∈ J, ball (x i) ρ

theorem measurableSet_bigSet (x : Fin m → Plane) (J : Finset (Fin m)) (ρ : ℝ) :
    MeasurableSet (bigSet x J ρ) :=
  Finset.measurableSet_biUnion J fun _ _ => measurableSet_ball

theorem volume_bigSet_ne_top (x : Fin m → Plane) (J : Finset (Fin m)) (ρ : ℝ) :
    volume (bigSet x J ρ) ≠ ⊤ :=
  (measure_biUnion_lt_top J.finite_toSet fun _ _ => measure_ball_lt_top).ne

theorem pairwise_disjoint_ball (H : Disks.LocalCores g ν b csep Z m x) {ρ : ℝ}
    (hρ : 2 * ρ ≤ csep) (J : Finset (Fin m)) :
    (J : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) ρ :=
  fun i _ j _ hij => ball_disjoint_ball (by linarith [H.sep i j hij])

/-- `∫ (c 1_{∪B_i}) F = Σ_i c ∫_{B_i} F` for disjoint disks. -/
theorem integral_indicator_mul (H : Disks.LocalCores g ν b csep Z m x) {ρ : ℝ}
    (hρ : 2 * ρ ≤ csep) (J : Finset (Fin m)) (c : ℝ) {F : Plane → ℝ}
    (hF : ∀ i ∈ J, IntegrableOn F (ball (x i) ρ)) :
    ∫ y, (bigSet x J ρ).indicator (fun _ => c) y * F y =
      ∑ i ∈ J, c * ∫ y in ball (x i) ρ, F y := by
  have e : (fun y => (bigSet x J ρ).indicator (fun _ => c) y * F y) =
      (bigSet x J ρ).indicator (fun y => c * F y) := by
    funext y
    by_cases hy : y ∈ bigSet x J ρ <;> simp [hy]
  rw [e, integral_indicator (measurableSet_bigSet x J ρ), bigSet,
    integral_biUnion_finset J (fun _ _ => measurableSet_ball) (pairwise_disjoint_ball H hρ J)
      (fun i hi => (hF i hi).const_mul c)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

end Geometry

/-! ### The neutral count -/

section Coupling

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- The constant `α` of the oscillation bound on a core disk (near field and `∫_B |s|`). -/
def alphaC (K Cf g b csep : ℝ) : ℝ :=
  Real.exp (-1 / g) * (√K * (csep / 4) + Cf * √unitArea * Disks.coreRad b g)

/-- The constant `β` of the oscillation bound on a core disk (far field). -/
def betaC (Cf g b csep : ℝ) : ℝ := Cf * Disks.coreRad b g / (csep / 4) ^ 2

/-- The multiplier `θ₀ = 64πg α²` of the rule. -/
def thetaC (K Cf g b csep : ℝ) : ℝ := 64 * π * g * alphaC K Cf g b csep ^ 2

/-- The added potential `u₀ = 64πg β²` of the rule. -/
def uC (Cf g b csep : ℝ) : ℝ := 64 * π * g * betaC Cf g b csep ^ 2

theorem alphaC_nonneg {K Cf g b csep : ℝ} (hCf : 0 ≤ Cf) (hcsep : 0 ≤ csep) :
    0 ≤ alphaC K Cf g b csep :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (mul_nonneg (mul_nonneg hCf (Real.sqrt_nonneg _)) (Disks.coreRad_pos b g).le))

theorem betaC_nonneg {Cf g b csep : ℝ} (hCf : 0 ≤ Cf) : 0 ≤ betaC Cf g b csep :=
  div_nonneg (mul_nonneg hCf (Disks.coreRad_pos b g).le) (sq_nonneg _)

/-- **The cross term on one core**: for `f` neutral on `J`, `w = f 1_{Aᶜ}`, `ψ = G_k(√Y w)` and
`i ∈ J`: `|⟪B_Z(k) w, f 1_{D_i}⟫| ≤ (α ‖w‖_{L²(B_i)} + β ‖ψ‖_{L²(B_i)}) √(8πg) ‖f 1_{D_i}‖`. -/
theorem abs_inner_bsMul_compl_le {K Cf : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    (hCf0 : 0 < Cf)
    (hCf : ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
      0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
      ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
        |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
          (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
            Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y)
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1)
    (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J)
    {k : ℝ} (hk : 0 < k) {f : L2} (hf : f ∈ neutralOn g b Z x J) :
    |⟪bsMul Z k (restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f),
        restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f⟫| ≤
      (alphaC K Cf g b csep *
          √(∫ y in ball (x i) (csep / 4),
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
        betaC Cf g b csep *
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
  have hr : 1 < r := one_lt_exponent hg
  have hs : MemLp s (ENNReal.ofReal r) := memLp_sqrt_mul hg hY w
  -- the sources of `w` for `Z` and for `Y` agree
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
    (integrable_sqrt_mul_srcPot hg hZ hk w vi).congr hae
  have hCsq : MemLp (fun y => √(C y)) 2 volume :=
    memLp_sqrt_of_integrable hC.measurable.aestronglyMeasurable hC.nonneg
      (integrable_coreAt hg hZ i)
  have hint' : Integrable fun y => √(C y) * f y := hCsq.integrable_mul (Lp.memLp f)
  have hint'' : Integrable fun y => √(C y) * |f y| := hCsq.integrable_mul (Lp.memLp f).abs
  have hneu : ∫ y, √(C y) * f y = 0 := by
    rw [← mem_neutral_of_mem_neutralOn hf hi, Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg
      (integrable_coreAt hg hZ i)] with y hy
    rw [hy]
  -- the source is small near the core
  set η := Real.exp (-1 / g)
  have hη0 : 0 < η := Real.exp_pos _
  have hYle : ∀ᵐ y, y ∈ ball (x i) ρ → Y y ≤ η ^ 2 := by
    filter_upwards [indicator_compl_le H hdρ' hρT hi] with y hy hyB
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
  have habs : ∫ y in ball (x i) ρ, |s y| ≤ ρ * √unitArea * (η * a) := by
    have h1int : IntegrableOn (fun _ : Plane => (1 : ℝ)) (ball (x i) ρ) :=
      integrableOn_const measure_ball_lt_top.ne
    have h1 := abs_setIntegral_mul_le (A := ball (x i) ρ) (a := fun _ => (1 : ℝ))
      (s := fun y => |s y|) aestronglyMeasurable_const
      (continuous_abs.comp_aestronglyMeasurable hs.aestronglyMeasurable).restrict
      (by simpa using h1int) (by simpa only [sq_abs] using hs2)
    simp only [one_mul, one_pow, sq_abs, setIntegral_const, smul_eq_mul, mul_one] at h1
    rw [volume_real_ball (x i) hρ0.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le] at h1
    calc ∫ y in ball (x i) ρ, |s y| ≤ |(∫ y in ball (x i) ρ, |s y|)| := le_abs_self _
      _ ≤ ρ * √unitArea * √(∫ y in ball (x i) ρ, s y ^ 2) := h1
      _ ≤ ρ * √unitArea * (η * a) :=
          mul_le_mul_of_nonneg_left hsqs (mul_nonneg hρ0.le (Real.sqrt_nonneg _))
  have hbb0 : 0 ≤ bb := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hα0 := alphaC_nonneg (K := K) (g := g) (b := b) hCf0.le hcsep.le
  have hβ0 := betaC_nonneg (g := g) (b := b) (csep := csep) hCf0.le
  have hosc : ∀ y ∈ ball (x i) d, |Ψ y - ((2 * π)⁻¹ * besselK0 (k * ρ) *
      (∫ z in ball (x i) ρ, s z) + srcPot k ((ball (x i) ρ)ᶜ.indicator s) (x i))| ≤
      alphaC K Cf g b csep * a + betaC Cf g b csep * bb := by
    intro y hy
    have hy4 : y ∈ ball (x i) (ρ / 4) := ball_subset_ball hdρ hy
    have h := abs_srcPot_sub_le hK0 hK hCf hk hρ0 hr hs hs2 hy4
    have hdist : dist y (x i) ≤ d := (mem_ball.1 hy).le
    refine h.trans ?_
    have hint_abs0 : 0 ≤ ∫ z in ball (x i) ρ, |s z| := integral_nonneg fun _ => abs_nonneg _
    have hCρ : 0 ≤ Cf / ρ := div_nonneg hCf0.le hρ0.le
    have hCρ2 : 0 ≤ Cf / ρ ^ 2 := div_nonneg hCf0.le (sq_nonneg _)
    calc √K * ρ * √(∫ z in ball (x i) ρ, s z ^ 2) +
          (Cf / ρ ^ 2 * bb + Cf / ρ * ∫ z in ball (x i) ρ, |s z|) * dist y (x i)
        ≤ √K * ρ * (η * a) +
          (Cf / ρ ^ 2 * bb + Cf / ρ * (ρ * √unitArea * (η * a))) * d := by
          gcongr
      _ = alphaC K Cf g b csep * a + betaC Cf g b csep * bb := by
          simp only [alphaC, betaC, η, d, ρ]
          field_simp
          ring
  rw [e1]
  have hP : 0 ≤ alphaC K Cf g b csep * a + betaC Cf g b csep * bb :=
    add_nonneg (mul_nonneg hα0 ha0) (mul_nonneg hβ0 hbb0)
  refine (abs_integral_sqrt_mul_le (D := ball (x i) d) (fun y hy => coreAt_of_notMem hy) hneu hint
    hint' hint'' hosc).trans ?_
  have hm := integral_sqrt_coreAt_mul_abs_le (b := b) (x := x) hg hZ i f
  have hmass : √(mass C) ≤ √(8 * π * g) := Real.sqrt_le_sqrt (mass_coreAt_le H hg hν i)
  calc (alphaC K Cf g b csep * a + betaC Cf g b csep * bb) * ∫ y, √(C y) * |f y|
      ≤ (alphaC K Cf g b csep * a + betaC Cf g b csep * bb) * (√(8 * π * g) * ‖vi‖) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hmass (norm_nonneg _))) hP
    _ = _ := by ring

theorem cross_amgm {c α β a bb q X g : ℝ} (hc : |c| ≤ (α * a + β * bb) * q * X)
    (hq : q ^ 2 = 8 * π * g) (hg : 0 ≤ g) :
    2 * c ≤ 1 / 4 * X ^ 2 + (64 * π * g * α ^ 2 * a ^ 2 + 64 * π * g * β ^ 2 * bb ^ 2) := by
  have hP2 : (α * a + β * bb) ^ 2 ≤ 2 * (α ^ 2 * a ^ 2 + β ^ 2 * bb ^ 2) := by
    nlinarith [sq_nonneg (α * a - β * bb)]
  have hamgm : 2 * ((α * a + β * bb) * q * X) ≤
      1 / 4 * X ^ 2 + 4 * (q ^ 2 * (α * a + β * bb) ^ 2) := by
    nlinarith [sq_nonneg (X / 2 - 2 * ((α * a + β * bb) * q))]
  have h32 := mul_le_mul_of_nonneg_left hP2
    (mul_nonneg (by positivity) hg : (0 : ℝ) ≤ 32 * π * g)
  rw [hq] at hamgm
  nlinarith [le_abs_self c]

/-- The coupling between the cores and the rest (lines 579–585), summed over `J`. -/
theorem two_inner_cross_le {K Cf : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    (hCf0 : 0 < Cf)
    (hCf : ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
      0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
      ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
        |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
          (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
            Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y)
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1)
    (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m)) {k : ℝ} (hk : 0 < k)
    {f : L2} (hfN : f ∈ neutralOn g b Z x J) :
    2 * ⟪bsMul Z k (restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f),
        restr (coreSet g b x J) (measurableSet_coreSet g b x J) f⟫ ≤
      1 / 4 * ‖restr (coreSet g b x J) (measurableSet_coreSet g b x J) f‖ ^ 2 +
        ((∫ y, (bigSet x J (csep / 4)).indicator (fun _ => thetaC K Cf g b csep) y *
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
          ∫ y, (bigSet x J (csep / 4)).indicator (fun _ => uC Cf g b csep) y *
            srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2) := by
  set d := Disks.coreRad b g with hd_def
  set ρ := csep / 4 with hρ_def
  have hd4 : 4 * d ≤ csep := by linarith [Disks.coreRad_pos b g]
  have h2ρ : 2 * ρ ≤ csep := by rw [hρ_def]; linarith
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set θ₀ := thetaC K Cf g b csep
  set u₀ := uC Cf g b csep
  set v := restr A hA f
  set w := restr Aᶜ hA.compl f
  set Ψ := srcPot k fun z => √(Y z) * w z
  set vi : Fin m → L2 := fun i => restr (ball (x i) d) measurableSet_ball f
  set a : Fin m → ℝ := fun i => √(∫ y in ball (x i) ρ, w y ^ 2)
  set bb : Fin m → ℝ := fun i => √(∫ y in ball (x i) ρ, Ψ y ^ 2)
  have hdisjD : (J : Set (Fin m)).PairwiseDisjoint fun i => ball (x i) d :=
    fun i _ j _ hij => disjoint_ball_core H hd4 hij
  have hv : v = ∑ i ∈ J, vi i := restr_biUnion J (fun i => measurableSet_ball) hdisjD f
  have hnormv : ‖v‖ ^ 2 = ∑ i ∈ J, ‖vi i‖ ^ 2 := norm_sq_restr_coreSet H hd4 J f
  have hq : √(8 * π * g) ^ 2 = 8 * π * g := Real.sq_sqrt (mul_nonneg (by positivity) hg.le)
  have hterm : ∀ i ∈ J, 2 * ⟪bsMul Z k w, vi i⟫ ≤
      1 / 4 * ‖vi i‖ ^ 2 + (θ₀ * a i ^ 2 + u₀ * bb i ^ 2) := fun i hi =>
    cross_amgm (abs_inner_bsMul_compl_le hK0 hK hCf0 hCf hg hZ H hν hcsep hd hρT hi hk hfN) hq
      hg.le
  have h6 : 2 * ⟪bsMul Z k w, v⟫ ≤
      1 / 4 * ‖v‖ ^ 2 + ∑ i ∈ J, (θ₀ * a i ^ 2 + u₀ * bb i ^ 2) := by
    rw [hv, inner_sum, Finset.mul_sum, ← hv, hnormv, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hs : MemLp (fun z => √(Y z) * w z) (ENNReal.ofReal (2 * (1 + g) / (2 + g))) :=
    memLp_sqrt_mul hg hY w
  have hθint : ∫ y, (bigSet x J ρ).indicator (fun _ => θ₀) y * w y ^ 2 =
      ∑ i ∈ J, θ₀ * a i ^ 2 := by
    rw [integral_indicator_mul H h2ρ J θ₀ fun i _ => (Lp.memLp w).integrable_sq.integrableOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    show θ₀ * ∫ y in ball (x i) ρ, w y ^ 2 = θ₀ * √(∫ y in ball (x i) ρ, w y ^ 2) ^ 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hUint : ∫ y, (bigSet x J ρ).indicator (fun _ => u₀) y * Ψ y ^ 2 =
      ∑ i ∈ J, u₀ * bb i ^ 2 := by
    rw [integral_indicator_mul H h2ρ J u₀ fun i _ =>
      integrableOn_srcPot_sq hk (one_lt_exponent hg) hs (x i) ρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    show u₀ * ∫ y in ball (x i) ρ, Ψ y ^ 2 = u₀ * √(∫ y in ball (x i) ρ, Ψ y ^ 2) ^ 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [hθint, hUint, ← Finset.sum_add_distrib]
  exact h6

/-- The inequality behind the neutral count: if `f ∈ neutralOn J` lies in a positive space of
`B_Z(k)`, then `w = f 1_{Aᶜ}` satisfies the hypothesis of the source rule. -/
theorem key_ineq {K Cf : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    (hCf0 : 0 < Cf)
    (hCf : ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
      0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
      ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
        |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
          (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
            Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y)
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1 / 4)
    (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m))
    (hJ : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4) {k : ℝ} (hk : 0 < k)
    {f : L2} (hfN : f ∈ neutralOn g b Z x J) (h1 : ‖f‖ ^ 2 < ⟪bsMul Z k f, f⟫) :
    ‖restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f‖ ^ 2 <
      ⟪bsMul ((coreSet g b x J)ᶜ.indicator Z) k
          (restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f),
        restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f⟫ +
        (∫ y, (bigSet x J (csep / 4)).indicator (fun _ => thetaC K Cf g b csep) y *
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
          ∫ y, (bigSet x J (csep / 4)).indicator (fun _ => uC Cf g b csep) y *
            srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2 := by
  have h6 := two_inner_cross_le hK0 hK hCf0 hCf hg hZ H (by linarith) hcsep hd hρT J hk hfN
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith [Disks.coreRad_pos b g]
  have h4 := inner_bsMul_neutral_le hg hZ H (by linarith) hd4 J hk hfN
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set v := restr A hA f
  set w := restr Aᶜ hA.compl f
  have hBpos := LTFixedRank.Cells.bsMul_isPositive' hg hZ.measurable hZ.nonneg hZ.memLp hk
  have h2 : ‖f‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := norm_sq_eq_restr_add hA f
  have h3 : ⟪bsMul Z k f, f⟫ =
      ⟪bsMul Z k v, v⟫ + 2 * ⟪bsMul Z k w, v⟫ + ⟪bsMul Z k w, w⟫ := by
    have hsym : ⟪bsMul Z k v, w⟫ = ⟪bsMul Z k w, v⟫ := by
      rw [hBpos.inner_left_eq_inner_right, real_inner_comm]
    conv_lhs => rw [← restr_add_restr_compl hA f]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    ring
  have hsrc : (fun y => √(Z y) * w y) =ᵐ[volume] fun y => √(Y y) * w y := by
    filter_upwards [coeFn_restr hA.compl f] with z hz
    rw [hz]
    by_cases hzA : z ∈ A
    · have hzA' : z ∉ Aᶜ := fun h => h hzA
      rw [indicator_of_notMem hzA', mul_zero, mul_zero]
    · have hzA' : z ∈ Aᶜ := hzA
      rw [indicator_of_mem hzA']
      show √(Z z) * f z = √(Aᶜ.indicator Z z) * f z
      rw [indicator_of_mem hzA']
  have h5 : ⟪bsMul Z k w, w⟫ = ⟪bsMul Y k w, w⟫ := inner_bsMul_congr hg hZ hY hk hsrc hsrc
  have hc : Disks.coreRad b g * (J.card : ℝ) / csep * (16 * g) ≤ 1 / 4 := by
    calc Disks.coreRad b g * (J.card : ℝ) / csep * (16 * g)
        = 16 * g * Disks.coreRad b g * J.card / csep := by ring
      _ ≤ 1 / 4 := hJ
  have h4' : ⟪bsMul Z k v, v⟫ ≤ 1 / 2 * ‖v‖ ^ 2 := by
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith
  have hvn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  linarith

/-- **The neutral count** (lines 586–592): with `Y = Z 1_{Aᶜ}`, `θ = θ₀ 1_{∪B_i}`,
`U = u₀ 1_{∪B_i}`, `B_i = B(x_i, csep/4)`, `N_Z^J(k) ≤ N_{Y'}(k)` for `Y' = rulePot Y U θ`. -/
theorem posDim_neutralOn_le {K Cf : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    (hCf0 : 0 < Cf)
    (hCf : ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
      0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
      ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
        |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
          (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
            Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y)
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1 / 4)
    (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m))
    (hJ : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4)
    (hθ : thetaC K Cf g b csep ≤ 1 / 2) {k : ℝ} (hk : 0 < k) :
    posDim (bsMul Z k) (neutralOn g b Z x J) ≤
      negCount (rulePot ((coreSet g b x J)ᶜ.indicator Z)
        ((bigSet x J (csep / 4)).indicator fun _ => uC Cf g b csep)
        ((bigSet x J (csep / 4)).indicator fun _ => thetaC K Cf g b csep)) k := by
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
  set S := bigSet x J (csep / 4)
  have hS : MeasurableSet S := measurableSet_bigSet x J (csep / 4)
  set θ₀ := thetaC K Cf g b csep
  set u₀ := uC Cf g b csep
  have hπg : 0 ≤ 64 * π * g := mul_nonneg (by positivity) hg.le
  have hu₀ : 0 ≤ u₀ := mul_nonneg hπg (sq_nonneg _)
  have hθ₀ : 0 ≤ θ₀ := mul_nonneg hπg (sq_nonneg _)
  have hU : IsPot g (S.indicator fun _ => u₀) := ⟨measurable_const.indicator hS,
    fun y => indicator_nonneg (fun _ _ => hu₀) y,
    memLp_indicator_const _ hS.nullMeasurableSet u₀
      (Or.inr (volume_bigSet_ne_top x J (csep / 4)))⟩
  have hθm : Measurable (S.indicator fun _ => θ₀) := measurable_const.indicator hS
  have hθ0 : ∀ y, 0 ≤ S.indicator (fun _ => θ₀) y := fun y => indicator_nonneg (fun _ _ => hθ₀) y
  have hθ1 : ∀ y, S.indicator (fun _ => θ₀) y ≤ 1 / 2 := fun y => by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact hθ
    · rw [indicator_of_notMem hy]; norm_num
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
  have hF : ∀ w ∈ F, w ≠ 0 → ‖w‖ ^ 2 < ⟪bsMul Y k w, w⟫ +
      (∫ y, S.indicator (fun _ => θ₀) y * w y ^ 2) +
      ∫ y, S.indicator (fun _ => u₀) y * srcPot k (fun z => √(Y z) * w z) y ^ 2 := by
    rintro w ⟨⟨f, hf⟩, rfl⟩ hw0
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hw0 (by simp)
    exact key_ineq hK0 hK hCf0 hCf hg hZ H hν hcsep hd hρT J hJ hk (hEN hf) (hE f hf hf0)
  have h := LTSmallExp.rule hg hY hU hθm hθ0 (θ₀ := 1 / 2) (by norm_num) hθ1 hk F hF
  rwa [LinearMap.finrank_range_of_inj hinj] at h

end Coupling

/-! ### The price of the rule -/

section Price

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem volume_real_bigSet_le (x : Fin m → Plane) (J : Finset (Fin m)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (bigSet x J ρ) ≤ J.card * (ρ ^ 2 * unitArea) := by
  have hfin : ∀ i ∈ J, volume (ball (x i) ρ) ≠ ⊤ := fun i _ => measure_ball_lt_top.ne
  have h : volume (bigSet x J ρ) ≤ ∑ i ∈ J, volume (ball (x i) ρ) :=
    measure_biUnion_finset_le J fun i => ball (x i) ρ
  calc volume.real (bigSet x J ρ) ≤ (∑ i ∈ J, volume (ball (x i) ρ)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) h
    _ = ∑ i ∈ J, volume.real (ball (x i) ρ) := ENNReal.toReal_sum hfin
    _ = J.card * (ρ ^ 2 * unitArea) := by simp [volume_real_ball _ hρ]

/-- `𝒟(Y', Y) ≤ L₁ e₁ |S|` if `Y ≤ Y'`, `Y' = Y` off `S` and `Y' ≤ e₁ ≤ 1` a.e. on `S`. -/
theorem priceDist_le_of_eq_off {γ : ℝ} (hγ : 0 < γ) {Y Y' : Plane → ℝ} (hY : IsPot γ Y)
    (hY' : IsPot γ Y') {S : Set Plane} (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤) {e₁ : ℝ}
    (he₁ : e₁ ≤ 1) (hYY' : ∀ y, Y y ≤ Y' y) (hoff : ∀ y, y ∉ S → Y' y = Y y)
    (hon : ∀ᵐ y, y ∈ S → Y' y ≤ e₁) :
    priceDist γ Y' Y ≤ L1 γ * (e₁ * volume.real S) := by
  have hp : 1 ≤ LTFixedRank.Exps.p γ := by simp only [LTFixedRank.Exps.p]; linarith
  have hYi := integrable_rpow_p hγ hY.nonneg hY.memLp
  have hY'i := integrable_rpow_p hγ hY'.nonneg hY'.memLp
  rw [priceDist]
  refine mul_le_mul_of_nonneg_left ?_ (L1_nonneg γ)
  have hpt : ∀ᵐ y, |Y' y ^ LTFixedRank.Exps.p γ - Y y ^ LTFixedRank.Exps.p γ| ≤
      S.indicator (fun _ => e₁) y := by
    filter_upwards [hon] with y hy
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS]
      have h0 := hY.nonneg y
      have h0' := hY'.nonneg y
      have hle := hy hyS
      have he0 : 0 ≤ e₁ := h0'.trans hle
      have h1 : Y y ^ LTFixedRank.Exps.p γ ≤ Y' y ^ LTFixedRank.Exps.p γ :=
        Real.rpow_le_rpow h0 (hYY' y) (by linarith)
      have h2 : Y' y ^ LTFixedRank.Exps.p γ ≤ e₁ ^ LTFixedRank.Exps.p γ :=
        Real.rpow_le_rpow h0' hle (by linarith)
      have h3 : e₁ ^ LTFixedRank.Exps.p γ ≤ e₁ := by
        calc e₁ ^ LTFixedRank.Exps.p γ ≤ e₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' he0 he₁ zero_le_one hp
          _ = e₁ := Real.rpow_one e₁
      have h4 := Real.rpow_nonneg h0 (LTFixedRank.Exps.p γ)
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      linarith
    · rw [indicator_of_notMem hyS, hoff y hyS, sub_self, abs_zero]
  have hint : Integrable (S.indicator fun _ : Plane => e₁) :=
    (integrableOn_const hSfin : IntegrableOn (fun _ : Plane => e₁) S volume).integrable_indicator
      hS
  calc ∫ y, |Y' y ^ LTFixedRank.Exps.p γ - Y y ^ LTFixedRank.Exps.p γ|
      ≤ ∫ y, S.indicator (fun _ => e₁) y := integral_mono_ae (hY'i.sub hYi).abs hint hpt
    _ = e₁ * volume.real S := by rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]

/-- **The price of the rule** (lines 595–597): for `Y = Z 1_{Aᶜ}` and `Y' = rulePot Y U θ`
with `θ = θ₀ 1_S`, `U = u₀ 1_S`, `S = ⋃_J B(x_i, ρ)`, `θ₀ ≤ 1/2` and `e₁ = 2e^{-2/g} + u₀ ≤ 1`:
`𝒟(Y', Y) ≤ L₁ e₁ |J| ρ² |B_1|`. -/
theorem priceDist_rulePot_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdρ : Disks.coreRad b g + ρ ≤ csep) (hρT : ρ < Real.exp (100 * Scales.T g))
    (J : Finset (Fin m)) {θ₀ u₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₀2 : θ₀ ≤ 1 / 2) (hu₀ : 0 ≤ u₀)
    (he₁ : 2 * Real.exp (-2 / g) + u₀ ≤ 1) :
    priceDist g (rulePot ((coreSet g b x J)ᶜ.indicator Z) ((bigSet x J ρ).indicator fun _ => u₀)
        ((bigSet x J ρ).indicator fun _ => θ₀)) ((coreSet g b x J)ᶜ.indicator Z) ≤
      L1 g * ((2 * Real.exp (-2 / g) + u₀) * (J.card * (ρ ^ 2 * unitArea))) := by
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set S := bigSet x J ρ
  have hS : MeasurableSet S := measurableSet_bigSet x J ρ
  have hU : IsPot g (S.indicator fun _ => u₀) := ⟨measurable_const.indicator hS,
    fun y => indicator_nonneg (fun _ _ => hu₀) y,
    memLp_indicator_const _ hS.nullMeasurableSet u₀ (Or.inr (volume_bigSet_ne_top x J ρ))⟩
  have hθm : Measurable (S.indicator fun _ => θ₀) := measurable_const.indicator hS
  have hθ0 : ∀ y, 0 ≤ S.indicator (fun _ => θ₀) y := fun y => indicator_nonneg (fun _ _ => hθ₀) y
  have hθ1 : ∀ y, S.indicator (fun _ => θ₀) y ≤ 1 / 2 := fun y => by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact hθ₀2
    · rw [indicator_of_notMem hy]; norm_num
  have hY' := isPot_rulePot hY hU hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hYY' : ∀ y, Y y ≤ rulePot Y (S.indicator fun _ => u₀) (S.indicator fun _ => θ₀) y :=
    le_rulePot_left hY.nonneg hU.nonneg hθ0 fun y => (hθ1 y).trans_lt (by norm_num)
  have hon : ∀ᵐ y, y ∈ S →
      rulePot Y (S.indicator fun _ => u₀) (S.indicator fun _ => θ₀) y ≤
        2 * Real.exp (-2 / g) + u₀ := by
    have hall : ∀ᵐ y, ∀ i ∈ J, y ∈ ball (x i) ρ → Y y ≤ Real.exp (-2 / g) :=
      (eventually_all_finset J).2 fun i hi => indicator_compl_le H hdρ hρT hi
    filter_upwards [hall] with y hy hyS
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyS
    have hYy := hy i hi hyi
    rw [rulePot, indicator_of_mem hyS, indicator_of_mem hyS]
    have h0 := hY.nonneg y
    have h1 : Y y / (1 - θ₀) ≤ 2 * Y y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hoff : ∀ y, y ∉ S →
      rulePot Y (S.indicator fun _ => u₀) (S.indicator fun _ => θ₀) y = Y y := by
    intro y hy
    rw [rulePot, indicator_of_notMem hy, indicator_of_notMem hy, sub_zero, div_one, add_zero]
  have he0 : 0 ≤ 2 * Real.exp (-2 / g) + u₀ := by positivity
  calc _ ≤ L1 g * ((2 * Real.exp (-2 / g) + u₀) * volume.real S) :=
        priceDist_le_of_eq_off hg hY hY' hS (volume_bigSet_ne_top x J ρ) he₁ hYY' hoff hon
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (volume_real_bigSet_le x J hρ) he0) (L1_nonneg g)

end Price

/-! ### The count -/

section Count

variable {m : ℕ} {γ k : ℝ} {X : Plane → ℝ}

theorem posDim_ne_top (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hX : Admissible γ X) (hk : 0 < k)
    (W : Submodule ℝ L2) : posDim (bsMul X k) W ≠ ⊤ :=
  ne_top_of_le_ne_top (negCount_ne_top hγ hγ1 hX hk)
    ((posDim_mono le_top).trans (posDim_top_eq hγ hX hk).le)

theorem antitoneOn_posDim (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hX : Admissible γ X)
    (W : Submodule ℝ L2) :
    AntitoneOn (fun k => ((posDim (bsMul X k) W).toNat : ℝ)) (Ioi 0) := by
  intro k hk k' _ hkk'
  show ((posDim (bsMul X k') W).toNat : ℝ) ≤ ((posDim (bsMul X k) W).toNat : ℝ)
  exact_mod_cast ENat.toNat_le_toNat (posDim_bsMul_anti hγ hX hk hkk' W)
    (posDim_ne_top hγ hγ1 hX hk W)

/-- `ξ_J(k) = N_Z(k) - N_Z^J(k)` without penalty. -/
theorem dropPen_zero_eq (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m))
    (k : ℝ) : dropPen g b Z x J 0 k = ((posDim (bsMul Z k) ⊤).toNat : ℝ) -
      ((posDim (bsMul Z k) (neutralOn g b Z x J)).toNat : ℝ) := by
  simp [dropPen, penalty_zero]

/-- `0 ≤ ξ_J ≤ |J|`. -/
theorem dropPen_zero_mem (hγ : 0 < γ) (hγ1 : γ ≤ 1) {g b : ℝ} {Z : Plane → ℝ}
    (hZ : Admissible γ Z) (x : Fin m → Plane) (J : Finset (Fin m)) (hk : 0 < k) :
    0 ≤ dropPen g b Z x J 0 k ∧ dropPen g b Z x J 0 k ≤ J.card := by
  rw [dropPen_zero_eq]
  have hafin : posDim (bsMul Z k) ⊤ ≠ ⊤ := posDim_ne_top hγ hγ1 hZ hk ⊤
  have hca : posDim (bsMul Z k) (neutralOn g b Z x J) ≤ posDim (bsMul Z k) ⊤ :=
    posDim_mono le_top
  have hcfin := ne_top_of_le_ne_top hafin hca
  have h1 := ENat.toNat_le_toNat hca hafin
  have h2 : (posDim (bsMul Z k) ⊤).toNat ≤
      (posDim (bsMul Z k) (neutralOn g b Z x J)).toNat + J.card := by
    have h3 := ENat.toNat_le_toNat (posDim_top_le_add g b Z x J (bsMul Z k))
      (WithTop.add_ne_top.2 ⟨hcfin, ENat.natCast_ne_top _⟩)
    rwa [ENat.toNat_add hcfin (ENat.natCast_ne_top _), ENat.toNat_natCast] at h3
  constructor
  · rw [sub_nonneg]
    exact_mod_cast h1
  · have h4 : ((posDim (bsMul Z k) ⊤).toNat : ℝ) ≤
        (posDim (bsMul Z k) (neutralOn g b Z x J)).toNat + J.card := by exact_mod_cast h2
    linarith

theorem aestronglyMeasurable_dropPen_zero (hγ : 0 < γ) (hγ1 : γ ≤ 1) {g b : ℝ}
    {Z : Plane → ℝ} (hZ : Admissible γ Z) (x : Fin m → Plane) (J : Finset (Fin m)) :
    AEStronglyMeasurable (dropPen g b Z x J 0) (volume.restrict (Ioc 0 1)) := by
  have e : dropPen g b Z x J 0 = fun k => ((posDim (bsMul Z k) ⊤).toNat : ℝ) -
      ((posDim (bsMul Z k) (neutralOn g b Z x J)).toNat : ℝ) :=
    funext (dropPen_zero_eq g b Z x J)
  rw [e]
  refine (AEMeasurable.sub ?_ ?_).aestronglyMeasurable
  · exact aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneOn_posDim hγ hγ1 hZ ⊤).mono Ioc_subset_Ioi_self)
  · exact aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneOn_posDim hγ hγ1 hZ _).mono Ioc_subset_Ioi_self)

/-- Capping: `N_Z^n(k) ≤ N_{Y'}^n(k) + ξ_J(k)` if `N_Z^J(k) ≤ N_{Y'}(k)`. -/
theorem capCount_le_add_dropPen (hγ : 0 < γ) (hγ1 : γ ≤ 1) {g b : ℝ} {Z Y' : Plane → ℝ}
    (hZ : Admissible γ Z) (x : Fin m → Plane) (J : Finset (Fin m)) (n : ℕ∞) (hk : 0 < k)
    (hN : posDim (bsMul Z k) (neutralOn g b Z x J) ≤ negCount Y' k) :
    (capCount n Z k : ℝ≥0∞) ≤ capCount n Y' k + ENNReal.ofReal (dropPen g b Z x J 0 k) := by
  rw [dropPen_zero_eq]
  set a := posDim (bsMul Z k) ⊤
  set c := posDim (bsMul Z k) (neutralOn g b Z x J)
  have ha : a = negCount Z k := posDim_top_eq hγ hZ hk
  have hafin : a ≠ ⊤ := posDim_ne_top hγ hγ1 hZ hk ⊤
  have hca : c ≤ a := posDim_mono le_top
  have hcfin : c ≠ ⊤ := ne_top_of_le_ne_top hafin hca
  have hcn : c.toNat ≤ a.toNat := ENat.toNat_le_toNat hca hafin
  have hreal : ENNReal.ofReal ((a.toNat : ℝ) - (c.toNat : ℝ)) =
      ((a.toNat - c.toNat : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_sub hcn, ENNReal.ofReal_natCast]
  rw [hreal]
  have h1 : negCount Z k ≤ c + ((a.toNat - c.toNat : ℕ) : ℕ∞) := by
    calc negCount Z k = (a.toNat : ℕ∞) := by rw [ENat.natCast_toNat hafin, ha]
      _ ≤ (c.toNat : ℕ∞) + ((a.toNat - c.toNat : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add]
          exact_mod_cast le_add_tsub
      _ = c + _ := by rw [ENat.natCast_toNat hcfin]
  have key : capCount n Z k ≤ capCount n Y' k + ((a.toNat - c.toNat : ℕ) : ℕ∞) := by
    rcases le_total n c with h | h
    · exact (min_le_left _ _).trans (le_add_right (le_min le_rfl (h.trans hN)))
    · calc capCount n Z k ≤ negCount Z k := min_le_right _ _
        _ ≤ c + _ := h1
        _ ≤ capCount n Y' k + _ := add_le_add (le_min h hN) le_rfl
  have := ENat.toENNReal_le.2 key
  rwa [ENat.toENNReal_add, ENat.toENNReal_coe] at this

/-- The layer cake formula with a measurable loss: if `k₁(Z) ≤ 1` and
`N_Z^n(k) ≤ N_{Y'}^n(k) + ξ(k)` for `0 < k < 1`, then `M_n(Z) ≤ M_n(Y') + ∫_0^1 ξ d(k^r)`. -/
theorem momentSum_le_add_lintegral (hγ : 0 < γ) {Z Y' : Plane → ℝ} (hZ : IsPot γ Z)
    (hY' : IsPot γ Y') (hZ1 : pole Z ≤ 1) {n : ℕ∞} {ξ : ℝ → ℝ}
    (hξm : AEMeasurable ξ (volume.restrict (Ioo 0 1)))
    (hcount : ∀ k : ℝ, 0 < k → k < 1 →
      (capCount n Z k : ℝ≥0∞) ≤ capCount n Y' k + ENNReal.ofReal (ξ k)) :
    momentSum n γ Z ≤ momentSum n γ Y' +
      ∫⁻ k in Ioo 0 1, ENNReal.ofReal (ξ k) * ENNReal.ofReal (r γ * k ^ (r γ - 1)) := by
  set w : ℝ → ℝ≥0∞ := fun k => ENNReal.ofReal (r γ * k ^ (r γ - 1)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (by fun_prop : Measurable fun k : ℝ => k ^ (r γ - 1))
  rw [momentSum_eq_lintegral_capCount' hγ hZ, momentSum_eq_lintegral_capCount' hγ hY']
  set G : ℝ → ℝ≥0∞ := (Ioo 0 1).indicator fun k => ENNReal.ofReal (ξ k) * w k
  have hpt : ∀ᵐ k ∂(volume.restrict (Ioi (0 : ℝ))),
      (capCount n Z k : ℝ≥0∞) * w k ≤ (capCount n Y' k : ℝ≥0∞) * w k + G k := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun k (hk : 0 < k) => ?_)
    simp only [G]
    by_cases hk1 : k < 1
    · rw [indicator_of_mem (mem_Ioo.2 ⟨hk, hk1⟩), ← add_mul]
      exact mul_le_mul_left (hcount k hk hk1) (w k)
    · have h0 : capCount n Z k = 0 := by
        rw [capCount, negCount_eq_zero_of_pole_le hγ hZ hk (hZ1.trans (not_lt.1 hk1))]
        simp
      rw [h0, ENat.toENNReal_zero, zero_mul]
      exact zero_le
  have hGm : AEMeasurable G (volume.restrict (Ioi 0)) := by
    refine (aemeasurable_indicator_iff measurableSet_Ioo).2 ?_
    rw [Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_self]
    exact (ENNReal.measurable_ofReal.comp_aemeasurable hξm).mul hwm.aemeasurable
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_add_right' _ hGm, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_self]

/-- The real form: `M_n(Z) - M_n(Y') ≤ ∫_0^1 ξ d(k^r)` for a measurable `ξ` with
`0 ≤ ξ ≤ B` on `(0, 1]`. -/
theorem moment_sub_le_dkr (hγ : 0 < γ) {Z Y' : Plane → ℝ} (hZ : IsPot γ Z) (hY' : IsPot γ Y')
    (hZ1 : pole Z ≤ 1) {n : ℕ∞} (hfin : momentSum n γ Y' ≠ ⊤) {ξ : ℝ → ℝ} {B : ℝ}
    (hξm : AEStronglyMeasurable ξ (volume.restrict (Ioc 0 1)))
    (hξ0 : ∀ k ∈ Ioc (0 : ℝ) 1, 0 ≤ ξ k) (hξB : ∀ k ∈ Ioc (0 : ℝ) 1, ξ k ≤ B)
    (hcount : ∀ k : ℝ, 0 < k → k < 1 →
      (capCount n Z k : ℝ≥0∞) ≤ capCount n Y' k + ENNReal.ofReal (ξ k)) :
    moment n γ Z - moment n γ Y' ≤ dkr (r γ) ξ 0 1 := by
  have hr := LTFixedRank.Exps.r_pos hγ
  have hw : IntegrableOn (fun k : ℝ => r γ * k ^ (r γ - 1)) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (r γ)).1
  have hint : IntegrableOn (fun k => ξ k * (r γ * k ^ (r γ - 1))) (Ioc 0 1) :=
    hw.bdd_mul hξm ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun k hk => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hξ0 k hk)]
      exact hξB k hk))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] fun k => ξ k * (r γ * k ^ (r γ - 1)) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun k hk =>
      mul_nonneg (hξ0 k hk) (mul_nonneg hr.le (Real.rpow_nonneg hk.1.le _)))
  have hI : ∫⁻ k in Ioo 0 1, ENNReal.ofReal (ξ k) * ENNReal.ofReal (r γ * k ^ (r γ - 1)) =
      ENNReal.ofReal (dkr (r γ) ξ 0 1) := by
    rw [dkr, ofReal_integral_eq_lintegral_ofReal hint hnn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
    rw [ENNReal.ofReal_mul (hξ0 k hk)]
  have hξm' : AEMeasurable ξ (volume.restrict (Ioo 0 1)) :=
    hξm.aemeasurable.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  have h := momentSum_le_add_lintegral hγ hZ hY' hZ1 hξm' hcount
  rw [hI] at h
  have hfin' : momentSum n γ Y' + ENNReal.ofReal (dkr (r γ) ξ 0 1) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  have h2 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin' h) hfin').2 h
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (show 0 ≤ dkr (r γ) ξ 0 1 from integral_nonneg_of_ae hnn)] at h2
  simp only [moment]
  linarith

end Count

/-! ### (drop) -/

section Main

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem thetaC_le {K Cf : ℝ} (hCf0 : 0 ≤ Cf) (hg1 : g ≤ 1) (hcsep : 0 ≤ csep) {X : ℝ}
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hdX : Disks.coreRad b g ≤ X ^ 2)
    (h1g : Real.exp (-1 / g) ≤ X ^ 2) :
    thetaC K Cf g b csep ≤ 64 * π * (√K * (csep / 4) + Cf * √unitArea) ^ 2 * X := by
  have hα0 : 0 ≤ alphaC K Cf g b csep := alphaC_nonneg hCf0 hcsep
  have hd1 : Disks.coreRad b g ≤ 1 := hdX.trans (pow_le_one₀ hX0 hX1)
  have hα : alphaC K Cf g b csep ≤ X ^ 2 * (√K * (csep / 4) + Cf * √unitArea) := by
    have h2 : √K * (csep / 4) + Cf * √unitArea * Disks.coreRad b g ≤
        √K * (csep / 4) + Cf * √unitArea := by
      have := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hCf0 (Real.sqrt_nonneg unitArea))
      linarith
    exact mul_le_mul h1g h2 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hCf0 (Real.sqrt_nonneg _)) (Disks.coreRad_pos b g).le))
      (sq_nonneg X)
  have hα2 := pow_le_pow_left₀ hα0 hα 2
  have hX4 : X ^ 4 ≤ X := pow_le_of_le_one hX0 hX1 (by norm_num)
  unfold thetaC
  calc 64 * π * g * alphaC K Cf g b csep ^ 2
      ≤ 64 * π * 1 * (X ^ 2 * (√K * (csep / 4) + Cf * √unitArea)) ^ 2 := by
        gcongr
    _ = 64 * π * (√K * (csep / 4) + Cf * √unitArea) ^ 2 * X ^ 4 := by ring
    _ ≤ 64 * π * (√K * (csep / 4) + Cf * √unitArea) ^ 2 * X := by gcongr

theorem uC_le {Cf : ℝ} (hCf0 : 0 ≤ Cf) (hg1 : g ≤ 1) {X : ℝ}
    (hdX : Disks.coreRad b g ≤ X ^ 2) :
    uC Cf g b csep ≤ 64 * π * (Cf / (csep / 4) ^ 2) ^ 2 * X ^ 4 := by
  have hβ0 : 0 ≤ betaC Cf g b csep := betaC_nonneg hCf0
  have hβ : betaC Cf g b csep ≤ Cf / (csep / 4) ^ 2 * X ^ 2 := by
    unfold betaC
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hdX (div_nonneg hCf0 (sq_nonneg _))
  have hβ2 := pow_le_pow_left₀ hβ0 hβ 2
  unfold uC
  calc 64 * π * g * betaC Cf g b csep ^ 2 ≤ 64 * π * 1 * (Cf / (csep / 4) ^ 2 * X ^ 2) ^ 2 := by
        gcongr
    _ = 64 * π * (Cf / (csep / 4) ^ 2) ^ 2 * X ^ 4 := by ring

theorem final_scalar {lamε Lg e₁ Jc ρ uA Λ CL M₂ X g ε₁ : ℝ} (hg : 0 < g) (hX0 : 0 < X)
    (hlamε : lamε ≤ Λ) (hLg0 : 0 ≤ Lg) (hLg : Lg ≤ CL / g) (he₁0 : 0 ≤ e₁)
    (he₁ : e₁ ≤ (2 + M₂) * X ^ 4) (hJc0 : 0 ≤ Jc) (hJc : Jc ≤ X⁻¹) (hρuA : 0 ≤ ρ ^ 2 * uA)
    (hΛ : 0 ≤ Λ) (hCL : 0 ≤ CL) (hM₂ : 0 ≤ M₂) (hX : X ≤ ε₁ * g)
    (hε₁ : ε₁ * (Λ * CL * (2 + M₂) * (ρ ^ 2 * uA)) ≤ 1) :
    lamε * (Lg * (e₁ * (Jc * (ρ ^ 2 * uA)))) ≤ X ^ 2 := by
  have hM0 : 0 ≤ Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) :=
    mul_nonneg (mul_nonneg (mul_nonneg hΛ hCL) (by linarith)) hρuA
  have hB0 : 0 ≤ (2 + M₂) * X ^ 4 * (X⁻¹ * (ρ ^ 2 * uA)) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg (inv_nonneg.2 hX0.le) hρuA)
  have h1 : Jc * (ρ ^ 2 * uA) ≤ X⁻¹ * (ρ ^ 2 * uA) := mul_le_mul_of_nonneg_right hJc hρuA
  have h2 : e₁ * (Jc * (ρ ^ 2 * uA)) ≤ (2 + M₂) * X ^ 4 * (X⁻¹ * (ρ ^ 2 * uA)) :=
    mul_le_mul he₁ h1 (mul_nonneg hJc0 hρuA) (mul_nonneg (by linarith) (by positivity))
  have h3 : Lg * (e₁ * (Jc * (ρ ^ 2 * uA))) ≤
      CL / g * ((2 + M₂) * X ^ 4 * (X⁻¹ * (ρ ^ 2 * uA))) :=
    mul_le_mul hLg h2 (mul_nonneg he₁0 (mul_nonneg hJc0 hρuA)) (div_nonneg hCL hg.le)
  have h4 : lamε * (Lg * (e₁ * (Jc * (ρ ^ 2 * uA)))) ≤
      Λ * (CL / g * ((2 + M₂) * X ^ 4 * (X⁻¹ * (ρ ^ 2 * uA)))) := by
    rcases le_total 0 lamε with h | h
    · exact mul_le_mul hlamε h3 (mul_nonneg hLg0 (mul_nonneg he₁0 (mul_nonneg hJc0 hρuA))) hΛ
    · exact (mul_nonpos_of_nonpos_of_nonneg h
        (mul_nonneg hLg0 (mul_nonneg he₁0 (mul_nonneg hJc0 hρuA)))).trans
        (mul_nonneg hΛ (mul_nonneg (div_nonneg hCL hg.le) hB0))
  have e : Λ * (CL / g * ((2 + M₂) * X ^ 4 * (X⁻¹ * (ρ ^ 2 * uA)))) =
      Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) * X ^ 3 / g := by
    field_simp
  have hMX : Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) * X ≤ g := by
    calc Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) * X
        ≤ Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) * (ε₁ * g) := mul_le_mul_of_nonneg_left hX hM0
      _ = ε₁ * (Λ * CL * (2 + M₂) * (ρ ^ 2 * uA)) * g := by ring
      _ ≤ 1 * g := mul_le_mul_of_nonneg_right hε₁ hg.le
      _ = g := one_mul g
  rw [e] at h4
  refine h4.trans ?_
  rw [div_le_iff₀ hg]
  calc Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) * X ^ 3 =
      X ^ 2 * (Λ * CL * (2 + M₂) * (ρ ^ 2 * uA) * X) := by ring
    _ ≤ X ^ 2 * g := mul_le_mul_of_nonneg_left hMX (sq_nonneg X)

/-- **(drop) at a fixed coupling** (lines 582–600): under the smallness conditions on `g`,
`𝒞(Z) - 𝒞(Z 1_{Aᶜ}) ≤ ∫_0^1 ξ_J d(k^r) + (λ + ε) L₁ e₁ |J| ρ₀² |B_1|`, `e₁ = 2e^{-2/g} + u₀`. -/
theorem drop_fixed {K Cf : ℝ} (hK0 : 0 < K)
    (hK : ∀ {k d : ℝ} {x₀ y : Plane}, 0 < k → 0 < d → y ∈ ball x₀ d →
      ∫⁻ z in ball x₀ d,
          ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (K * d ^ 2))
    (hCf0 : 0 < Cf)
    (hCf : ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
      0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
      ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
        |srcPot k ((ball x₀ d)ᶜ.indicator s) x - srcPot k ((ball x₀ d)ᶜ.indicator s) y| ≤
          (Cf / d ^ 2 * √(∫ z in ball x₀ d, srcPot k s z ^ 2) +
            Cf / d * ∫ z in ball x₀ d, |s z|) * dist x y)
    (hg : 0 < g) (hg1 : g ≤ 1) {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ}
    (hP : LocalProblem g (n : ℕ∞) Cs lam ε Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν ≤ 1 / 4) (hcsep : 0 < csep) (hd : 16 * Disks.coreRad b g ≤ csep)
    (hρT : csep / 4 < Real.exp (100 * Scales.T g)) (J : Finset (Fin m))
    (hJ : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4)
    (hθ : thetaC K Cf g b csep ≤ 1 / 2) (he₁ : 2 * Real.exp (-2 / g) + uC Cf g b csep ≤ 1) :
    Cs Z - Cs ((coreSet g b x J)ᶜ.indicator Z) ≤ dkr (r g) (dropPen g b Z x J 0) 0 1 +
      (lam + ε) * (L1 g * ((2 * Real.exp (-2 / g) + uC Cf g b csep) *
        (J.card * ((csep / 4) ^ 2 * unitArea)))) := by
  have hZa := hP.admissible
  have hZ : IsPot g Z := hZa.isPot
  have hd0 := Disks.coreRad_pos b g
  have hρ0 : 0 ≤ csep / 4 := div_nonneg hcsep.le (by norm_num)
  have hdρ : Disks.coreRad b g + csep / 4 ≤ csep := by linarith
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set S := bigSet x J (csep / 4)
  have hS : MeasurableSet S := measurableSet_bigSet x J (csep / 4)
  set θ₀ := thetaC K Cf g b csep
  set u₀ := uC Cf g b csep
  have hπg : 0 ≤ 64 * π * g := mul_nonneg (by positivity) hg.le
  have hu₀ : 0 ≤ u₀ := mul_nonneg hπg (sq_nonneg _)
  have hθ₀ : 0 ≤ θ₀ := mul_nonneg hπg (sq_nonneg _)
  have hU : IsPot g (S.indicator fun _ => u₀) := ⟨measurable_const.indicator hS,
    fun y => indicator_nonneg (fun _ _ => hu₀) y,
    memLp_indicator_const _ hS.nullMeasurableSet u₀
      (Or.inr (volume_bigSet_ne_top x J (csep / 4)))⟩
  have hθm : Measurable (S.indicator fun _ => θ₀) := measurable_const.indicator hS
  have hθ0 : ∀ y, 0 ≤ S.indicator (fun _ => θ₀) y := fun y => indicator_nonneg (fun _ _ => hθ₀) y
  have hθ1 : ∀ y, S.indicator (fun _ => θ₀) y ≤ 1 / 2 := fun y => by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact hθ
    · rw [indicator_of_notMem hy]; norm_num
  set Y' := rulePot Y (S.indicator fun _ => u₀) (S.indicator fun _ => θ₀)
  have hY' : IsPot g Y' := isPot_rulePot hY hU hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hYY' : ∀ y, Y y ≤ Y' y :=
    le_rulePot_left hY.nonneg hU.nonneg hθ0 fun y => (hθ1 y).trans_lt (by norm_num)
  have hvp := hP.vp Y' hY'
  have hlip := (abs_le.1 (hP.lip Y' Y hY' hY)).2
  have hD : priceDist g Y' Y = price g Y' - price g Y :=
    priceDist_eq_sub_of_le hg hY'.nonneg hY'.memLp hY.nonneg hY.memLp hYY'
  have hprice : priceDist g Y' Y ≤
      L1 g * ((2 * Real.exp (-2 / g) + u₀) * (J.card * ((csep / 4) ^ 2 * unitArea))) :=
    priceDist_rulePot_le hg hZ H hρ0 hdρ hρT J hθ₀ hθ hu₀ he₁
  have hmom : moment n g Z - moment n g Y' ≤ dkr (r g) (dropPen g b Z x J 0) 0 1 := by
    refine moment_sub_le_dkr hg hZ hY' hP.pole_eq.le (momentSum_coe_ne_top_of_isPot hg hY' n)
      (aestronglyMeasurable_dropPen_zero hg hg1 hZa x J)
      (fun k hk => (dropPen_zero_mem hg hg1 hZa x J hk.1).1)
      (fun k hk => (dropPen_zero_mem hg hg1 hZa x J hk.1).2) fun k hk _ => ?_
    exact capCount_le_add_dropPen hg hg1 hZa x J n hk
      (posDim_neutralOn_le hK0 hK hCf0 hCf hg hZ H hν hcsep hd hρT J hJ hθ hk)
  have hlam : 0 ≤ lam + ε := by linarith [hP.one_sub_le, hP.eps_nonneg]
  have h1 := mul_le_mul_of_nonneg_left hprice hlam
  rw [hD] at hlip h1
  linarith

/-- **(drop)** (paper, lines 582–600; `docs/blueprint/local-matrix.md` §5): the statement of
`Local.drop`, with `ν₀ = 1/4` and `c = min(1, b)`. -/
theorem drop_main : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c : ℝ, 0 < ν₀ ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ J : Finset (Fin m), (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) →
          Cs Z - Cs (Z - ∑ i ∈ J, coreAt g b Z x i) ≤
            dkr (r g) (dropPen g b Z x J 0) 0 1 + Real.exp (-(c / g)) := by
  intro b csep hb hcsep
  obtain ⟨K, hK0, hK⟩ := lintegral_freeKernel_sub_sq_le
  obtain ⟨Cf, hCf0, hCf⟩ := far_lipschitz
  obtain ⟨Clam, hClam0, hlamC⟩ := Disks.lam_add_eps_le
  obtain ⟨CL, hCL0, hL⟩ := LTFixedRank.L1_upper
  obtain ⟨m₀, hm₀0, hm₀1, hm₀b⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ m₀ ≤ b :=
    ⟨min 1 b, lt_min one_pos hb, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ, M = √K * (csep / 4) + Cf * √unitArea := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ, M = 64 * π * (Cf / (csep / 4) ^ 2) ^ 2 := ⟨_, rfl⟩
  have hM₂0 : 0 ≤ M₂ := by rw [hM₂]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 64 * π * M₁ ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨M₃, hM₃⟩ : ∃ M : ℝ,
      M = (1 + Clam) * CL * (2 + M₂) * ((csep / 4) ^ 2 * unitArea) := ⟨_, rfl⟩
  have hM₃0 : 0 ≤ M₃ := by
    rw [hM₃]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hCL0.le) (by linarith))
      (mul_nonneg (sq_nonneg _) unitArea_nonneg)
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ,
      ε₁ = min (min (csep / 64) (1 / (2 * Q + 1))) (min (1 / (2 + M₂)) (1 / (M₃ + 1))) :=
    ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min (lt_min (by positivity) (one_div_pos.2 (by linarith)))
      (lt_min (one_div_pos.2 (by linarith)) (one_div_pos.2 (by linarith)))
  have hε₁a : ε₁ ≤ csep / 64 := hε₁ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε₁b : ε₁ ≤ 1 / (2 * Q + 1) := hε₁ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hε₁c : ε₁ ≤ 1 / (2 + M₂) := hε₁ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε₁d : ε₁ ≤ 1 / (M₃ + 1) := hε₁ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hF2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 5 * Scales.T g ≤ m₀ / 2 * g ^ (-(1 : ℝ)) := by
    filter_upwards [Selection.eventually_mul_rpow_neg_le (C := 10 / m₀)
      (show (80 / 1000 : ℝ) < 1 by norm_num)] with g hg
    have e : 5 * Scales.T g = m₀ / 2 * (10 / m₀ * g ^ (-(80 / 1000 : ℝ))) := by
      unfold Scales.T
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hF3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), csep / 4 < Real.exp (100 * Scales.T g) :=
    (Real.tendsto_exp_atTop.comp (Scales.tendsto_T.const_mul_atTop
      (by norm_num : (0 : ℝ) < 100))).eventually_gt_atTop (csep / 4)
  have hF4 := Selection.eventually_exp_neg_le (a := 1) (c := m₀ / 2) (C := ε₁) (N := 1)
    one_pos (by positivity) hε₁0
  refine ⟨1 / 4, m₀, by norm_num, hm₀0, fun ν _ hν => ?_⟩
  filter_upwards [hlamC, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos), hF2, hF3, hF4]
    with g hlamg hg01 hT hρT hX
  obtain ⟨hg0, hg1⟩ := hg01
  intro n Cs lam ε Z m x hP hε H J hJ
  rw [Real.rpow_neg_one] at hT hX
  rw [Real.rpow_one] at hX
  set X := Real.exp (-(m₀ / 2 * g⁻¹)) with hX_def
  have hX0 : 0 < X := Real.exp_pos _
  have hXε : X ≤ ε₁ := hX.trans (mul_le_of_le_one_right hε₁0.le hg1.le)
  have hε₁1 : ε₁ ≤ 1 := hε₁c.trans (by rw [div_le_one (by linarith)]; linarith)
  have hX1 : X ≤ 1 := hXε.trans hε₁1
  have hsq : ∀ t : ℝ, Real.exp (2 * t) = Real.exp t ^ 2 := fun t => by
    rw [← Real.exp_nat_mul]; norm_num
  have hgi : 0 ≤ g⁻¹ := inv_nonneg.2 hg0.le
  have hdX : Disks.coreRad b g ≤ X ^ 2 := by
    rw [Disks.coreRad, hX_def, ← hsq]
    apply Real.exp_le_exp.2
    have h1 : m₀ * g⁻¹ ≤ b * g⁻¹ := mul_le_mul_of_nonneg_right hm₀b hgi
    have e : -b / g = -(b * g⁻¹) := by ring
    rw [e]; linarith
  have h1g : Real.exp (-1 / g) ≤ X ^ 2 := by
    rw [hX_def, ← hsq]
    apply Real.exp_le_exp.2
    have h1 : m₀ * g⁻¹ ≤ 1 * g⁻¹ := mul_le_mul_of_nonneg_right hm₀1 hgi
    have e : -1 / g = -(1 * g⁻¹) := by ring
    rw [e]; linarith
  have h2g : Real.exp (-2 / g) ≤ X ^ 4 := by
    have e : Real.exp (-2 / g) = Real.exp (-1 / g) ^ 2 := by
      rw [← hsq]; congr 1; ring
    rw [e, show X ^ 4 = (X ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1g 2
  have hJX : (J.card : ℝ) ≤ X⁻¹ := by
    refine hJ.trans ?_
    rw [hX_def, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 hT
  have hcX : Real.exp (-(m₀ / g)) = X ^ 2 := by
    rw [hX_def, ← hsq]; congr 1; ring
  have hX2 : X ^ 2 ≤ X := by nlinarith
  have hd : 16 * Disks.coreRad b g ≤ csep := by linarith
  have hJc : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4 := by
    have hdJ : Disks.coreRad b g * J.card ≤ X := by
      calc Disks.coreRad b g * J.card ≤ X ^ 2 * X⁻¹ :=
            mul_le_mul hdX hJX (Nat.cast_nonneg _) (sq_nonneg _)
        _ = X := by rw [sq, mul_assoc, mul_inv_cancel₀ hX0.ne', mul_one]
    have hgdJ : g * (Disks.coreRad b g * J.card) ≤ X :=
      (mul_le_of_le_one_left (mul_nonneg (Disks.coreRad_pos b g).le (Nat.cast_nonneg _))
        hg1.le).trans hdJ
    rw [div_le_iff₀ hcsep]
    linarith
  have hθ : thetaC K Cf g b csep ≤ 1 / 2 := by
    have h := thetaC_le (K := K) hCf0.le hg1.le hcsep.le hX0.le hX1 hdX h1g
    rw [← hM₁, ← hQ] at h
    have hQX : Q * X ≤ Q * (1 / (2 * Q + 1)) := mul_le_mul_of_nonneg_left (hXε.trans hε₁b) hQ0
    have hQ2 : Q * (1 / (2 * Q + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have he₁4 : 2 * Real.exp (-2 / g) + uC Cf g b csep ≤ (2 + M₂) * X ^ 4 := by
    have h := uC_le (b := b) (csep := csep) hCf0.le hg1.le hdX
    rw [← hM₂] at h
    linarith
  have he₁ : 2 * Real.exp (-2 / g) + uC Cf g b csep ≤ 1 := by
    have hX4 : X ^ 4 ≤ X := pow_le_of_le_one hX0.le hX1 (by norm_num)
    calc _ ≤ (2 + M₂) * X ^ 4 := he₁4
      _ ≤ (2 + M₂) * (1 / (2 + M₂)) :=
          mul_le_mul_of_nonneg_left (hX4.trans (hXε.trans hε₁c)) (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith [Disks.coreRad_pos b g]
  rw [sub_sum_coreAt H hd4 J]
  refine (drop_fixed hK0 hK hCf0 hCf hg0 hg1.le hP H hν hcsep hd hρT J hJc hθ he₁).trans
    (add_le_add le_rfl ?_)
  rw [hcX]
  have hlog : g * Real.log (1 / g) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.2 hg0)) hg0.le
    rw [mul_sub, mul_one_div_cancel hg0.ne', mul_one] at h
    linarith
  have hlamΛ : lam + ε ≤ 1 + Clam := by
    have h1 := hlamg n Cs lam ε Z hP hε
    have h2 := mul_le_mul_of_nonneg_left hlog hClam0.le
    have e : Clam * g * Real.log (1 / g) = Clam * (g * Real.log (1 / g)) := by ring
    linarith
  have hM₃' : ε₁ * ((1 + Clam) * CL * (2 + M₂) * ((csep / 4) ^ 2 * unitArea)) ≤ 1 := by
    rw [← hM₃]
    have h1 : ε₁ * M₃ ≤ 1 / (M₃ + 1) * M₃ := mul_le_mul_of_nonneg_right hε₁d hM₃0
    have h2 : 1 / (M₃ + 1) * M₃ ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by linarith)]
      linarith
    linarith
  have hu₀ : 0 ≤ uC Cf g b csep := mul_nonneg (mul_nonneg (by positivity) hg0.le) (sq_nonneg _)
  exact final_scalar hg0 hX0 hlamΛ (L1_nonneg g) (hL g hg0 hg1.le)
    (add_nonneg (by positivity) hu₀) he₁4
    (Nat.cast_nonneg _) hJX (mul_nonneg (sq_nonneg _) unitArea_nonneg) (by linarith) hCL0.le
    hM₂0 hX hM₃'

end Main

end Drop

end LTSmallExp.Local
