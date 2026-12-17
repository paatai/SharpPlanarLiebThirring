import LTFixedRank.Spectral.Resolvent.Defs
import LTFixedRank.Spectral.Resolvent.Abstract
import LTFixedRank.Spectral.Resolvent.Gap
import LTFixedRank.Spectral.Resolvent.Extensions
import LTFixedRank.Spectral.Resolvent.Kernel

/-!
# Background resolvents, their kernels, and background inertia (interfaces)

Definitions in `Spectral/Resolvent/Defs.lean`: `NoEigenAt`, `resolvent W u = (-Δ - W + u²)⁻¹`
(weakly on `H¹`), `resolventKernel W u = Γ_u^W`, `stripEntry` (Neumann-series continuation in
the spectral parameter).

Interfaces (milestone I08 unless stated):
* `resolvent_spec`, `resolvent_eq_of_weak`: existence and uniqueness of the weak solution;
* `norm_resolvent_le_of_gap`: `u² ‖R_u^W‖ ≤ 2` under a spectral gap below `-4u²`;
* `kernelOp_resolventKernel`: a bounded kernel exists for `W ∈ L¹ ∩ Lᵖ` (compact wells, and
  wells plus integrable bounded tails);
* `resolventKernel_eq_bsInv`, `integral_resolventKernel_mul`: the kernel through
  `S_u = (1 - B_W(u))⁻¹`, `Γ = G + ⟪√W G(x - ·), S √W G(· - y)⟫`, and `Γ W h = ⟪√W G(x - ·), S √W h⟫`;
* `resolventKernel_zero`: `Γ_u^0(x, y) = G_u(x - y)`;
* `resolventKernel_add`: the second resolvent identity at kernel level,
  `Γ^{W+T} = Γ^W + Γ^W T Γ^{W+T}` for bounded integrable `T ≥ 0`;
* `resolventKernel_add_le`: small positive additions (paper, §5 "Small positive additions"):
  with `|Γ^W| ≤ C G_u` on `Ω²` and `u² ‖R^W‖ ≤ C`, adding `T ≥ 0` supported in `Ω` with
  `d_T = ‖T‖₁ + u⁻² ‖T‖_∞ ≤ δ` changes the kernel on `Ω²` by at most `C' d_T G_u`, upwards when
  `Γ^W ≥ 0` on `Ω²` (Neumann series);
* `norm_resolvent_add_sub_le`: the (bathgram) bound `‖u(R^{W+T} - R^W)√Y‖ ≤ C' u⁻² ‖T‖_∞ ‖u R^W √Y‖`;
* `stripEntry_differentiableOn`, `norm_stripEntry_le`, `stripEntry_resolvent`: analytic
  continuation of resolvent matrix elements to `|s - u²| ‖R_u‖ < 1`, which contains the strip
  `s = u² e^{2iy}` with `|e^{2iy} - 1| < 1/2` when `u² ‖R_u‖ ≤ 2`;
* background inertia: `bs_inertia_of_integrable` in `Spectral/BSBackground.lean`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The background Birman–Schwinger operator `√Y R_u^W √Y`. -/
def bsBg (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y => Real.sqrt (Y x) * resolventKernel W u x y * Real.sqrt (Y y)

variable {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ}

theorem resolvent_spec (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) (g : L2) :
    ∃ w : H1, toL2 w = resolvent W u g ∧ ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ :=
  ResolventGap.resolvent_spec' hγ hW hWm hW0 hu hgap g

/-- Uniqueness: any weak solution is the resolvent applied to the source. -/
theorem resolvent_eq_of_weak (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) {g : L2}
    {w : H1} (hw : ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ) :
    toL2 w = resolvent W u g :=
  resolvent_eq_of_weak_proof (resolvent_spec hγ hW hWm hW0 hu hgap) hw

/-- A bounded kernel exists for `W ∈ L¹ ∩ Lᵖ`. -/
theorem kernelOp_resolventKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    IsBoundedKernel volume (resolventKernel W u) ∧
      kernelOp volume (resolventKernel W u) = resolvent W u :=
  kernelOp_resolventKernel_proof hγ hW hW1 hWm hW0 hu hgap

/-- The kernel through the Birman–Schwinger inverse: a.e.
`Γ_u^W(x, y) = G_u(x - y) + ⟪√W G_u(x - ·), S_u (√W G_u(· - y))⟫`, `S_u = (1 - B_W(u))⁻¹`. -/
theorem resolventKernel_eq_bsInv (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume), resolventKernel W u p.1 p.2 =
      freeKernel u (p.1 - p.2) + ⟪sqrtWG W u p.1, bsInv W u (sqrtWG W u p.2)⟫_ℝ :=
  resolventKernel_eq_bsInv_proof hγ hW hW1 hWm hW0 hu hgap

/-- `R_u^W √W = R_u^0 √W S_u` at kernel level: for `√W h ∈ L²`, for a.e. `x` the integral
`∫ Γ_u^W(x, z) W(z) h(z) dz` converges absolutely and equals `⟪√W G_u(x - ·), S_u (√W h)⟫`. -/
theorem integral_resolventKernel_mul (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) {h : Plane → ℝ} (hh : MemLp (fun z => Real.sqrt (W z) * h z) 2) :
    ∀ᵐ x, Integrable (fun z => resolventKernel W u x z * W z * h z) ∧
      ∫ z, resolventKernel W u x z * W z * h z = ⟪sqrtWG W u x, bsInv W u (hh.toLp _)⟫_ℝ :=
  integral_resolventKernel_mul_proof hγ hW hW1 hWm hW0 hu hgap hh

theorem resolventKernel_zero {u : ℝ} (hu : 0 < u) :
    (fun p : Plane × Plane => resolventKernel 0 u p.1 p.2) =ᵐ[volume.prod volume]
      fun p => freeKernel u (p.1 - p.2) :=
  resolventKernel_zero_proof hu

/-- A spectral gap below `-u²` bounds the resolvent: if all min–max values of `W` are either
`≥ 4u²` or `0`, then `u² ‖R_u^W‖ ≤ 2`. -/
theorem norm_resolvent_le_of_gap (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : ∀ j, 1 ≤ j → kSq W j = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W j) :
    u ^ 2 * ‖resolvent W u‖ ≤ 2 :=
  (ResolventGap.norm_resolvent_le_of_gap' hγ hW hWm hW0 hu hgap).trans (by norm_num)

/-- Second resolvent identity at kernel level: `Γ^{W+T} = Γ^W + Γ^W T Γ^{W+T}` a.e., with
absolutely convergent middle integral, for bounded integrable `T ≥ 0`. -/
theorem resolventKernel_add (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {T : Plane → ℝ}
    (hTm : Measurable T) (hT0 : ∀ x, 0 ≤ T x) (hT1 : Integrable T) {M : ℝ} (hTM : ∀ x, T x ≤ M)
    (hu : 0 < u) (hgap : NoEigenAt W u) (hgapT : NoEigenAt (W + T) u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      Integrable (fun z => resolventKernel W u p.1 z * T z * resolventKernel (W + T) u z p.2) ∧
      resolventKernel (W + T) u p.1 p.2 = resolventKernel W u p.1 p.2 +
        ∫ z, resolventKernel W u p.1 z * T z * resolventKernel (W + T) u z p.2 := by
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  have hWT0 : ∀ x, 0 ≤ (W + T) x := fun x => add_nonneg (hW0 x) (hT0 x)
  exact resolventKernel_add_proof hγ hW hWm hTm hT0 hT1 hTM
    (resolvent_spec hγ hW hWm hW0 hu hgap)
    (resolvent_spec hγ (hW.add hT) (hWm.add hTm) hWT0 hu hgapT)
    (kernelOp_resolventKernel hγ hW hW1 hWm hW0 hu hgap)
    (kernelOp_resolventKernel hγ (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT)

/-- Second resolvent identity at kernel level in the other order:
`Γ^{W+T} = Γ^W + Γ^{W+T} T Γ^W` a.e., with absolutely convergent middle integral. -/
theorem resolventKernel_add' (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {T : Plane → ℝ}
    (hTm : Measurable T) (hT0 : ∀ x, 0 ≤ T x) (hT1 : Integrable T) {M : ℝ} (hTM : ∀ x, T x ≤ M)
    (hu : 0 < u) (hgap : NoEigenAt W u) (hgapT : NoEigenAt (W + T) u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      Integrable (fun z => resolventKernel (W + T) u p.1 z * T z * resolventKernel W u z p.2) ∧
      resolventKernel (W + T) u p.1 p.2 = resolventKernel W u p.1 p.2 +
        ∫ z, resolventKernel (W + T) u p.1 z * T z * resolventKernel W u z p.2 := by
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  have hTb : ∀ x, |T x| ≤ M := fun x => by rw [abs_of_nonneg (hT0 x)]; exact hTM x
  have hWT0 : ∀ x, 0 ≤ (W + T) x := fun x => add_nonneg (hW0 x) (hT0 x)
  have hspec := resolvent_spec hγ hW hWm hW0 hu hgap
  have hspecT : SolvesWeak (W + T) u (resolvent (W + T) u) :=
    resolvent_spec hγ (hW.add hT) (hWm.add hTm) hWT0 hu hgapT
  have hk := kernelOp_resolventKernel hγ hW hW1 hWm hW0 hu hgap
  have hkT := kernelOp_resolventKernel hγ (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT
  have hid : resolvent (W + T) u =
      resolvent W u + resolvent (W + T) u ∘L mulL2 T hTm hTb ∘L resolvent W u := by
    ext1 g
    obtain ⟨w, hw, hwv⟩ := hspec g
    have h : ∀ v : H1, innerU u w v - formV (W + T) w v =
        ⟪g - mulL2 T hTm hTb (resolvent W u g), toL2 v⟫_ℝ := fun v => by
      have := hwv v
      rw [formV_add hγ hWm hW hTm hT hTb, hw, inner_sub_left]
      linarith
    have e := hspecT.toL2_eq h
    rw [hw, map_sub, eq_sub_iff_add_eq] at e
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact e.symm
  have hcomp := hkT.1.comp hk.1 hTm hTb
  have hsum := hk.1.add hcomp
  have hop : kernelOp volume (resolventKernel (W + T) u) = kernelOp volume
      (resolventKernel W u + compKernel (resolventKernel (W + T) u) T (resolventKernel W u)) := by
    rw [kernelOp_add hk.1 hcomp, kernelOp_compKernel hkT.1 hk.1 hTm hTb, hk.2, hkT.2]
    exact hid
  filter_upwards [ae_eq_of_kernelOp_eq hkT.1 hsum hop,
    ae_integrable_compKernel hkT.1 hk.1 hTm hTb] with p hp hpi
  exact ⟨hpi, hp⟩

/-- Small positive additions (Neumann series): the constants `δ, C'` depend only on `C`. If
`|Γ^W| ≤ C G_u` on `Ω²` and `u² ‖R^W‖ ≤ C`, then adding `T ≥ 0` supported in `Ω` with
`d_T = ∫ T + u⁻² sup T ≤ δ` keeps `-u²` off the spectrum and changes the kernel on `Ω²` by at most
`C' d_T G_u`; the change is nonnegative if `Γ^W ≥ 0` on `Ω²`. -/
theorem resolventKernel_add_le (hγ : 0 < γ) {C : ℝ} (hC : 0 < C) :
    ∃ δ > 0, ∃ C' > 0, ∀ (W T : Plane → ℝ) (Ω : Set Plane) (u M : ℝ),
      MemLp W (ENNReal.ofReal (1 + γ)) → Integrable W → Measurable W → (∀ x, 0 ≤ W x) →
      MeasurableSet Ω → Measurable T → (∀ x, 0 ≤ T x) → (∀ x, x ∉ Ω → T x = 0) →
      (∀ x, T x ≤ M) → Integrable T → 0 < u → NoEigenAt W u →
      u ^ 2 * ‖resolvent W u‖ ≤ C →
      (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
        |resolventKernel W u p.1 p.2| ≤ C * freeKernel u (p.1 - p.2)) →
      (∫ x, T x) + M / u ^ 2 ≤ δ →
      NoEigenAt (W + T) u ∧
      (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
        |resolventKernel (W + T) u p.1 p.2 - resolventKernel W u p.1 p.2| ≤
          C' * ((∫ x, T x) + M / u ^ 2) * freeKernel u (p.1 - p.2)) ∧
      ((∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
          0 ≤ resolventKernel W u p.1 p.2) →
        ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
          resolventKernel W u p.1 p.2 ≤ resolventKernel (W + T) u p.1 p.2) :=
  resolventKernel_add_le_proof hγ hC
    (fun V u hV hVm hV0 hu hgap => resolvent_spec hγ hV hVm hV0 hu hgap)
    (fun V u hV hV1 hVm hV0 hu hgap => kernelOp_resolventKernel hγ hV hV1 hVm hV0 hu hgap)

set_option maxHeartbeats 1000000 in
/-- (bathgram): a small bounded addition `T ≥ 0`, `T ≤ M`, `M / u² ≤ δ`, changes `u R_u √Y` by at
most `C' u⁻² M ‖u R_u^W √Y‖` (stated on the domain `√Y g ∈ L²`, with `K` any bound for
`‖u R_u^W √Y‖` there). The constants `δ, C'` depend only on `C ≥ u² ‖R_u^W‖`. -/
theorem norm_resolvent_add_sub_le (hγ : 0 < γ) {C : ℝ} (hC : 0 < C) :
    ∃ δ > 0, ∃ C' > 0, ∀ (W T Y : Plane → ℝ) (u M K : ℝ),
      MemLp W (ENNReal.ofReal (1 + γ)) → Measurable W → (∀ x, 0 ≤ W x) →
      MemLp T (ENNReal.ofReal (1 + γ)) → Measurable T → (∀ x, 0 ≤ T x) → (∀ x, T x ≤ M) →
      0 < u → NoEigenAt W u → u ^ 2 * ‖resolvent W u‖ ≤ C → M / u ^ 2 ≤ δ →
      (∀ (g : L2) (hg : MemLp (fun x => Real.sqrt (Y x) * g x) 2),
        ‖u • resolvent W u (hg.toLp _)‖ ≤ K * ‖g‖) →
      NoEigenAt (W + T) u ∧
        ∀ (g : L2) (hg : MemLp (fun x => Real.sqrt (Y x) * g x) 2),
          ‖u • (resolvent (W + T) u - resolvent W u) (hg.toLp _)‖ ≤ C' * (M / u ^ 2) * K * ‖g‖ := by
  refine ⟨1 / (2 * C), by positivity, 2 * C, by positivity,
    fun W T Y u M K hW hWm hW0 hT hTm hT0 hTM hu hgap hRC hδ hK => ?_⟩
  have hM0 : 0 ≤ M := (hT0 0).trans (hTM 0)
  have hTb : ∀ x, |T x| ≤ M := fun x => by rw [abs_of_nonneg (hT0 x)]; exact hTM x
  have hspec := resolvent_spec hγ hW hWm hW0 hu hgap
  have hu2 : 0 < u ^ 2 := by positivity
  have hR : ‖resolvent W u‖ ≤ C / u ^ 2 := by
    rw [le_div_iff₀ hu2, mul_comm]; exact hRC
  have hMo := norm_mulL2_le hTm hTb hM0
  have hMR : ‖mulL2 T hTm hTb ∘L resolvent W u‖ ≤ 1 / 2 :=
    calc ‖mulL2 T hTm hTb ∘L resolvent W u‖ ≤ ‖mulL2 T hTm hTb‖ * ‖resolvent W u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (C / u ^ 2) := mul_le_mul hMo hR (norm_nonneg _) hM0
      _ = C * (M / u ^ 2) := by ring
      _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hδ hC.le
      _ = 1 / 2 := by field_simp
  have hsmall : ‖mulL2 T hTm hTb ∘L resolvent W u‖ < 1 := by linarith
  obtain ⟨hsolve, heq⟩ := resolvent_add_eq hγ hW hWm hspec hTm hT hTb hsmall
  refine ⟨noEigenAt_of_solvesWeak hγ (hWm.add hTm) (fun x => add_nonneg (hW0 x) (hT0 x))
    (hW.add hT) hu hsolve, fun g hg => ?_⟩
  set R := resolvent W u
  set Mo := mulL2 T hTm hTb
  set Z := Ring.inverse (1 - Mo ∘L R)
  have hunit : IsUnit (1 - Mo ∘L R) := (Units.oneSub (Mo ∘L R) hsmall).isUnit
  have hZX : Z * (1 - Mo ∘L R) = 1 := Ring.inverse_mul_cancel _ hunit
  have hZ1 : Z = 1 + Z * (Mo ∘L R) := by
    rw [mul_sub, mul_one] at hZX
    rw [← hZX]; abel
  have hZn : ‖Z‖ ≤ 2 := by
    have h1 : ‖Z‖ ≤ 1 + ‖Z‖ * (1 / 2) :=
      calc ‖Z‖ = ‖1 + Z * (Mo ∘L R)‖ := by rw [← hZ1]
        _ ≤ ‖(1 : L2 →L[ℝ] L2)‖ + ‖Z‖ * ‖Mo ∘L R‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ 1 + ‖Z‖ * (1 / 2) :=
          add_le_add ContinuousLinearMap.norm_id_le
            (mul_le_mul_of_nonneg_left hMR (norm_nonneg _))
    linarith
  set h : L2 := hg.toLp _
  have hZh : Z h = h + Z (Mo (R h)) := by
    nth_rewrite 1 [hZ1]; rfl
  have hdiff : (resolvent (W + T) u - R) h = R (Z (Mo (R h))) := by
    rw [ContinuousLinearMap.sub_apply, heq, ContinuousLinearMap.comp_apply, hZh, map_add,
      add_sub_cancel_left]
  have hKg := hK g hg
  rw [hdiff, ← map_smul, ← map_smul, ← map_smul]
  calc ‖R (Z (Mo (u • R h)))‖ ≤ ‖R‖ * (‖Z‖ * (‖Mo‖ * ‖u • R h‖)) :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Z.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (Mo.le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ C / u ^ 2 * (2 * (M * (K * ‖g‖))) := by
        gcongr
    _ = 2 * C * (M / u ^ 2) * K * ‖g‖ := by ring

/-- The continued matrix elements are analytic on the disc of convergence. -/
theorem stripEntry_differentiableOn (R L Rr : L2 →L[ℝ] L2) (s₀ : ℝ) (f g : L2) {r : ℝ}
    (hr : ‖R‖ * r < 1) :
    DifferentiableOn ℂ (stripEntry R L Rr s₀ f g) (Metric.ball (s₀ : ℂ) r) :=
  stripEntry_differentiableOn_proof R L Rr s₀ f g hr

theorem norm_stripEntry_le (R L Rr : L2 →L[ℝ] L2) (s₀ : ℝ) (f g : L2) {s : ℂ}
    (hs : ‖R‖ * ‖s - s₀‖ < 1) :
    ‖stripEntry R L Rr s₀ f g s‖ ≤ ‖f‖ * ‖L‖ * ‖Rr‖ * ‖g‖ / (1 - ‖R‖ * ‖s - s₀‖) :=
  norm_stripEntry_le_proof R L Rr s₀ f g hs

/-- On the real axis the continuation is the resolvent: for `|v² - u²| ‖R_u‖ < 1`,
`⟪f, L R_v Rr g⟫ = ∑ₙ (-(v² - u²))ⁿ ⟪f, L R_uⁿ (R_u Rr) g⟫`. -/
theorem stripEntry_resolvent (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) {v : ℝ}
    (hv : 0 < v) (huv : ‖resolvent W u‖ * |v ^ 2 - u ^ 2| < 1) (L Rr : L2 →L[ℝ] L2) (f g : L2) :
    NoEigenAt W v ∧
      stripEntry (resolvent W u) L (resolvent W u ∘L Rr) (u ^ 2) f g ((v ^ 2 : ℝ) : ℂ) =
        ((⟪f, (L ∘L resolvent W v ∘L Rr) g⟫_ℝ : ℝ) : ℂ) :=
  stripEntry_resolvent_proof hγ hW hWm hW0 (resolvent_spec hγ hW hWm hW0 hu hgap) hv huv L Rr f g

end LTFixedRank
