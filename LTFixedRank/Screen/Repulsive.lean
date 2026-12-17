import LTFixedRank.Screen.Joining
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# The repulsive comparison kernel

Paper, Section 3.2, "To determine the sign in `(rep1)`". For a repulsive potential
`U₊ = 2π Σ_i λ_i 𝟙_{B(x_i, A_i)} / |B(x_i, A_i)|` (uniform probability densities on discs),
`Φ₊ = 2π Γ_1^{-U₊}` (the kernel of `(-Δ + 1 + U₊)⁻¹`) satisfies `e^{-C₀} Φ ≤ Φ₊ ≤ Φ` as soon as
`∫ Φ(x,z) U₊(z) Φ(z,y) dz ≤ 2π C₀ Φ(x,y)` (the three-point condition, from `(3g)`).

The paper uses the Brownian-bridge Feynman–Kac formula and Jensen's inequality. Here the proof is
by a Neumann series with nonnegative kernels: for `U ≤ δ M`, `δ < 1`, write
`-Δ + 1 + U = (-Δ + 1 + M) - (M - U)`, so `Γ_1^{-U} = Σ_n G_a ((M - U) G_a)ⁿ` with `a² = 1 + M`
(`resolventKernel_neg_ae_eq`), while the same series with weight `M` is the free kernel `G_1`.

* Upper bound: termwise monotonicity in the weight (`M - U ≤ M`).
* Lower bound: the `n`-th term is a path integral over `(ℝ²)ⁿ` of `M^n Π_j (1 - U(z_j)/M)`
  against the free path density; the tangent-line form of Jensen's inequality
  (`jensen_series`) and the resummation of the additive functional `Σ_j U(z_j)` into
  `∫ G_1(x-z) U(z) G_1(z-y) dz ≤ C₀ G_1(x-y)` give `Γ_1^{-U} ≥ e^{-C₀/(1-δ)} G_1`; let `δ → 0`.

`repulsive_comparison_of_bdd` holds for every bounded measurable `U ≥ 0` with `-U` form-bounded;
`repulsive_comparison` is the disc-potential case.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- `2π Σ_i λ_i · (uniform probability density on B(x_i, A_i))`. -/
def discPotential {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ) : Plane → ℝ :=
  fun z => 2 * Real.pi * ∑ i, lam i * (closedBall (x₀ i) (A i)).indicator
    (fun _ => (volume (closedBall (x₀ i) (A i))).toReal⁻¹) z

namespace Repulsive

theorem freeKernel_one (x : Plane) : freeKernel 1 x = (2 * Real.pi)⁻¹ * besselK0 ‖x‖ := by
  simp [freeKernel]

theorem gK_one (x y : Plane) :
    gK 1 x y = ENNReal.ofReal ((2 * Real.pi)⁻¹ * besselK0 ‖x - y‖) := by
  simp [gK, freeKernel_one]

/-- A property a.e. on the plane squared holds, for a.e. second variable, for a.e. first one. -/
theorem ae_ae_swap_of_ae_prod {P : Plane → Plane → Prop}
    (h : ∀ᵐ p ∂(volume.prod volume), P p.1 p.2) : ∀ᵐ y, ∀ᵐ z, P z y := by
  have h' : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), P q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- `comp` is monotone a.e. in both kernels, for a.e. inequalities on the plane squared. -/
theorem comp_ae_mono {A A' B B' : Plane → Plane → ℝ≥0∞} {w : Plane → ℝ≥0∞}
    (h1 : ∀ᵐ p ∂(volume.prod volume), A p.1 p.2 ≤ A' p.1 p.2)
    (h2 : ∀ᵐ p ∂(volume.prod volume), B p.1 p.2 ≤ B' p.1 p.2) :
    ∀ᵐ p ∂(volume.prod volume), comp volume A w B p.1 p.2 ≤ comp volume A' w B' p.1 p.2 := by
  have e1 : ∀ᵐ x, ∀ᵐ z, A x z ≤ A' x z := Measure.ae_ae_of_ae_prod h1
  have e2 : ∀ᵐ y, ∀ᵐ z, B z y ≤ B' z y := ae_ae_swap_of_ae_prod h2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae e1,
    Measure.quasiMeasurePreserving_snd.ae e2] with p hp1 hp2
  refine lintegral_mono_ae ?_
  filter_upwards [hp1, hp2] with z h h'
  exact mul_le_mul' (mul_le_mul' h le_rfl) h'

/-- `comp` is unchanged a.e. when both kernels are changed on null sets of the plane squared. -/
theorem comp_ae_congr {A A' B B' : Plane → Plane → ℝ≥0∞} {w : Plane → ℝ≥0∞}
    (h1 : ∀ᵐ p ∂(volume.prod volume), A p.1 p.2 = A' p.1 p.2)
    (h2 : ∀ᵐ p ∂(volume.prod volume), B p.1 p.2 = B' p.1 p.2) :
    ∀ᵐ p ∂(volume.prod volume), comp volume A w B p.1 p.2 = comp volume A' w B' p.1 p.2 := by
  filter_upwards [comp_ae_mono (w := w) (h1.mono fun p hp => hp.le) (h2.mono fun p hp => hp.le),
    comp_ae_mono (w := w) (h1.mono fun p hp => hp.ge) (h2.mono fun p hp => hp.ge)] with p h h'
  exact le_antisymm h h'

theorem formBounded_neg_zero : FormBounded (-(0 : Plane → ℝ)) := by
  rw [neg_zero]
  exact formBounded_of_memLp one_pos measurable_zero MemLp.zero

/-- The free Neumann series with constant weight `M` is the free kernel `G_1`. -/
theorem kerS_const_ae_eq {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ p ∂(volume.prod volume),
      kerS (Real.sqrt (1 + M)) (fun _ => M) p.1 p.2 = gK 1 p.1 p.2 := by
  have h := resolventKernel_neg_ae_eq (U := 0) measurable_zero (fun _ => le_rfl)
    (fun _ => hM) formBounded_neg_zero
  have hz := resolventKernel_zero one_pos
  rw [neg_zero] at h
  have hfun : (fun z => M - (0 : Plane → ℝ) z) = fun _ => M := by funext z; simp
  rw [hfun] at h
  have ha : 0 < Real.sqrt (1 + M) := Real.sqrt_pos.2 (by linarith)
  have hMa : M < Real.sqrt (1 + M) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
  filter_upwards [h, hz, kerS_lt_top_ae_prod ha hM hMa measurable_const (fun _ => le_rfl)]
    with p h1 h2 h3
  simp only [Function.uncurry] at h1
  have : kerR (Real.sqrt (1 + M)) (fun _ => M) p.1 p.2 = freeKernel 1 (p.1 - p.2) := by
    rw [← h1]; exact h2
  rw [kerR] at this
  rw [gK, ← this, ENNReal.ofReal_toReal h3.ne]

variable {U : Plane → ℝ} (hUm : Measurable U) (hU0 : ∀ z, 0 ≤ U z)
variable {M δ : ℝ} (hUM : ∀ z, U z ≤ M) (hFB : FormBounded (-U))
include hUm hU0 hUM hFB

/-- The upper bound `Φ₊ ≤ Φ`. -/
theorem upper_bound :
    ∀ᵐ p ∂(volume.prod volume),
      2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ≤ besselK0 ‖p.1 - p.2‖ := by
  obtain ⟨hM, ha, -, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  filter_upwards [resolventKernel_neg_ae_eq hUm hU0 hUM hFB, kerS_const_ae_eq hM,
    kerS_lt_top_ae_prod ha hM hMa measurable_const (fun _ => le_rfl)] with p h1 h2 h3
  simp only [Function.uncurry] at h1
  rw [h1, kerR]
  have hmono : kerS (Real.sqrt (1 + M)) (fun z => M - U z) p.1 p.2 ≤
      kerS (Real.sqrt (1 + M)) (fun _ => M) p.1 p.2 :=
    series_mono (fun z => ENNReal.ofReal_le_ofReal (hvM z)) p.1 p.2
  have h4 := ENNReal.toReal_mono h3.ne hmono
  rw [h2, gK_one, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (besselK0_nonneg _))] at h4
  have h2π : 0 < 2 * Real.pi := by positivity
  calc 2 * Real.pi * (kerS (Real.sqrt (1 + M)) (fun z => M - U z) p.1 p.2).toReal
      ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * besselK0 ‖p.1 - p.2‖) :=
        mul_le_mul_of_nonneg_left h4 h2π.le
    _ = besselK0 ‖p.1 - p.2‖ := by field_simp

omit hFB in
/-- The lower bound `S_{M-U} ≥ e^{-C₀/(1-δ)} G_1` for the Neumann series, `U ≤ δ M`, `δ < 1`. -/
theorem kerS_lower_of_le (hMpos : 0 < M) (hδ1 : δ < 1)
    (hUδ : ∀ z, U z ≤ δ * M) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y → ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖)) :
    ∀ᵐ p ∂(volume.prod volume),
      ENNReal.ofReal (Real.exp (-(C₀ / (1 - δ))) * ((2 * Real.pi)⁻¹ * besselK0 ‖p.1 - p.2‖)) ≤
        kerS (Real.sqrt (1 + M)) (fun z => M - U z) p.1 p.2 := by
  obtain ⟨hM, ha, -, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  set a := Real.sqrt (1 + M)
  set C' := C₀ / (1 - δ)
  have h1δ : 0 < 1 - δ := by linarith
  have hC' : 0 ≤ C' := div_nonneg hC₀ h1δ.le
  set SM := kerS a (fun _ => M)
  set Sv := kerS a (fun z => M - U z)
  have hSMm : Measurable (Function.uncurry SM) := measurable_kerS a measurable_const
  -- the logarithmic weight `ℓ = -log(1 - U/M)`
  set ℓ : Plane → ℝ := fun z => -Real.log (1 - U z / M)
  have hpos : ∀ z, 0 < 1 - U z / M := fun z => by
    have : U z / M ≤ δ := by rw [div_le_iff₀ hMpos]; exact hUδ z
    linarith
  have hℓm : Measurable ℓ := ((measurable_const.sub (hUm.div_const M)).log).neg
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z => by
    have : U z / M ≥ 0 := div_nonneg (hU0 z) hMpos.le
    simp only [ℓ, neg_nonneg]
    exact Real.log_nonpos (hpos z).le (by linarith)
  have hvℓ : ∀ z, wE (fun z => M - U z) z = ENNReal.ofReal (M * Real.exp (-ℓ z)) := by
    intro z
    simp only [wE, ℓ, neg_neg, Real.exp_log (hpos z)]
    congr 1; field_simp
  have hMℓ : ∀ z, ENNReal.ofReal M * ENNReal.ofReal (ℓ z) ≤
      ENNReal.ofReal (1 - δ)⁻¹ * wE U z := by
    intro z
    rw [wE, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (inv_nonneg.2 h1δ.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.one_sub_inv_le_log_of_pos (hpos z)
    have hs : U z / M ≤ δ := by rw [div_le_iff₀ hMpos]; exact hUδ z
    have hq : M * ℓ z ≤ U z / (1 - U z / M) := by
      set t := 1 - U z / M with ht_def
      have ht := hpos z
      have hMt : M * (1 - t) = U z := by simp only [t]; field_simp; ring
      have h1 : M * -Real.log t ≤ M * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left (by linarith) hM
      have h2 : M * (t⁻¹ - 1) = U z / t := by
        rw [← hMt, div_eq_mul_inv, mul_assoc, sub_mul, one_mul, mul_inv_cancel₀ ht.ne']
      simp only [ℓ]
      rw [← ht_def]
      linarith
    calc M * ℓ z ≤ U z / (1 - U z / M) := hq
      _ ≤ U z / (1 - δ) := div_le_div_of_nonneg_left (hU0 z) h1δ (by linarith)
      _ = (1 - δ)⁻¹ * U z := by rw [div_eq_inv_mul]
  -- the three-point bound for the free kernel
  have hGUG : ∀ x y, x ≠ y → comp volume (gK 1) (wE U) (gK 1) x y ≤
      ENNReal.ofReal C₀ * gK 1 x y := by
    intro x y hxy
    have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    have hpt : ∀ z, gK 1 x z * wE U z * gK 1 z y = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) := by
      intro z
      rw [gK_one, gK_one, wE, ← ENNReal.ofReal_mul (mul_nonneg hc (besselK0_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc (besselK0_nonneg _)) (hU0 z)),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    simp only [comp, hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (h3G x y hxy)).trans_eq ?_
    rw [gK_one, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC₀]
    congr 1
    field_simp
  have hdiag : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ≠ p.2 := by
    have hm : MeasurableSet {p : Plane × Plane | p.1 ≠ p.2} := measurableSet_diagonal.compl
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (ae_of_all _ fun x => ?_)
    have h0 : (volume : Measure Plane) ({x} : Set Plane) = 0 := measure_singleton x
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    exact fun h => hy (Set.mem_singleton_iff.2 h.symm)
  have hcompM : ∀ᵐ p ∂(volume.prod volume),
      comp volume SM (wE U) SM p.1 p.2 = comp volume (gK 1) (wE U) (gK 1) p.1 p.2 :=
    comp_ae_congr (kerS_const_ae_eq hM) (kerS_const_ae_eq hM)
  filter_upwards [kerS_const_ae_eq hM, hcompM, hdiag] with p hSM hcomp hne
  set x := p.1
  set y := p.2
  set G : ℝ := (2 * Real.pi)⁻¹ * besselK0 ‖x - y‖
  have hG0 : 0 ≤ G := mul_nonneg (by positivity) (besselK0_nonneg _)
  have hSMG : SM x y = ENNReal.ofReal G := hSM.trans (gK_one x y)
  -- Jensen on paths with `m = -C'`
  have hJ := jensen_series (μ := volume) (g := gK a) (measurable_gK a) hM hℓm hℓ0 hvℓ
    (measurable_wE hv) (m := -C') (by linarith) x y
  have hweight : comp volume (series volume (gK a) fun _ => ENNReal.ofReal M)
      (fun z => ENNReal.ofReal M * ENNReal.ofReal (ℓ z))
      (series volume (gK a) fun _ => ENNReal.ofReal M) x y ≤
      ENNReal.ofReal (1 - δ)⁻¹ * (ENNReal.ofReal C₀ * ENNReal.ofReal G) := by
    have e1 : comp volume (series volume (gK a) fun _ => ENNReal.ofReal M)
        (fun z => ENNReal.ofReal M * ENNReal.ofReal (ℓ z))
        (series volume (gK a) fun _ => ENNReal.ofReal M) x y ≤
        comp volume SM (fun z => ENNReal.ofReal (1 - δ)⁻¹ * wE U z) SM x y :=
      comp_mono le_rfl hMℓ le_rfl x y
    refine e1.trans ?_
    have e2 : comp volume SM (fun z => ENNReal.ofReal (1 - δ)⁻¹ * wE U z) SM x y =
        ENNReal.ofReal (1 - δ)⁻¹ * comp volume SM (wE U) SM x y := by
      simp only [comp]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun z => by ring
    rw [e2, hcomp]
    refine mul_le_mul' le_rfl ((hGUG x y hne).trans_eq ?_)
    rw [gK_one]
  have hJ' : ENNReal.ofReal (Real.exp (-C') * (1 - -C')) * ENNReal.ofReal G ≤
      Sv x y + ENNReal.ofReal (Real.exp (-C')) *
        (ENNReal.ofReal (1 - δ)⁻¹ * (ENNReal.ofReal C₀ * ENNReal.ofReal G)) := by
    have : series volume (gK a) (fun _ => ENNReal.ofReal M) x y = ENNReal.ofReal G := hSMG
    calc ENNReal.ofReal (Real.exp (-C') * (1 - -C')) * ENNReal.ofReal G
        = ENNReal.ofReal (Real.exp (-C') * (1 - -C')) *
            series volume (gK a) (fun _ => ENNReal.ofReal M) x y := by rw [this]
      _ ≤ _ := hJ.trans (add_le_add le_rfl (mul_le_mul' le_rfl hweight))
  have hR : ENNReal.ofReal (Real.exp (-C')) *
      (ENNReal.ofReal (1 - δ)⁻¹ * (ENNReal.ofReal C₀ * ENNReal.ofReal G)) =
      ENNReal.ofReal (Real.exp (-C') * C' * G) := by
    rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (inv_nonneg.2 h1δ.le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    simp only [C']
    field_simp
  rw [hR, ← ENNReal.ofReal_mul (by nlinarith [Real.exp_pos (-C')])] at hJ'
  have hsub := tsub_le_iff_right.2 hJ'
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC') hG0)] at hsub
  have hval : Real.exp (-C') * (1 - -C') * G - Real.exp (-C') * C' * G = Real.exp (-C') * G := by
    ring
  rw [hval] at hsub
  exact hsub

/-- The lower bound `Φ₊ ≥ e^{-C₀/(1-δ)} Φ` for `U ≤ δ M`, `δ < 1`. -/
theorem lower_bound_of_le (hMpos : 0 < M) (hδ1 : δ < 1)
    (hUδ : ∀ z, U z ≤ δ * M) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y → ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖)) :
    ∀ᵐ p ∂(volume.prod volume),
      Real.exp (-(C₀ / (1 - δ))) * besselK0 ‖p.1 - p.2‖ ≤
        2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 := by
  obtain ⟨hM, ha, -, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  filter_upwards [kerS_lower_of_le hUm hU0 hUM hMpos hδ1 hUδ hC₀ h3G,
    resolventKernel_neg_ae_eq hUm hU0 hUM hFB,
    kerS_lt_top_ae_prod ha hM hMa hv hvM] with p hsub hΓ hSv
  simp only [Function.uncurry] at hΓ
  have hfin := (ENNReal.ofReal_le_iff_le_toReal hSv.ne).1 hsub
  rw [hΓ, kerR]
  have h2π : 0 < 2 * Real.pi := by positivity
  calc Real.exp (-(C₀ / (1 - δ))) * besselK0 ‖p.1 - p.2‖ =
        2 * Real.pi * (Real.exp (-(C₀ / (1 - δ))) * ((2 * Real.pi)⁻¹ * besselK0 ‖p.1 - p.2‖)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin h2π.le

omit hUm hUM hFB in
/-- The free three-point integral: `G_1 ∘_U G_1 = (2π)⁻² ∫ K₀ U K₀`. -/
theorem comp_gK_one (x y : Plane) :
    comp volume (gK 1) (wE U) (gK 1) x y = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
      ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) := by
  have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hpt : ∀ z, gK 1 x z * wE U z * gK 1 z y = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
      ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) := by
    intro z
    rw [gK_one, gK_one, wE, ← ENNReal.ofReal_mul (mul_nonneg hc (besselK0_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc (besselK0_nonneg _)) (hU0 z)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  simp only [comp, hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The real three-point integral `D(x,y) = (2π)⁻¹ ∫ K₀(|x-z|) U(z) K₀(|z-y|) dz`. -/
def threePoint (U : Plane → ℝ) (x y : Plane) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖)).toReal

/-- The resolvent identity bounds `e^{-C₀/(1-δ)} D ≤ Φ - Φ₊ ≤ D`, for `U ≤ δ M`, `δ < 1`. -/
theorem difference_bounds_of_le (hMpos : 0 < M) (hδ1 : δ < 1)
    (hUδ : ∀ z, U z ≤ δ * M) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y → ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖)) :
    ∀ᵐ p ∂(volume.prod volume),
      Real.exp (-(C₀ / (1 - δ))) * threePoint U p.1 p.2 ≤
        besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ∧
      besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ≤
        threePoint U p.1 p.2 := by
  obtain ⟨hM, ha, -, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  set a := Real.sqrt (1 + M)
  set C' := C₀ / (1 - δ)
  set SM := kerS a (fun _ => M)
  set Sv := kerS a (fun z => M - U z)
  have hSMm : Measurable (Function.uncurry SM) := measurable_kerS a measurable_const
  have hSvm : Measurable (Function.uncurry Sv) := measurable_kerS a hv
  have hid : ∀ x y, SM x y = Sv x y + comp volume SM (wE U) Sv x y := by
    intro x y
    refine series_resolvent_identity (measurable_gK a) (measurable_wE hv) (measurable_wE hUm)
      ?_ x y
    ext z
    simp only [wE, Pi.add_apply]
    rw [← ENNReal.ofReal_add (hv0 z) (hU0 z)]
    congr 1; ring
  have hfree := kerS_const_ae_eq (M := M) hM
  have hSvle : ∀ᵐ p ∂(volume.prod volume), Sv p.1 p.2 ≤ gK 1 p.1 p.2 := by
    filter_upwards [hfree] with p hp
    rw [← hp]
    exact series_mono (fun z => ENNReal.ofReal_le_ofReal (hvM z)) p.1 p.2
  have hSvge : ∀ᵐ p ∂(volume.prod volume),
      ENNReal.ofReal (Real.exp (-C')) * gK 1 p.1 p.2 ≤ Sv p.1 p.2 := by
    filter_upwards [kerS_lower_of_le hUm hU0 hUM hMpos hδ1 hUδ hC₀ h3G] with p hp
    rw [gK_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact hp
  have hup := comp_ae_mono (w := wE U) (hfree.mono fun p hp => hp.le) hSvle
  have hlow := comp_ae_mono (w := wE U)
    (B := fun x y => ENNReal.ofReal (Real.exp (-C')) * gK 1 x y)
    (hfree.mono fun p hp => hp.ge) hSvge
  have hdiag : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ≠ p.2 := by
    have hm : MeasurableSet {p : Plane × Plane | p.1 ≠ p.2} := measurableSet_diagonal.compl
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (ae_of_all _ fun x => ?_)
    have h0 : (volume : Measure Plane) ({x} : Set Plane) = 0 := measure_singleton x
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    exact fun h => hy (Set.mem_singleton_iff.2 h.symm)
  filter_upwards [hup, hlow, hfree, resolventKernel_neg_ae_eq hUm hU0 hUM hFB, hdiag]
    with p hp1 hp2 hp3 hΓ hne
  simp only [Function.uncurry] at hΓ
  set x := p.1
  set y := p.2
  set L := ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖)
  have hLfin : L ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h3G x y hne)
  have hE : comp volume (gK 1) (wE U) (gK 1) x y = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * L :=
    comp_gK_one hU0 x y
  have hE' : comp volume (gK 1) (wE U) (fun x y => ENNReal.ofReal (Real.exp (-C')) * gK 1 x y)
      x y = ENNReal.ofReal (Real.exp (-C')) * (ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * L) := by
    rw [← hE]
    simp only [comp]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z => by ring
  rw [hE] at hp1
  rw [hE'] at hp2
  set Dc := comp volume SM (wE U) Sv x y
  have hDfin : Dc ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfin) hp1
  have hSvfin : Sv x y ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := SM x y) ?_ (le_self_add.trans (hid x y).symm.le)
    rw [show SM x y = gK 1 x y from hp3]; exact ENNReal.ofReal_ne_top
  have hG : (SM x y).toReal = (2 * Real.pi)⁻¹ * besselK0 ‖x - y‖ := by
    rw [show SM x y = gK 1 x y from hp3, gK_one, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (besselK0_nonneg _))]
  have hdiff : (2 * Real.pi)⁻¹ * besselK0 ‖x - y‖ - resolventKernel (-U) 1 x y = Dc.toReal := by
    rw [← hG, hΓ, kerR, hid x y, ENNReal.toReal_add hSvfin hDfin]
    ring
  have hup' : Dc.toReal ≤ (2 * Real.pi)⁻¹ ^ 2 * L.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfin) hp1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at this
  have hlow' : Real.exp (-C') * ((2 * Real.pi)⁻¹ ^ 2 * L.toReal) ≤ Dc.toReal := by
    have := ENNReal.toReal_mono hDfin hp2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (sq_nonneg _)] at this
  have h2π : 0 < 2 * Real.pi := by positivity
  have hkey : besselK0 ‖x - y‖ - 2 * Real.pi * resolventKernel (-U) 1 x y =
      2 * Real.pi * Dc.toReal := by
    rw [← hdiff]; field_simp
  have hT : threePoint U x y = 2 * Real.pi * ((2 * Real.pi)⁻¹ ^ 2 * L.toReal) := by
    simp only [threePoint, L]; field_simp
  rw [hkey, hT]
  constructor
  · calc Real.exp (-C') * (2 * Real.pi * ((2 * Real.pi)⁻¹ ^ 2 * L.toReal))
        = 2 * Real.pi * (Real.exp (-C') * ((2 * Real.pi)⁻¹ ^ 2 * L.toReal)) := by ring
      _ ≤ 2 * Real.pi * Dc.toReal := mul_le_mul_of_nonneg_left hlow' h2π.le
  · exact mul_le_mul_of_nonneg_left hup' h2π.le

end Repulsive

open Repulsive in
/-- The repulsive comparison `e^{-C₀} Φ ≤ Φ₊ ≤ Φ` for a bounded measurable `U ≥ 0` with `-U`
form-bounded, under the three-point condition `∫ Φ(x,z) U(z) Φ(z,y) dz ≤ 2π C₀ Φ(x,y)`
(`x ≠ y`), where `Φ(x,y) = K₀(|x - y|)` and `Φ₊ = 2π Γ_1^{-U}`. -/
theorem repulsive_comparison_of_bdd {U : Plane → ℝ} (hUm : Measurable U) (hU0 : ∀ z, 0 ≤ U z)
    {B : ℝ} (hUB : ∀ z, U z ≤ B) (hFB : FormBounded (-U)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y → ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖)) :
    ∀ᵐ p ∂(volume.prod volume),
      Real.exp (-C₀) * besselK0 ‖p.1 - p.2‖ ≤ 2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ∧
      2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ≤ besselK0 ‖p.1 - p.2‖ := by
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  have hUB' : ∀ z, U z ≤ B' := fun z => (hUB z).trans ((le_max_left _ _).trans (by linarith))
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by positivity
  have hδ1 : ∀ n, δ n < 1 := fun n => by
    simp only [δ]; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set Mn : ℕ → ℝ := fun n => B' * ((n : ℝ) + 2)
  have hMn : ∀ n, 0 < Mn n := fun n => by positivity
  have hδM : ∀ n z, U z ≤ δ n * Mn n := fun n z => by
    have : δ n * Mn n = B' := by simp only [δ, Mn]; field_simp
    rw [this]; exact hUB' z
  have hUMn : ∀ n z, U z ≤ Mn n := fun n z =>
    (hδM n z).trans (by nlinarith [hδ1 n, hMn n, hδ0 n])
  have hlow : ∀ n, ∀ᵐ p ∂(volume.prod volume),
      Real.exp (-(C₀ / (1 - δ n))) * besselK0 ‖p.1 - p.2‖ ≤
        2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 := fun n =>
    lower_bound_of_le hUm hU0 (hUMn n) hFB (hMn n) (hδ1 n) (hδM n) hC₀ h3G
  filter_upwards [ae_all_iff.2 hlow, upper_bound hUm hU0 hUB' hFB] with p hp hup
  refine ⟨?_, hup⟩
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    simp only [δ]; push_cast; ring_nf
  have hlim : Tendsto (fun n => Real.exp (-(C₀ / (1 - δ n))) * besselK0 ‖p.1 - p.2‖) atTop
      (𝓝 (Real.exp (-C₀) * besselK0 ‖p.1 - p.2‖)) := by
    have h1 : Tendsto (fun n => C₀ / (1 - δ n)) atTop (𝓝 (C₀ / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hδlim) (by norm_num)
    rw [sub_zero, div_one] at h1
    exact ((Real.continuous_exp.tendsto _).comp h1.neg).mul_const _
  exact le_of_tendsto' hlim hp

theorem discPotential_facts {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    Measurable (discPotential x₀ A lam) ∧ (∀ z, 0 ≤ discPotential x₀ A lam z) ∧
      (∀ z, discPotential x₀ A lam z ≤
        2 * Real.pi * ∑ i, lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) ∧
      MemLp (discPotential x₀ A lam) 2 := by
  have hc : ∀ i, 0 ≤ (volume (closedBall (x₀ i) (A i))).toReal⁻¹ := fun i =>
    inv_nonneg.2 ENNReal.toReal_nonneg
  unfold discPotential
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_const.indicator measurableSet_closedBall).const_mul _
  · intro z
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) ?_)
    exact Set.indicator_nonneg (fun _ _ => hc i) _
  · intro z
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (hlam i)
    by_cases hz : z ∈ closedBall (x₀ i) (A i)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]; exact hc i
  · refine MemLp.const_mul ?_ _
    refine memLp_finsetSum _ fun i _ => ?_
    refine MemLp.const_mul ?_ _
    have hfin : (volume : Measure Plane) (closedBall (x₀ i) (A i)) ≠ ∞ :=
      measure_closedBall_lt_top.ne
    exact memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _ (Or.inr hfin)

/-- `e^{-C₀} Φ ≤ Φ₊ ≤ Φ` for the disc-supported repulsive potential `U₊ = discPotential`, under
the three-point condition `∫ Φ(x,z) U₊(z) Φ(z,y) dz ≤ 2π C₀ Φ(x,y)` for `x ≠ y`. -/
theorem repulsive_comparison {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ)
    (_hA : ∀ i, 0 < A i) (hlam : ∀ i, 0 ≤ lam i) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y →
      ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * discPotential x₀ A lam z * besselK0 ‖z - y‖) ≤
        ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖)) :
    ∀ᵐ p ∂(volume.prod volume),
      Real.exp (-C₀) * besselK0 ‖p.1 - p.2‖ ≤
        2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 p.1 p.2 ∧
      2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 p.1 p.2 ≤ besselK0 ‖p.1 - p.2‖ := by
  obtain ⟨hUm, hU0, hUB, hUL⟩ := discPotential_facts x₀ A lam hlam
  have hFB : FormBounded (-discPotential x₀ A lam) := by
    refine formBounded_of_memLp one_pos hUm.neg ?_
    have : ENNReal.ofReal (1 + 1) = 2 := by norm_num
    rw [this]
    exact hUL.neg
  exact repulsive_comparison_of_bdd hUm hU0 hUB hFB hC₀ h3G

open Repulsive in
/-- `Φ - Φ₊ ≍ D` for a bounded measurable `U ≥ 0` with `-U` form-bounded, under the three-point
condition: `e^{-2C₀} D ≤ Φ - Φ₊ ≤ D` a.e., where `D(x,y) = (2π)⁻¹ ∫ K₀(|x-z|) U(z) K₀(|z-y|) dz`
(`threePoint`). This is the resolvent identity `Φ - Φ₊ = (2π)⁻¹ ∫ Φ(x,z) U(z) Φ₊(z,y) dz`
combined with `e^{-C₀} Φ ≤ Φ₊ ≤ Φ` inside the integral. -/
theorem repulsive_difference_of_bdd {U : Plane → ℝ} (hUm : Measurable U) (hU0 : ∀ z, 0 ≤ U z)
    {B : ℝ} (hUB : ∀ z, U z ≤ B) (hFB : FormBounded (-U)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y → ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖)) :
    ∀ᵐ p ∂(volume.prod volume),
      Real.exp (-(2 * C₀)) * threePoint U p.1 p.2 ≤
        besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ∧
      besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 ≤
        threePoint U p.1 p.2 := by
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  have hUB' : ∀ z, U z ≤ B' := fun z => (hUB z).trans ((le_max_left _ _).trans (by linarith))
  have hδM : ∀ z, U z ≤ (1 / 2 : ℝ) * (2 * B') := fun z => by linarith [hUB' z]
  have hUM : ∀ z, U z ≤ 2 * B' := fun z => by linarith [hUB' z]
  have h := difference_bounds_of_le hUm hU0 hUM hFB (by positivity) (by norm_num) hδM hC₀ h3G
  have hC : C₀ / (1 - 1 / 2) = 2 * C₀ := by ring
  rw [hC] at h
  exact h

open Repulsive in
/-- The resolvent identity for the repulsive kernel, a.e.:
`Φ(x,y) - Φ₊(x,y) = ∫ K₀(|x-z|) U(z) Γ_1^{-U}(z,y) dz`, i.e. `Φ - Φ₊ = (2π)⁻¹ ∫ Φ U Φ₊`
(`Φ₊ = 2π Γ_1^{-U}`), with the integral in `lintegral` form. -/
theorem repulsive_resolvent_identity {U : Plane → ℝ} (hUm : Measurable U) (hU0 : ∀ z, 0 ≤ U z)
    {B : ℝ} (hUB : ∀ z, U z ≤ B) (hFB : FormBounded (-U)) :
    ∀ᵐ p ∂(volume.prod volume),
      besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-U) 1 p.1 p.2 =
        (∫⁻ z, ENNReal.ofReal (besselK0 ‖p.1 - z‖ * U z * resolventKernel (-U) 1 z p.2)).toReal := by
  set M := max B 0 + 1
  have hUM : ∀ z, U z ≤ M := fun z => (hUB z).trans ((le_max_left _ _).trans (by linarith))
  obtain ⟨hM, ha, -, hMa, hv, hv0, hvM⟩ := shift_facts hUm hU0 hUM
  set a := Real.sqrt (1 + M)
  set SM := kerS a (fun _ => M)
  set Sv := kerS a (fun z => M - U z)
  set Γ := resolventKernel (-U) 1
  have hid : ∀ x y, SM x y = Sv x y + comp volume SM (wE U) Sv x y := by
    intro x y
    refine series_resolvent_identity (measurable_gK a) (measurable_wE hv) (measurable_wE hUm)
      ?_ x y
    ext z
    simp only [wE, Pi.add_apply]
    rw [← ENNReal.ofReal_add (hv0 z) (hU0 z)]
    congr 1; ring
  have hΓ := resolventKernel_neg_ae_eq hUm hU0 hUM hFB
  have hSvΓ : ∀ᵐ p ∂(volume.prod volume), Sv p.1 p.2 = ENNReal.ofReal (Γ p.1 p.2) := by
    filter_upwards [hΓ, kerS_lt_top_ae_prod ha hM hMa hv hvM] with p h1 h2
    simp only [Function.uncurry] at h1
    change Sv p.1 p.2 = ENNReal.ofReal (resolventKernel (-U) 1 p.1 p.2)
    rw [h1, kerR]
    exact (ENNReal.ofReal_toReal h2.ne).symm
  have hcomp := comp_ae_congr (w := wE U) (B := Sv) (B' := fun z y => ENNReal.ofReal (Γ z y))
    (kerS_const_ae_eq hM) hSvΓ
  filter_upwards [hcomp, kerS_const_ae_eq hM, hΓ] with p hp1 hp2 hp3
  simp only [Function.uncurry] at hp3
  set x := p.1
  set y := p.2
  have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hE : comp volume (gK 1) (wE U) (fun z y => ENNReal.ofReal (Γ z y)) x y =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * U z * Γ z y) := by
    simp only [comp]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [gK_one, wE, ← ENNReal.ofReal_mul (mul_nonneg hc (besselK0_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc (besselK0_nonneg _)) (hU0 z)),
      ← ENNReal.ofReal_mul hc]
    congr 1; ring
  have hSMfin : SM x y ≠ ∞ := by
    rw [show SM x y = gK 1 x y from hp2]; exact ENNReal.ofReal_ne_top
  have hDfin : comp volume SM (wE U) Sv x y ≠ ∞ :=
    ne_top_of_le_ne_top hSMfin (le_add_self.trans (hid x y).symm.le)
  have hSvfin : Sv x y ≠ ∞ := ne_top_of_le_ne_top hSMfin (le_self_add.trans (hid x y).symm.le)
  have hG : (SM x y).toReal = (2 * Real.pi)⁻¹ * besselK0 ‖x - y‖ := by
    rw [show SM x y = gK 1 x y from hp2, gK_one,
      ENNReal.toReal_ofReal (mul_nonneg hc (besselK0_nonneg _))]
  have hdiff : (2 * Real.pi)⁻¹ * besselK0 ‖x - y‖ - Γ x y =
      (comp volume SM (wE U) Sv x y).toReal := by
    rw [← hG, show Γ x y = kerR a (fun z => M - U z) x y from hp3, kerR, hid x y,
      ENNReal.toReal_add hSvfin hDfin]
    ring
  rw [hp1, hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hdiff
  have h2π : 0 < 2 * Real.pi := by positivity
  have : besselK0 ‖x - y‖ - 2 * Real.pi * Γ x y =
      2 * Real.pi * ((2 * Real.pi)⁻¹ * besselK0 ‖x - y‖ - Γ x y) := by field_simp
  rw [this, hdiff]
  field_simp

/-- The disc average `∫_{B(x_i, A_i)} K₀(|x-z|) K₀(|z-y|) dz` (unnormalized, in `ℝ≥0∞`). -/
def discInt {m : ℕ} (x₀ : Fin m → Plane) (A : Fin m → ℝ) (i : Fin m) (x y : Plane) : ℝ≥0∞ :=
  ∫⁻ z in closedBall (x₀ i) (A i), ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖)

theorem lintegral_discPotential {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (x y : Plane) :
    ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * discPotential x₀ A lam z * besselK0 ‖z - y‖) =
      ∑ i, ENNReal.ofReal (2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
        discInt x₀ A i x y := by
  have hc : ∀ i, 0 ≤ 2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹ :=
    fun i => mul_nonneg (mul_nonneg (by positivity) (hlam i)) (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hpt : ∀ z, ENNReal.ofReal (besselK0 ‖x - z‖ * discPotential x₀ A lam z *
      besselK0 ‖z - y‖) = ∑ i, ENNReal.ofReal (2 * Real.pi * lam i *
        (volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
        (closedBall (x₀ i) (A i)).indicator
          (fun z => ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖)) z := by
    intro z
    have hreal : besselK0 ‖x - z‖ * discPotential x₀ A lam z * besselK0 ‖z - y‖ =
        ∑ i, 2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹ *
          (closedBall (x₀ i) (A i)).indicator
            (fun z => besselK0 ‖x - z‖ * besselK0 ‖z - y‖) z := by
      simp only [discPotential, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hz : z ∈ closedBall (x₀ i) (A i)
      · simp only [Set.indicator_of_mem hz]; ring
      · simp only [Set.indicator_of_notMem hz]; ring
    rw [hreal, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i)
      (Set.indicator_nonneg (fun z _ => mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (hc i)]
    by_cases hz : z ∈ closedBall (x₀ i) (A i)
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  simp_rw [hpt]
  have hm : ∀ _i : Fin m, Measurable fun z => ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖) :=
    fun _ => ENNReal.measurable_ofReal.comp
      ((measurable_besselK0.comp (measurable_const.sub measurable_id).norm).mul
        (measurable_besselK0.comp (measurable_id.sub measurable_const).norm))
  rw [lintegral_finsetSum _ fun i _ => ((hm i).indicator measurableSet_closedBall).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ ((hm i).indicator measurableSet_closedBall),
    lintegral_indicator measurableSet_closedBall]
  rfl

open Repulsive in
/-- `Φ - Φ₊ ≍ Σ_i λ_i b_i(x) b_i(y)` on the exterior, for the disc-supported repulsive potential:
if on each disc `c₁ b_i(x) b_i(y) ≤ ⨍_{B_i} K₀(|x-z|) K₀(|z-y|) dz ≤ C₂ b_i(x) b_i(y)` for
`x, y ∈ Ω` (`b_i(x) = K₀(|x - x_i|)`; the lower bound from `K(d + A_i) ≥ c K(d)`, the upper
bound from `(diskavg)` and Cauchy–Schwarz), then a.e. on `Ω × Ω`
`e^{-2C₀} c₁ Σ_i λ_i b_i(x) b_i(y) ≤ Φ - Φ₊ ≤ C₂ Σ_i λ_i b_i(x) b_i(y)`. -/
theorem repulsive_difference {m : ℕ} (x₀ : Fin m → Plane) (A lam : Fin m → ℝ)
    (hA : ∀ i, 0 < A i) (hlam : ∀ i, 0 ≤ lam i) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (h3G : ∀ x y, x ≠ y →
      ∫⁻ z, ENNReal.ofReal (besselK0 ‖x - z‖ * discPotential x₀ A lam z * besselK0 ‖z - y‖) ≤
        ENNReal.ofReal (2 * Real.pi * C₀ * besselK0 ‖x - y‖))
    (Ω : Set Plane) {c₁ C₂ : ℝ} (hc₁ : 0 ≤ c₁) (hC₂ : 0 ≤ C₂)
    (hlow : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ENNReal.ofReal (c₁ * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖) *
        volume (closedBall (x₀ i) (A i)) ≤ discInt x₀ A i x y)
    (hup : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, discInt x₀ A i x y ≤
      ENNReal.ofReal (C₂ * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖) *
        volume (closedBall (x₀ i) (A i))) :
    ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      Real.exp (-(2 * C₀)) * c₁ *
          ∑ i, lam i * besselK0 ‖p.1 - x₀ i‖ * besselK0 ‖p.2 - x₀ i‖ ≤
        besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 p.1 p.2 ∧
      besselK0 ‖p.1 - p.2‖ - 2 * Real.pi * resolventKernel (-discPotential x₀ A lam) 1 p.1 p.2 ≤
        C₂ * ∑ i, lam i * besselK0 ‖p.1 - x₀ i‖ * besselK0 ‖p.2 - x₀ i‖ := by
  obtain ⟨hUm, hU0, hUB, hUL⟩ := discPotential_facts x₀ A lam hlam
  have hFB : FormBounded (-discPotential x₀ A lam) := by
    refine formBounded_of_memLp one_pos hUm.neg ?_
    have : ENNReal.ofReal (1 + 1) = 2 := by norm_num
    rw [this]
    exact hUL.neg
  have hvol : ∀ i, ENNReal.ofReal ((volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
      volume (closedBall (x₀ i) (A i)) = 1 := by
    intro i
    have h0 : volume (closedBall (x₀ i) (A i)) ≠ 0 := (measure_closedBall_pos _ _ (hA i)).ne'
    have ht : volume (closedBall (x₀ i) (A i)) ≠ ∞ := measure_closedBall_lt_top.ne
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht,
      ENNReal.inv_mul_cancel h0 ht]
  -- the three-point integral in terms of the pole sum
  have hS : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ c : ℝ, 0 ≤ c →
      ∑ i, ENNReal.ofReal (2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
        (ENNReal.ofReal (c * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖) *
          volume (closedBall (x₀ i) (A i))) =
      ENNReal.ofReal (2 * Real.pi * c *
        ∑ i, lam i * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖) := by
    intro x _ y _ c hc
    have hb : ∀ i, 0 ≤ lam i * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖ := fun i =>
      mul_nonneg (mul_nonneg (hlam i) (besselK0_nonneg _)) (besselK0_nonneg _)
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) hc) (hb i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha : 0 ≤ 2 * Real.pi * lam i := mul_nonneg (by positivity) (hlam i)
    calc ENNReal.ofReal (2 * Real.pi * lam i * (volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
          (ENNReal.ofReal (c * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖) *
            volume (closedBall (x₀ i) (A i)))
        = (ENNReal.ofReal ((volume (closedBall (x₀ i) (A i))).toReal⁻¹) *
            volume (closedBall (x₀ i) (A i))) * (ENNReal.ofReal (2 * Real.pi * lam i) *
              ENNReal.ofReal (c * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖)) := by
          rw [ENNReal.ofReal_mul ha]; ring
      _ = ENNReal.ofReal (2 * Real.pi * lam i *
            (c * besselK0 ‖x - x₀ i‖ * besselK0 ‖y - x₀ i‖)) := by
          rw [hvol i, one_mul, ← ENNReal.ofReal_mul ha]
      _ = _ := by congr 1; ring
  filter_upwards [repulsive_difference_of_bdd hUm hU0 hUB hFB hC₀ h3G] with p hp hx hy
  set S := ∑ i, lam i * besselK0 ‖p.1 - x₀ i‖ * besselK0 ‖p.2 - x₀ i‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hlam i) (besselK0_nonneg _)) (besselK0_nonneg _)
  have hL := lintegral_discPotential x₀ A lam hlam p.1 p.2
  have hLlow : ENNReal.ofReal (2 * Real.pi * c₁ * S) ≤
      ∫⁻ z, ENNReal.ofReal (besselK0 ‖p.1 - z‖ * discPotential x₀ A lam z * besselK0 ‖z - p.2‖) := by
    rw [hL, ← hS p.1 hx p.2 hy c₁ hc₁]
    exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hlow i p.1 hx p.2 hy)
  have hLup : ∫⁻ z, ENNReal.ofReal (besselK0 ‖p.1 - z‖ * discPotential x₀ A lam z *
      besselK0 ‖z - p.2‖) ≤ ENNReal.ofReal (2 * Real.pi * C₂ * S) := by
    rw [hL, ← hS p.1 hx p.2 hy C₂ hC₂]
    exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hup i p.1 hx p.2 hy)
  have h2π : 0 < 2 * Real.pi := by positivity
  have hTlow : c₁ * S ≤ threePoint (discPotential x₀ A lam) p.1 p.2 := by
    have := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLup)).1
      hLlow
    simp only [threePoint]
    rw [le_inv_mul_iff₀ h2π]
    linarith
  have hTup : threePoint (discPotential x₀ A lam) p.1 p.2 ≤ C₂ * S := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLup
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    simp only [threePoint]
    rw [inv_mul_le_iff₀ h2π]
    linarith
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, h2.trans hTup⟩
  calc Real.exp (-(2 * C₀)) * c₁ * S = Real.exp (-(2 * C₀)) * (c₁ * S) := by ring
    _ ≤ Real.exp (-(2 * C₀)) * threePoint (discPotential x₀ A lam) p.1 p.2 :=
        mul_le_mul_of_nonneg_left hTlow (Real.exp_pos _).le
    _ ≤ _ := h1

end LTFixedRank
