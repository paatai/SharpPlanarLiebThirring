import LTSmallExp.Variation.Chord
import LTSmallExp.Foundations.SourcePot
import LTFixedRank.Optimizer.Regularity.IntegralEq
import LTFixedRank.Spectral.Resolvent.Kernel

/-!
# The ground state and the inner gap (paper, lines 241–289)

Let `G_k(x) = (2π)⁻¹ K₀(k|x|)` and let `B_Z(k)` be the operator with kernel
`√Z(x) G_k(x - y) √Z(y)`.

* `exists_groundState` (line 246): for an admissible `Z` of pole `k₁(Z) = 1` there is a
  measurable `H > 0` with

      H(x) = ∫ G₁(x - z) Z(z) H(z) dz   for every x,

  `√Z H ∈ L²` and `Z H ∈ L^q` for some `q > 1`. Indeed `‖B_Z(1)‖ = 1` is attained at some
  `φ = √Z e ≠ 0`; the kernel is positive, so `|φ|` is again a fixed point, and
  `H = G₁ * (√Z |φ|)`.
* `abs_besselK0_mul_sub_sub_log_le` (lines 256–257): for `0 < k ≤ 1` and `t > 0`,

      |K₀(kt) - K₀(t) - log(1/k)| ≤ t,

  since `d/dx K₀(eˣ) = -P(eˣ)` with `1 - z ≤ P(z) ≤ 1`.
* `inner_gap` (lines 250–257): there are `c₁, s₀ > 0` such that for a ground state `H` of a
  potential `Z`, `0 < s ≤ s₀`, `s ≤ a ≤ 2s`, `0 < k ≤ 1` and `φ ∈ L²` vanishing outside
  `B(y₀, a)` with `∫ √Z φ = 0`, writing `σ = √Z φ`,

      c₁ log(1/s) (∫_{B(y₀,2s)} Z H) ∫ φ²/H ≤ ‖φ‖² - ⟨σ, G_k σ⟩.

  With `u = φ/√H` and `v = √Z √H` the ground state representation reads

      2 (‖φ‖² - ⟨σ, G₁ σ⟩) = ∬ G₁(x - y) (u(x) v(y) - u(y) v(x))² dx dy;

  on `B(y₀, 2s)²` the kernel is at least `(2π)⁻¹ K₀(4s)`, and Lagrange's identity with
  `∫ u v = ∫ σ = 0` gives the case `k = 1` with `(2π)⁻¹ K₀(4s)` in place of `c₁ log(1/s)`.
  By the kernel increment and `∫ σ = 0`, passing to `G_k` changes `⟨σ, G_k σ⟩` by at most
  `(2π)⁻¹ 4s (∫|σ|)² ≤ (2π)⁻¹ 4s (∫_{B(y₀,2s)} Z H) ∫ φ²/H` (Cauchy–Schwarz).

Plan: `docs/blueprint/disks.md`, Sections 1.2 and 1.4.
-/

open MeasureTheory Metric Filter Set
open scoped Real InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel besselK0 besselP bsMul L2)

namespace GroundState

/-- For an admissible `Z` of pole one, `B_Z(1)` has a fixed point `φ ≠ 0` in `L²`, namely
`φ = √Z e` for an eigenfunction `e = G₁ * (Z e)` of the first binding momentum. -/
theorem exists_fixed_bsMul_one {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z)
    (hZ1 : pole Z = 1) : ∃ φ : L2, φ ≠ 0 ∧ bsMul Z 1 φ = φ := by
  have hZm := hZ.1
  have hZ0 := hZ.2.1
  have hZp := hZ.2.2.1
  have hk : (LTFixedRank.kSq Z 1).toReal = 1 := by
    have h := momentum_sq Z 1
    rw [show LTFixedRank.momentum Z 1 = pole Z from rfl, hZ1, one_pow] at h
    exact h.symm
  have hpos : 0 < LTFixedRank.kSq Z 1 := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h] at hk
    simp at hk
  obtain ⟨e, he1, he⟩ := LTFixedRank.minmax_attained hγ hZ hpos
  have he0 := he 0
  have hκ : √(LTFixedRank.kSq Z (((0 : Fin 1) : ℕ) + 1)).toReal = 1 := by
    simp [hk]
  rw [hκ] at he0
  have hFB := LTFixedRank.formBounded_of_memLp hγ hZm hZp
  have hint := LTFixedRank.eigen_integral_eq hZm hFB one_pos (e 0) he0
  have hSq := LTFixedRank.Admissible.sqrtMulOK hγ hZ
  have hm := LTFixedRank.memLp_sqrtMul hSq (e 0)
  set φ : L2 := hm.toLp _ with hφdef
  have hφ : (φ : Plane → ℝ) =ᵐ[volume] fun x => √(Z x) * LTFixedRank.toL2 (e 0) x :=
    MemLp.coeFn_toLp hm
  have hconv : ∀ x, ∫ y, freeKernel 1 (x - y) * (√(Z y) * φ y) =
      LTFixedRank.convPot 1 Z (e 0) x := by
    intro x
    refine integral_congr_ae ?_
    filter_upwards [hφ] with y hy
    rw [hy, ← mul_assoc (√(Z y)), Real.mul_self_sqrt (hZ0 y)]
  refine ⟨φ, fun h0 => ?_, ?_⟩
  · have hφ0 : (φ : Plane → ℝ) =ᵐ[volume] 0 := by rw [h0]; exact Lp.coeFn_zero ℝ 2 volume
    have hc0 : ∀ x, LTFixedRank.convPot 1 Z (e 0) x = 0 := by
      intro x
      rw [← hconv x]
      refine (integral_congr_ae ?_).trans (integral_zero Plane ℝ)
      filter_upwards [hφ0] with y hy
      simp [hy]
    have hf0 : LTFixedRank.toL2 (e 0) = 0 := by
      refine Lp.ext ?_
      filter_upwards [hint, Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx hx0
      rw [hx, hx0, hc0, Pi.zero_apply]
    have h1 : ‖LTFixedRank.toL2 (e 0)‖ = 1 := he1.1 0
    rw [hf0, norm_zero] at h1
    exact zero_ne_one h1
  · refine Lp.ext ?_
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZp hZm hZ0 one_pos φ, hφ, hint]
      with x h1 h2 h3
    rw [h1, h2, hconv, h3]

/-- For an admissible `Z` of pole one, `B_Z(1)` has a fixed point `ψ ≥ 0`, `ψ ≠ 0`: if
`B φ = φ` then `⟨|φ|, B |φ|⟩ ≥ ⟨φ, B φ⟩ = ‖φ‖²` and `‖B‖ = 1` force `B |φ| = |φ|`. -/
theorem exists_nonneg_fixed_bsMul_one {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ}
    (hZ : Admissible γ Z) (hZ1 : pole Z = 1) :
    ∃ ψ : L2, ψ ≠ 0 ∧ 0 ≤ᵐ[volume] (ψ : Plane → ℝ) ∧ bsMul Z 1 ψ = ψ := by
  obtain ⟨φ, hφ0, hBφ⟩ := exists_fixed_bsMul_one hγ hZ hZ1
  have hk := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hZ.1 hZ.2.1 hZ.2.2.1 one_pos
  set ψ := LTFixedRank.DropLemma.absL2 φ
  have hn : ‖ψ‖ = ‖φ‖ := LTFixedRank.DropLemma.norm_absL2 φ
  have hB1 : ‖bsMul Z 1‖ = 1 := norm_bsMul_one_of_pole hγ hZ hZ1
  have hi : ‖ψ‖ ^ 2 ≤ ⟪ψ, bsMul Z 1 ψ⟫_ℝ := by
    have := LTFixedRank.DropLemma.inner_le_inner_absL2 hk φ
    rw [hBφ, real_inner_self_eq_norm_sq, ← hn] at this
    exact this
  have hTψ : ‖bsMul Z 1 ψ‖ ≤ ‖ψ‖ := by
    have := (bsMul Z 1).le_opNorm ψ
    rwa [hB1, one_mul] at this
  have hfix : bsMul Z 1 ψ = ψ := by
    have h : ‖bsMul Z 1 ψ - ψ‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm ψ (bsMul Z 1 ψ)]
      nlinarith [norm_nonneg (bsMul Z 1 ψ), norm_nonneg ψ]
    have h' : ‖bsMul Z 1 ψ - ψ‖ = 0 := by nlinarith [norm_nonneg (bsMul Z 1 ψ - ψ)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h')
  refine ⟨ψ, fun h => hφ0 ?_, ?_, hfix⟩
  · rw [← norm_eq_zero, ← hn, h, norm_zero]
  · filter_upwards [LTFixedRank.DropLemma.absL2_ae φ] with x hx
    rw [Pi.zero_apply, hx]
    exact abs_nonneg _

/-- `√Z ∈ L^{2(1+γ)}` for `0 ≤ Z ∈ L^{1+γ}`. -/
theorem memLp_sqrt_two_mul {γ : ℝ} {Z : Plane → ℝ} (hZm : Measurable Z)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) :
    MemLp (fun x => √(Z x)) (ENNReal.ofReal (2 + 2 * γ)) := by
  refine (memLp_norm_rpow_iff (p := ENNReal.ofReal (2 + 2 * γ)) (q := 2)
    hZm.sqrt.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  have e : ENNReal.ofReal (2 + 2 * γ) / 2 = ENNReal.ofReal (1 + γ) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    ring
  rw [e]
  refine hZp.congr_norm ?_ ?_
  · exact (hZm.sqrt.norm.pow_const _).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
      Real.sq_sqrt (hZ0 x)]

end GroundState

open GroundState in
/-- **The ground state** (paper, line 246): for an admissible `Z` of pole one there is a
measurable `H > 0` with `H = G₁ * (Z H)` everywhere, `√Z H ∈ L²` and `Z H ∈ L^q` for some
`q > 1`. -/
theorem exists_groundState {γ : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z)
    (hZ1 : pole Z = 1) :
    ∃ H : Plane → ℝ, Measurable H ∧ (∀ x, 0 < H x) ∧ MemLp (fun z => √(Z z) * H z) 2 ∧
      (∃ q : ℝ, 1 < q ∧ MemLp (fun z => Z z * H z) (ENNReal.ofReal q)) ∧
      ∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z) := by
  obtain ⟨ψL, hψne, hψ0, hBψ⟩ := exists_nonneg_fixed_bsMul_one hγ hZ hZ1
  have hZm := hZ.1
  have hZ0 := hZ.2.1
  have hZp := hZ.2.2.1
  set ψ : Plane → ℝ := fun z => |(ψL : Plane → ℝ) z| with hψdef
  have hψm : Measurable ψ := (Lp.stronglyMeasurable ψL).measurable.abs
  have hψae : (ψL : Plane → ℝ) =ᵐ[volume] ψ := hψ0.mono fun z hz => (abs_of_nonneg hz).symm
  have hψ2 : MemLp ψ 2 := (Lp.memLp ψL).ae_eq hψae
  set H : Plane → ℝ := fun x => ∫ z, freeKernel 1 (x - z) * (√(Z z) * ψ z) with hHdef
  have hint : ∀ x, Integrable fun z => freeKernel 1 (x - z) * (√(Z z) * ψ z) := fun x =>
    ((LTFixedRank.ResolventKernel.memLp_sqrtWG hγ hZp hZm hZ0 one_pos x).integrable_mul
      hψ2).congr (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
  have hHm : Measurable H := by
    have : StronglyMeasurable fun p : Plane × Plane =>
        freeKernel 1 (p.1 - p.2) * (√(Z p.2) * ψ p.2) :=
      (((LTFixedRank.measurable_freeKernel 1).comp (measurable_fst.sub measurable_snd)).mul
        ((hZm.comp measurable_snd).sqrt.mul (hψm.comp measurable_snd))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hsH : (fun z => √(Z z) * H z) =ᵐ[volume] ψ := by
    have h := LTFixedRank.ResolventKernel.bsMul_ae hγ hZp hZm hZ0 one_pos ψL
    rw [hBψ] at h
    filter_upwards [h, hψae] with x hx hx'
    rw [← hx', hx]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hψae] with y hy
    rw [hy]
  have hZH : (fun z => Z z * H z) =ᵐ[volume] fun z => √(Z z) * ψ z := by
    filter_upwards [hsH] with z hz
    rw [← hz, ← mul_assoc, Real.mul_self_sqrt (hZ0 z)]
  have hne : ¬ (fun z => √(Z z) * ψ z) =ᵐ[volume] 0 := by
    intro h0
    have hH0 : ∀ x, H x = 0 := fun x => by
      refine (integral_congr_ae ?_).trans (integral_zero Plane ℝ)
      filter_upwards [h0] with z hz
      simp only [Pi.zero_apply] at hz ⊢
      rw [hz, mul_zero]
    apply hψne
    refine Lp.ext ?_
    filter_upwards [hψae, hsH, Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x h1 h2 h3
    rw [h1, ← h2, h3, hH0, mul_zero, Pi.zero_apply]
  have hpos : ∀ x, 0 < H x := by
    intro x
    have hnn : 0 ≤ fun z => freeKernel 1 (x - z) * (√(Z z) * ψ z) := fun z =>
      mul_nonneg (LTFixedRank.freeKernel_nonneg _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    refine (integral_pos_iff_support_of_nonneg hnn (hint x)).2 ?_
    have hS : 0 < volume (Function.support fun z => √(Z z) * ψ z) :=
      pos_iff_ne_zero.2 fun h => hne ((Measure.measure_support_eq_zero_iff volume).1 h)
    rw [← measure_sdiff_null (measure_singleton x)] at hS
    refine hS.trans_le (measure_mono fun z hz => ?_)
    obtain ⟨hz1, hz2⟩ := hz
    rw [Function.mem_support] at hz1 ⊢
    have hzx : x - z ≠ 0 := sub_ne_zero.2 fun h => hz2 (by rw [h]; rfl)
    exact mul_ne_zero (LTFixedRank.freeKernel_pos one_pos hzx).ne' hz1
  refine ⟨H, hHm, hpos, hψ2.ae_eq hsH.symm, ?_, fun x => ?_⟩
  · refine ⟨(2 + 2 * γ) / (2 + γ), by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    have hsq := memLp_sqrt_two_mul hZm hZ0 hZp
    have : ENNReal.HolderTriple (ENNReal.ofReal (2 + 2 * γ)) 2
        (ENNReal.ofReal ((2 + 2 * γ) / (2 + γ))) := by
      constructor
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      congr 1
      field_simp
      ring
    exact (hsq.mul hψ2).ae_eq hZH.symm
  · refine integral_congr_ae ?_
    filter_upwards [hZH] with z hz
    rw [hz]

/-- **The free kernel increment** (paper, lines 256–257): `|K₀(kt) - K₀(t) - log(1/k)| ≤ t`
for `0 < k ≤ 1` and `t > 0`. -/
theorem abs_besselK0_mul_sub_sub_log_le {k t : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (ht : 0 < t) :
    |besselK0 (k * t) - besselK0 t - Real.log (1 / k)| ≤ t := by
  have hd := LTFixedRank.hasDerivAt_besselK0_exp
  have hkt : 0 < k * t := mul_pos hk ht
  have hle : Real.log (k * t) ≤ Real.log t :=
    Real.log_le_log hkt (mul_le_of_le_one_left ht.le hk1)
  have hd1 : ∀ x, HasDerivAt (fun x => besselK0 (Real.exp x) + x)
      (-besselP (Real.exp x) + 1) x := fun x => (hd x).add (hasDerivAt_id' x)
  have hd2 : ∀ x, HasDerivAt (fun x => besselK0 (Real.exp x) + x - Real.exp x)
      (-besselP (Real.exp x) + 1 - Real.exp x) x := fun x => (hd1 x).sub (Real.hasDerivAt_exp x)
  have h1 : Monotone fun x => besselK0 (Real.exp x) + x := by
    refine monotone_of_deriv_nonneg (fun x => (hd1 x).differentiableAt) fun x => ?_
    rw [(hd1 x).deriv]
    linarith [LTFixedRank.besselP_le_one (Real.exp_pos x)]
  have h2 : Antitone fun x => besselK0 (Real.exp x) + x - Real.exp x := by
    refine antitone_of_deriv_nonpos (fun x => (hd2 x).differentiableAt) fun x => ?_
    rw [(hd2 x).deriv]
    linarith [LTFixedRank.one_sub_besselP_le (Real.exp_pos x)]
  have e1 := h1 hle
  have e2 := h2 hle
  simp only [Real.exp_log hkt, Real.exp_log ht] at e1 e2
  rw [Real.log_mul hk.ne' ht.ne'] at e1 e2
  rw [one_div, Real.log_inv, abs_le]
  constructor <;> nlinarith

namespace GroundState

/-- Lagrange's identity: for `f, g ∈ L²` the function `(f(x) g(y) - f(y) g(x))²` is integrable
on the product and `∬ (f(x) g(y) - f(y) g(x))² = 2 (∫ f² ∫ g² - (∫ f g)²)`. -/
theorem lagrange_identity {f g : Plane → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun p : Plane × Plane => (f p.1 * g p.2 - f p.2 * g p.1) ^ 2)
        (volume.prod volume) ∧
      ∫ p : Plane × Plane, (f p.1 * g p.2 - f p.2 * g p.1) ^ 2 ∂(volume.prod volume) =
        2 * ((∫ x, f x ^ 2) * (∫ x, g x ^ 2) - (∫ x, f x * g x) ^ 2) := by
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) := hf.integrable_mul hg
  have h1 : Integrable (fun p : Plane × Plane => f p.1 ^ 2 * g p.2 ^ 2) (volume.prod volume) :=
    hf2.mul_prod hg2
  have h2 : Integrable (fun p : Plane × Plane => g p.1 ^ 2 * f p.2 ^ 2) (volume.prod volume) :=
    hg2.mul_prod hf2
  have h3 : Integrable (fun p : Plane × Plane => f p.1 * g p.1 * (f p.2 * g p.2))
      (volume.prod volume) := hfg.mul_prod hfg
  have he : (fun p : Plane × Plane => (f p.1 * g p.2 - f p.2 * g p.1) ^ 2) = fun p =>
      f p.1 ^ 2 * g p.2 ^ 2 + g p.1 ^ 2 * f p.2 ^ 2 - 2 * (f p.1 * g p.1 * (f p.2 * g p.2)) := by
    funext p; ring
  have h12 : Integrable (fun p : Plane × Plane => f p.1 ^ 2 * g p.2 ^ 2 + g p.1 ^ 2 * f p.2 ^ 2)
      (volume.prod volume) := h1.add h2
  have h4 : Integrable (fun p : Plane × Plane => f p.1 ^ 2 * g p.2 ^ 2 + g p.1 ^ 2 * f p.2 ^ 2 -
      2 * (f p.1 * g p.1 * (f p.2 * g p.2))) (volume.prod volume) := h12.sub (h3.const_mul 2)
  rw [he]
  refine ⟨h4, ?_⟩
  rw [integral_sub h12 (h3.const_mul 2), integral_add h1 h2, integral_const_mul,
    integral_prod_mul (fun x => f x ^ 2) (fun x => g x ^ 2),
    integral_prod_mul (fun x => g x ^ 2) (fun x => f x ^ 2),
    integral_prod_mul (fun x => f x * g x) (fun x => f x * g x)]
  ring

/-- Cauchy–Schwarz: `(∫ |f g|)² ≤ ∫ f² ∫ g²` for `f, g ∈ L²`. -/
theorem sq_integral_abs_mul_le {f g : Plane → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, |f x * g x|) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := by
  have hfa : MemLp (fun x => |f x|) 2 := hf.abs
  have hga : MemLp (fun x => |g x|) 2 := hg.abs
  obtain ⟨-, hE⟩ := lagrange_identity hfa hga
  have h0 : 0 ≤ ∫ p : Plane × Plane, (|f p.1| * |g p.2| - |f p.2| * |g p.1|) ^ 2
      ∂(volume.prod volume) := integral_nonneg fun p => sq_nonneg _
  rw [hE] at h0
  simp only [sq_abs, ← abs_mul] at h0
  linarith

/-- `G₁` decreases radially: `(2π)⁻¹ K₀(r) ≤ G₁(x)` for `0 < |x| ≤ r`. -/
theorem le_freeKernel_one {r : ℝ} {x : Plane} (hx : x ≠ 0) (hxr : ‖x‖ ≤ r) :
    (2 * π)⁻¹ * besselK0 r ≤ freeKernel 1 x := by
  unfold LTFixedRank.freeKernel
  rw [one_mul]
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact mul_le_mul_of_nonneg_left
    (LTFixedRank.besselK0_antitoneOn h0 (mem_Ioi.2 (h0.trans_le hxr)) hxr) (by positivity)

/-- For `φ ∈ L²` and `σ = √Z φ` the function `σ(x) G_k(x - y) σ(y)` is integrable on the
product, with integral `⟨σ, G_k σ⟩ = ∫ σ (G_k * σ)`. -/
theorem integrable_srcForm {γ k : ℝ} (hγ : 0 < γ) {Z φ : Plane → ℝ} (hZ : IsPot γ Z)
    (hk : 0 < k) (hφ : MemLp φ 2) :
    Integrable (fun p : Plane × Plane => √(Z p.1) * φ p.1 *
      (freeKernel k (p.1 - p.2) * (√(Z p.2) * φ p.2))) (volume.prod volume) ∧
    ∫ p : Plane × Plane, √(Z p.1) * φ p.1 * (freeKernel k (p.1 - p.2) * (√(Z p.2) * φ p.2))
        ∂(volume.prod volume) = ∫ x, √(Z x) * φ x * srcPot k (fun z => √(Z z) * φ z) x := by
  have hK := LTFixedRank.isBoundedKernel_bs hγ hZ.measurable hZ.nonneg hZ.memLp hk
  have hφL : (hφ.toLp φ : Plane → ℝ) =ᵐ[volume] φ := hφ.coeFn_toLp
  have h := LTFixedRank.integrable_kernel_prod hK (hφ.toLp φ) (hφ.toLp φ)
  have hI : Integrable (fun p : Plane × Plane => √(Z p.1) * φ p.1 *
      (freeKernel k (p.1 - p.2) * (√(Z p.2) * φ p.2))) (volume.prod volume) := by
    refine h.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφL,
      Measure.quasiMeasurePreserving_snd.ae hφL] with p h1 h2
    rw [h1, h2]
    ring
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul]
  rfl

/-- The pointwise identity of the ground state representation, with `a = √H(x)`, `b = √H(y)`,
`c = √Z(x)`, `d = √Z(y)`:
`φ₁²/a² G d²b² + φ₂²/b² G c²a² - 2 cφ₁ G dφ₂ = G (φ₁ db/a - φ₂ ca/b)²`. -/
theorem repr_identity (G φ₁ φ₂ a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    φ₁ ^ 2 / a ^ 2 * (G * (d ^ 2 * b ^ 2)) + φ₂ ^ 2 / b ^ 2 * (G * (c ^ 2 * a ^ 2)) -
        2 * (c * φ₁ * (G * (d * φ₂))) =
      G * (φ₁ / a * (d * b) - φ₂ / b * (c * a)) ^ 2 := by
  field_simp
  ring

/-- **The ground state representation** (paper, lines 253–255). Let `H > 0` with
`H = G₁ * (Z H)`, let `φ ∈ L²` vanish outside `B` with `∫ √Z φ = 0`, `σ = √Z φ`, and let
`G₁(x - y) ≥ g₀` for distinct `x, y ∈ B`. Then `σ ∈ L¹`,
`(∫ |σ|)² ≤ (∫_B Z H) ∫ φ²/H` and `g₀ (∫_B Z H) ∫ φ²/H ≤ ‖φ‖² - ⟨σ, G₁ σ⟩`. -/
theorem repr_ge {Z H φ : Plane → ℝ} {B : Set Plane} {g₀ : ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) (hHm : Measurable H) (hH0 : ∀ x, 0 < H x)
    (hHeq : ∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z))
    (hφm : Measurable φ) (hφ2 : MemLp φ 2) (hBm : MeasurableSet B) (hφB : ∀ x ∉ B, φ x = 0)
    (hg₀ : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → g₀ ≤ freeKernel 1 (x - y))
    (hN : Integrable fun x => φ x ^ 2 / H x) (hM : IntegrableOn (fun z => Z z * H z) B)
    (hC : Integrable (fun p : Plane × Plane => √(Z p.1) * φ p.1 *
      (freeKernel 1 (p.1 - p.2) * (√(Z p.2) * φ p.2))) (volume.prod volume))
    (hσ : ∫ x, √(Z x) * φ x = 0) :
    Integrable (fun x => √(Z x) * φ x) ∧
      (∫ x, |√(Z x) * φ x|) ^ 2 ≤ (∫ z in B, Z z * H z) * ∫ x, φ x ^ 2 / H x ∧
      g₀ * (∫ z in B, Z z * H z) * (∫ x, φ x ^ 2 / H x) ≤
        (∫ x, φ x ^ 2) - ∫ p : Plane × Plane, √(Z p.1) * φ p.1 *
          (freeKernel 1 (p.1 - p.2) * (√(Z p.2) * φ p.2)) ∂(volume.prod volume) := by
  set u : Plane → ℝ := fun x => φ x / √(H x) with hu_def
  set v : Plane → ℝ := fun x => √(Z x) * √(H x) with hv_def
  set vB : Plane → ℝ := B.indicator v with hvB_def
  have hum : Measurable u := hφm.div hHm.sqrt
  have hvm : Measurable v := hZm.sqrt.mul hHm.sqrt
  have hvBm : Measurable vB := hvm.indicator hBm
  have hu2 : ∀ x, u x ^ 2 = φ x ^ 2 / H x := fun x => by
    simp only [hu_def, div_pow, Real.sq_sqrt (hH0 x).le]
  have hv2 : ∀ x, v x ^ 2 = Z x * H x := fun x => by
    simp only [hv_def, mul_pow, Real.sq_sqrt (hZ0 x), Real.sq_sqrt (hH0 x).le]
  have huv : ∀ x, u x * v x = √(Z x) * φ x := fun x => by
    have : √(H x) ≠ 0 := (Real.sqrt_pos.2 (hH0 x)).ne'
    simp only [hu_def, hv_def]
    field_simp
  have hu0 : ∀ x ∉ B, u x = 0 := fun x hx => by simp only [hu_def, hφB x hx, zero_div]
  have hvB0 : ∀ x ∉ B, vB x = 0 := fun x hx => indicator_of_notMem hx v
  have hvB1 : ∀ x ∈ B, vB x = v x := fun x hx => indicator_of_mem hx v
  have huvB : ∀ x, u x * vB x = √(Z x) * φ x := fun x => by
    by_cases hx : x ∈ B
    · rw [hvB1 x hx, huv]
    · rw [hvB0 x hx, hφB x hx, mul_zero, mul_zero]
  have hvB2 : (fun x => vB x ^ 2) = B.indicator fun z => Z z * H z := by
    funext x
    by_cases hx : x ∈ B
    · rw [hvB1 x hx, indicator_of_mem hx, hv2]
    · rw [hvB0 x hx, indicator_of_notMem hx]
      ring
  have huL : MemLp u 2 := (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).2
    (hN.congr (Eventually.of_forall fun x => (hu2 x).symm))
  have hvBL : MemLp vB 2 := by
    refine (memLp_two_iff_integrable_sq hvBm.aestronglyMeasurable).2 ?_
    rw [hvB2]
    exact (integrable_indicator_iff hBm).2 hM
  have hNu : ∫ x, u x ^ 2 = ∫ x, φ x ^ 2 / H x := integral_congr_ae (Eventually.of_forall hu2)
  have hMv : ∫ x, vB x ^ 2 = ∫ z in B, Z z * H z := by rw [hvB2, integral_indicator hBm]
  have hσu : (fun x => u x * vB x) = fun x => √(Z x) * φ x := funext huvB
  have hσ1 : Integrable (fun x => √(Z x) * φ x) := by
    rw [← hσu]
    exact huL.integrable_mul hvBL
  refine ⟨hσ1, ?_, ?_⟩
  · have := sq_integral_abs_mul_le huL hvBL
    simp only [huvB] at this
    rwa [hNu, hMv, mul_comm] at this
  obtain ⟨hLI, hLE⟩ := lagrange_identity huL hvBL
  rw [hNu, hMv, hσu, hσ] at hLE
  have hHint : ∀ x, Integrable fun z => freeKernel 1 (x - z) * (Z z * H z) := fun x => by
    by_contra h
    have h' := hHeq x
    rw [integral_undef h] at h'
    exact (hH0 x).ne' h'
  set A : Plane × Plane → ℝ := fun p =>
    φ p.1 ^ 2 / H p.1 * (freeKernel 1 (p.1 - p.2) * (Z p.2 * H p.2)) with hA_def
  have hAm : Measurable A :=
    (((hφm.comp measurable_fst).pow_const 2).div (hHm.comp measurable_fst)).mul
      (((LTFixedRank.measurable_freeKernel 1).comp (measurable_fst.sub measurable_snd)).mul
        ((hZm.comp measurable_snd).mul (hHm.comp measurable_snd)))
  have hAn : ∀ p, 0 ≤ A p := fun p =>
    mul_nonneg (div_nonneg (sq_nonneg _) (hH0 _).le)
      (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (mul_nonneg (hZ0 _) (hH0 _).le))
  have hAx : ∀ x, ∫ y, A (x, y) = φ x ^ 2 := fun x => by
    simp only [hA_def]
    rw [integral_const_mul, ← hHeq x, div_mul_cancel₀ _ (hH0 x).ne']
  have hAy : ∀ x, Integrable fun y => A (x, y) := fun x => by
    simp only [hA_def]
    exact (hHint x).const_mul _
  have hA : Integrable A (volume.prod volume) := by
    refine (integrable_prod_iff hAm.aestronglyMeasurable).2
      ⟨Eventually.of_forall hAy, ?_⟩
    refine hφ2.integrable_sq.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← hAx x]
    exact integral_congr_ae (Eventually.of_forall fun y => (Real.norm_of_nonneg (hAn _)).symm)
  have hAs : Integrable (fun p : Plane × Plane => A p.swap) (volume.prod volume) := hA.swap
  have hAval : ∫ p, A p ∂(volume.prod volume) = ∫ x, φ x ^ 2 := by
    rw [integral_prod A hA]
    exact integral_congr_ae (Eventually.of_forall hAx)
  set C : Plane × Plane → ℝ := fun p => √(Z p.1) * φ p.1 *
    (freeKernel 1 (p.1 - p.2) * (√(Z p.2) * φ p.2)) with hC_def
  have hid : ∀ p : Plane × Plane, A p + A p.swap - 2 * C p =
      freeKernel 1 (p.1 - p.2) * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2 := by
    rintro ⟨x, y⟩
    simp only [hA_def, hC_def, hu_def, hv_def, Prod.swap_prod_mk]
    rw [← neg_sub x y, LTFixedRank.freeKernel_neg]
    have h := repr_identity (freeKernel 1 (x - y)) (φ x) (φ y) (√(H x)) (√(H y))
      (√(Z x)) (√(Z y)) (Real.sqrt_pos.2 (hH0 x)).ne' (Real.sqrt_pos.2 (hH0 y)).ne'
    rwa [Real.sq_sqrt (hH0 x).le, Real.sq_sqrt (hH0 y).le, Real.sq_sqrt (hZ0 x),
      Real.sq_sqrt (hZ0 y)] at h
  have hF5 : ∀ p : Plane × Plane, g₀ * (u p.1 * vB p.2 - u p.2 * vB p.1) ^ 2 ≤
      freeKernel 1 (p.1 - p.2) * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2 := by
    rintro ⟨x, y⟩
    dsimp only
    have hR : 0 ≤ freeKernel 1 (x - y) * (u x * v y - u y * v x) ^ 2 :=
      mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (sq_nonneg _)
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · rw [hvB1 x hx, hvB1 y hy]
        by_cases hxy : x = y
        · subst hxy
          simp
        · exact mul_le_mul_of_nonneg_right (hg₀ x hx y hy hxy) (sq_nonneg _)
      · have h0 : u x * vB y - u y * vB x = 0 := by rw [hu0 y hy, hvB0 y hy]; ring
        rw [h0, zero_pow two_ne_zero, mul_zero]
        exact hR
    · have h0 : u x * vB y - u y * vB x = 0 := by rw [hu0 x hx, hvB0 x hx]; ring
      rw [h0, zero_pow two_ne_zero, mul_zero]
      exact hR
  have hAAs : Integrable (fun p : Plane × Plane => A p + A p.swap) (volume.prod volume) :=
    hA.add hAs
  have hRint : Integrable (fun p : Plane × Plane =>
      freeKernel 1 (p.1 - p.2) * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2) (volume.prod volume) :=
    (hAAs.sub (hC.const_mul 2)).congr (Eventually.of_forall hid)
  have hRval : ∫ p : Plane × Plane, freeKernel 1 (p.1 - p.2) * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2
      ∂(volume.prod volume) = 2 * (∫ x, φ x ^ 2) - 2 * ∫ p, C p ∂(volume.prod volume) := by
    have he : (fun p : Plane × Plane =>
        freeKernel 1 (p.1 - p.2) * (u p.1 * v p.2 - u p.2 * v p.1) ^ 2) =
        fun p => A p + A p.swap - 2 * C p := funext fun p => (hid p).symm
    rw [he, integral_sub hAAs (hC.const_mul 2), integral_add hA hAs, integral_const_mul,
      integral_prod_swap A, hAval]
    ring
  have hmono := integral_mono (hLI.const_mul g₀) hRint hF5
  rw [integral_const_mul, hLE, hRval] at hmono
  linarith

/-- **Change of momentum** (paper, lines 256–257): for `σ ∈ L¹` vanishing outside `B(y₀, a)`
with `∫ σ = 0` and `0 < k ≤ 1`, `|⟨σ, G_k σ⟩ - ⟨σ, G₁ σ⟩| ≤ (2π)⁻¹ 2a (∫ |σ|)²`. -/
theorem abs_srcForm_sub_le {σ : Plane → ℝ} {y₀ : Plane} {a k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hσa : ∀ x, a ≤ dist x y₀ → σ x = 0) (hσ1 : Integrable σ) (hσ : ∫ x, σ x = 0)
    (hCk : Integrable (fun p : Plane × Plane => σ p.1 * (freeKernel k (p.1 - p.2) * σ p.2))
      (volume.prod volume))
    (hC1 : Integrable (fun p : Plane × Plane => σ p.1 * (freeKernel 1 (p.1 - p.2) * σ p.2))
      (volume.prod volume)) :
    |(∫ p : Plane × Plane, σ p.1 * (freeKernel k (p.1 - p.2) * σ p.2) ∂(volume.prod volume)) -
      ∫ p : Plane × Plane, σ p.1 * (freeKernel 1 (p.1 - p.2) * σ p.2) ∂(volume.prod volume)| ≤
      (2 * π)⁻¹ * (2 * a) * (∫ x, |σ x|) ^ 2 := by
  set c := (2 * π)⁻¹ * Real.log (1 / k) with hc
  have hP : Integrable (fun p : Plane × Plane => σ p.1 * σ p.2) (volume.prod volume) :=
    hσ1.mul_prod hσ1
  have hCC : Integrable (fun p : Plane × Plane => σ p.1 * (freeKernel k (p.1 - p.2) * σ p.2) -
      σ p.1 * (freeKernel 1 (p.1 - p.2) * σ p.2)) (volume.prod volume) := hCk.sub hC1
  have hDv : ∫ p : Plane × Plane, (σ p.1 * (freeKernel k (p.1 - p.2) * σ p.2) -
      σ p.1 * (freeKernel 1 (p.1 - p.2) * σ p.2) - c * (σ p.1 * σ p.2)) ∂(volume.prod volume) =
      (∫ p : Plane × Plane, σ p.1 * (freeKernel k (p.1 - p.2) * σ p.2) ∂(volume.prod volume)) -
        ∫ p : Plane × Plane, σ p.1 * (freeKernel 1 (p.1 - p.2) * σ p.2) ∂(volume.prod volume) := by
    rw [integral_sub hCC (hP.const_mul c), integral_sub hCk hC1, integral_const_mul,
      integral_prod_mul σ σ, hσ, mul_zero, mul_zero, sub_zero]
  rw [← hDv, ← Real.norm_eq_abs]
  have hσa1 : Integrable fun x => |σ x| := hσ1.abs
  have hbound : Integrable (fun p : Plane × Plane => (2 * π)⁻¹ * (2 * a) * (|σ p.1| * |σ p.2|))
      (volume.prod volume) := (hσa1.mul_prod hσa1).const_mul _
  have hval : ∫ p : Plane × Plane, (2 * π)⁻¹ * (2 * a) * (|σ p.1| * |σ p.2|)
      ∂(volume.prod volume) = (2 * π)⁻¹ * (2 * a) * (∫ x, |σ x|) ^ 2 := by
    rw [integral_const_mul, integral_prod_mul (fun x => |σ x|) (fun x => |σ x|), sq]
  rw [← hval]
  refine norm_integral_le_of_norm_le hbound ?_
  have hne : ∀ᵐ p ∂(volume.prod volume), p.1 - p.2 ≠ (0 : Plane) :=
    (quasiMeasurePreserving_sub_of_right_invariant volume volume).ae
      LTFixedRank.FreeKernel.ae_ne_zero_plane
  filter_upwards [hne] with p hp
  have hfac : σ p.1 * (freeKernel k (p.1 - p.2) * σ p.2) -
      σ p.1 * (freeKernel 1 (p.1 - p.2) * σ p.2) - c * (σ p.1 * σ p.2) =
      σ p.1 * σ p.2 * ((2 * π)⁻¹ *
        (besselK0 (k * ‖p.1 - p.2‖) - besselK0 ‖p.1 - p.2‖ - Real.log (1 / k))) := by
    simp only [LTFixedRank.freeKernel, one_mul, hc]
    ring
  rw [hfac, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  by_cases h1 : σ p.1 = 0
  · simp [h1]
  by_cases h2 : σ p.2 = 0
  · simp [h2]
  have hd1 : dist p.1 y₀ < a := not_le.1 fun h => h1 (hσa _ h)
  have hd2 : dist p.2 y₀ < a := not_le.1 fun h => h2 (hσa _ h)
  have ht : ‖p.1 - p.2‖ ≤ 2 * a := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right p.1 p.2 y₀]
  have hkey := abs_besselK0_mul_sub_sub_log_le hk hk1 (norm_pos_iff.2 hp)
  have h12 : 0 ≤ |σ p.1| * |σ p.2| := by positivity
  calc |σ p.1| * |σ p.2| * ((2 * π)⁻¹ *
        |besselK0 (k * ‖p.1 - p.2‖) - besselK0 ‖p.1 - p.2‖ - Real.log (1 / k)|)
      ≤ |σ p.1| * |σ p.2| * ((2 * π)⁻¹ * (2 * a)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hkey.trans ht) (by positivity)) h12
    _ = (2 * π)⁻¹ * (2 * a) * (|σ p.1| * |σ p.2|) := by ring

/-- The inner gap for measurable `φ`, with the constant `(2π)⁻¹ (K₀(4s) - 4s)` in place of
`c₁ log(1/s)`. -/
theorem inner_gap_of_measurable {γ : ℝ} {Z H φ : Plane → ℝ} {y₀ : Plane} {s a k : ℝ}
    (hγ : 0 < γ) (hZ : IsPot γ Z) (hHm : Measurable H) (hH0 : ∀ x, 0 < H x)
    (hHeq : ∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z))
    (hs : 0 < s) (ha2 : a ≤ 2 * s) (hk : 0 < k) (hk1 : k ≤ 1)
    (hφm : Measurable φ) (hφ : MemLp φ 2) (hφa : ∀ x, a ≤ dist x y₀ → φ x = 0)
    (hσ : ∫ x, √(Z x) * φ x = 0) :
    (2 * π)⁻¹ * (besselK0 (4 * s) - 4 * s) * (∫ z in ball y₀ (2 * s), Z z * H z) *
        (∫ x, φ x ^ 2 / H x) ≤
      (∫ x, φ x ^ 2) - ∫ x, √(Z x) * φ x * srcPot k (fun z => √(Z z) * φ z) x := by
  have hZm := hZ.measurable
  have hZ0 := hZ.nonneg
  have hBm : MeasurableSet (ball y₀ (2 * s)) := measurableSet_ball
  have hg₀ : 0 < (2 * π)⁻¹ * besselK0 (4 * s) :=
    mul_pos (by positivity) (LTFixedRank.besselK0_pos (by linarith))
  have hφB : ∀ x ∉ ball y₀ (2 * s), φ x = 0 := fun x hx =>
    hφa x (ha2.trans (not_lt.1 (by simpa [mem_ball] using hx)))
  have hG : ∀ x ∈ ball y₀ (2 * s), ∀ y ∈ ball y₀ (2 * s), x ≠ y →
      (2 * π)⁻¹ * besselK0 (4 * s) ≤ freeKernel 1 (x - y) := by
    intro x hx y hy hxy
    refine le_freeKernel_one (sub_ne_zero.2 hxy) ?_
    rw [← dist_eq_norm]
    have := dist_triangle_right x y y₀
    rw [mem_ball] at hx hy
    linarith
  have hHint : ∀ x, Integrable fun z => freeKernel 1 (x - z) * (Z z * H z) := fun x => by
    by_contra h
    have h' := hHeq x
    rw [integral_undef h] at h'
    exact (hH0 x).ne' h'
  have hZHn : ∀ z, 0 ≤ Z z * H z := fun z => mul_nonneg (hZ0 z) (hH0 z).le
  have hne : ∀ x : Plane, ∀ᵐ z, z ≠ x := fun x => compl_mem_ae_iff.2 (measure_singleton x)
  have hMint : IntegrableOn (fun z => Z z * H z) (ball y₀ (2 * s)) := by
    refine Integrable.mono' ((hHint y₀).const_mul ((2 * π)⁻¹ * besselK0 (4 * s))⁻¹).integrableOn
      (hZm.mul hHm).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hBm]
    filter_upwards [hne y₀] with z hz hzB
    rw [Real.norm_of_nonneg (hZHn z), le_inv_mul_iff₀ hg₀]
    exact mul_le_mul_of_nonneg_right
      (hG y₀ (mem_ball_self (by linarith)) z hzB (Ne.symm hz)) (hZHn z)
  have hM0 : 0 ≤ ∫ z in ball y₀ (2 * s), Z z * H z := setIntegral_nonneg hBm fun z _ => hZHn z
  rcases hM0.eq_or_lt with hM | hM
  · rw [← hM, mul_zero, zero_mul]
    have hσ0 : (fun z => √(Z z) * φ z) =ᵐ[volume] 0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hZHn) hMint).1 hM.symm
      rw [EventuallyEq, ae_restrict_iff' hBm] at h
      filter_upwards [h] with z hz
      by_cases hzB : z ∈ ball y₀ (2 * s)
      · have hz' : Z z * H z = 0 := hz hzB
        have : Z z = 0 := (mul_eq_zero.1 hz').resolve_right (hH0 z).ne'
        simp [this]
      · simp [hφB z hzB]
    have hsrc : ∀ x, srcPot k (fun z => √(Z z) * φ z) x = 0 := fun x => by
      unfold srcPot
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hσ0] with z hz
      simp only [Pi.zero_apply] at hz ⊢
      rw [hz, mul_zero]
    simp only [hsrc, mul_zero, integral_zero, sub_zero]
    exact integral_nonneg fun x => sq_nonneg _
  have hHlow : ∀ x ∈ ball y₀ (2 * s),
      (2 * π)⁻¹ * besselK0 (4 * s) * (∫ z in ball y₀ (2 * s), Z z * H z) ≤ H x := by
    intro x hx
    rw [hHeq x]
    calc (2 * π)⁻¹ * besselK0 (4 * s) * (∫ z in ball y₀ (2 * s), Z z * H z)
        = ∫ z in ball y₀ (2 * s), (2 * π)⁻¹ * besselK0 (4 * s) * (Z z * H z) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ z in ball y₀ (2 * s), freeKernel 1 (x - z) * (Z z * H z) := by
          refine setIntegral_mono_ae_restrict (hMint.const_mul _) (hHint x).integrableOn ?_
          rw [EventuallyLE, ae_restrict_iff' hBm]
          filter_upwards [hne x] with z hz hzB
          exact mul_le_mul_of_nonneg_right (hG x hx z hzB (Ne.symm hz)) (hZHn z)
      _ ≤ ∫ z, freeKernel 1 (x - z) * (Z z * H z) :=
          setIntegral_le_integral (hHint x) (ae_of_all _ fun z =>
            mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (hZHn z))
  have hgM : 0 < (2 * π)⁻¹ * besselK0 (4 * s) * (∫ z in ball y₀ (2 * s), Z z * H z) :=
    mul_pos hg₀ hM
  have hNint : Integrable fun x => φ x ^ 2 / H x := by
    refine Integrable.mono' (hφ.integrable_sq.div_const
      ((2 * π)⁻¹ * besselK0 (4 * s) * (∫ z in ball y₀ (2 * s), Z z * H z)))
      ((hφm.pow_const 2).div hHm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hH0 x).le)]
    by_cases hx : x ∈ ball y₀ (2 * s)
    · exact div_le_div_of_nonneg_left (sq_nonneg _) hgM (hHlow x hx)
    · simp [hφB x hx]
  obtain ⟨hC1, hC1v⟩ := integrable_srcForm hγ hZ one_pos hφ
  obtain ⟨hCk, hCkv⟩ := integrable_srcForm hγ hZ hk hφ
  obtain ⟨hσ1, hCS, hGS⟩ :=
    repr_ge hZm hZ0 hHm hH0 hHeq hφm hφ hBm hφB hG hNint hMint hC1 hσ
  have hcorr := abs_srcForm_sub_le (σ := fun z => √(Z z) * φ z) (y₀ := y₀) (a := a) hk hk1
    (fun x hx => by simp only [hφa x hx, mul_zero]) hσ1 hσ hCk hC1
  rw [hC1v] at hGS
  rw [hCkv, hC1v] at hcorr
  have hN0 : 0 ≤ ∫ x, φ x ^ 2 / H x :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (hH0 x).le
  have hcs : (2 * π)⁻¹ * (2 * a) * (∫ x, |√(Z x) * φ x|) ^ 2 ≤
      (2 * π)⁻¹ * (4 * s) *
        ((∫ z in ball y₀ (2 * s), Z z * H z) * ∫ x, φ x ^ 2 / H x) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hCS (sq_nonneg _)
      (by positivity)
  have := (abs_le.1 hcorr).2
  nlinarith

end GroundState

open GroundState in
/-- **The inner gap** (paper, lines 250–257): for a ground state `H = G₁ * (Z H) > 0`,
`0 < s ≤ s₀`, `s ≤ a ≤ 2s`, `0 < k ≤ 1` and `φ ∈ L²` vanishing outside `B(y₀, a)` with
`∫ √Z φ = 0`, `c₁ log(1/s) (∫_{B(y₀,2s)} Z H) ∫ φ²/H ≤ ‖φ‖² - ⟨√Z φ, G_k (√Z φ)⟩`. -/
theorem inner_gap : ∃ c₁ s₀ : ℝ, 0 < c₁ ∧ 0 < s₀ ∧ ∀ {γ : ℝ} {Z H φ : Plane → ℝ} {y₀ : Plane}
    {s a k : ℝ}, 0 < γ → IsPot γ Z → Measurable H → (∀ x, 0 < H x) →
    (∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z)) →
    0 < s → s ≤ s₀ → s ≤ a → a ≤ 2 * s → 0 < k → k ≤ 1 →
    MemLp φ 2 → (∀ x, a ≤ dist x y₀ → φ x = 0) → ∫ x, √(Z x) * φ x = 0 →
    c₁ * Real.log (1 / s) * (∫ z in Metric.ball y₀ (2 * s), Z z * H z) * (∫ x, φ x ^ 2 / H x) ≤
      (∫ x, φ x ^ 2) - ∫ x, √(Z x) * φ x * srcPot k (fun z => √(Z z) * φ z) x := by
  refine ⟨(4 * π)⁻¹, Real.exp (-10), by positivity, Real.exp_pos _,
    @fun γ Z H φ y₀ s a k hγ hZ hHm hH0 hHeq hs hs₀ _ ha2 hk hk1 hφ hφa hσ => ?_⟩
  set φ' : Plane → ℝ := (ball y₀ a).indicator (hφ.aestronglyMeasurable.mk φ) with hφ'_def
  have hφ'm : Measurable φ' :=
    hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_ball
  have hφφ' : φ =ᵐ[volume] φ' := by
    filter_upwards [hφ.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases hxa : x ∈ ball y₀ a
    · rw [hφ'_def, indicator_of_mem hxa, hx]
    · rw [hφ'_def, indicator_of_notMem hxa, hφa x (not_lt.1 hxa)]
  have hφ'2 : MemLp φ' 2 := hφ.ae_eq hφφ'
  have hφ'a : ∀ x, a ≤ dist x y₀ → φ' x = 0 := fun x hx =>
    indicator_of_notMem (fun h => not_lt.2 hx (mem_ball.1 h)) _
  have hσ' : ∫ x, √(Z x) * φ' x = 0 := by
    rw [← hσ]
    refine integral_congr_ae ?_
    filter_upwards [hφφ'] with x hx
    rw [hx]
  have hsrc : ∀ x, srcPot k (fun z => √(Z z) * φ' z) x =
      srcPot k (fun z => √(Z z) * φ z) x := fun x => by
    unfold srcPot
    refine integral_congr_ae ?_
    filter_upwards [hφφ'] with z hz
    rw [hz]
  have e1 : ∫ x, φ x ^ 2 / H x = ∫ x, φ' x ^ 2 / H x :=
    integral_congr_ae (by filter_upwards [hφφ'] with x hx; rw [hx])
  have e2 : ∫ x, φ x ^ 2 = ∫ x, φ' x ^ 2 :=
    integral_congr_ae (by filter_upwards [hφφ'] with x hx; rw [hx])
  have e3 : ∫ x, √(Z x) * φ x * srcPot k (fun z => √(Z z) * φ z) x =
      ∫ x, √(Z x) * φ' x * srcPot k (fun z => √(Z z) * φ' z) x := by
    refine integral_congr_ae ?_
    filter_upwards [hφφ'] with x hx
    rw [hx, hsrc]
  rw [e1, e2, e3]
  refine le_trans ?_
    (inner_gap_of_measurable hγ hZ hHm hH0 hHeq hs ha2 hk hk1 hφ'm hφ'2 hφ'a hσ')
  have hℓ : 10 ≤ Real.log (1 / s) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hs hs₀
    rw [Real.log_exp] at this
    linarith
  have h4s : 4 * s ≤ 1 := by
    have h1 := Real.add_one_le_exp (10 : ℝ)
    have h2 : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos (-10)
    nlinarith
  have hK : Real.log (1 / s) - 4 ≤ besselK0 (4 * s) := by
    have h := LTFixedRank.log_inv_sub_one_le_besselK0 (by positivity : (0 : ℝ) < 4 * s)
    rw [Real.log_inv, Real.log_mul (by norm_num) hs.ne'] at h
    rw [one_div, Real.log_inv]
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hc : (4 * π)⁻¹ * Real.log (1 / s) ≤ (2 * π)⁻¹ * (besselK0 (4 * s) - 4 * s) := by
    have e : (4 * π)⁻¹ = (2 * π)⁻¹ * 2⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM0 : 0 ≤ ∫ z in ball y₀ (2 * s), Z z * H z :=
    setIntegral_nonneg measurableSet_ball fun z _ => mul_nonneg (hZ.nonneg z) (hH0 z).le
  have hN0 : 0 ≤ ∫ x, φ' x ^ 2 / H x :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (hH0 x).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM0) hN0

end LTSmallExp.Disks
