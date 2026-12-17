import LTSmallExp.Comparison.TraceExp.ElimCountFree
import LTSmallExp.Comparison.TraceExp.ElimColOps
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# Section 9: domination of resolvents by the free kernel

(paper, lines 1594–1600.) At real momentum `u > 0` the free resolvent `G(u²) = (−Δ + u²)⁻¹` on
`L²(ℝ²; ℂ)` is convolution with the kernel `G_u = (2π)⁻¹K₀(u|·|) ≥ 0`: split
`h = Re h + i Im h` and use `freeResC_complexL2_of_pos`, `resolvent_zero_ae_eq`. As `G_u ∈ L²`,
`G_u(x − ·) h` is integrable for every `x`. Positivity of the kernel gives `|G(t) f| ≤ Re G(t) g`
almost everywhere whenever `|f| ≤ Re g` almost everywhere.

*Domination.* Let `v = G(s)(h − q v)` with `0 ≤ q ≤ b` and `a = Re s > 0`. For `0 < δ < a` and
`M = |b| + (Im s)²/δ`, the resolvent identity `G(s) = G(a + M) + (a + M − s) G(a + M) G(s)` gives
`v = G(a + M)(h + m v)` with `m = a + M − s − q`, `|m| ≤ M + δ < a + M`. The Picard iterates
`v₀ = 0`, `v_{n+1} = G(a + M)(h + m v_n)` converge to `v` in `L²` (ratio `(M + δ)/(a + M)`), and
`|v_n| ≤ Re W` by induction, where `W = G(a − δ)|h| = G(a + M)(|h| + (M + δ) W)`. A subsequence
converges almost everywhere, so `|v| ≤ Re G(a − δ)|h|`; and `G(a − δ)|h| → G(a)|h|` in `L²` as
`δ → 0`.

## Main statements
* `freeResC_ofReal_sq_ae`: `G(u²) h = G_u * h` almost everywhere.
* `norm_le_of_resolventEq`: `|v| ≤ G_{√(Re s)} * |h|` almost everywhere.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C freeKernel complexL2)

namespace BandDataDom

/-! ### Real and imaginary parts -/

/-- The imaginary part `L²(ℝ²; ℂ) → L²(ℝ²; ℝ)`. -/
def imL2 : L2C →L[ℝ] L2 := ContinuousLinearMap.compLpL 2 volume Complex.imCLM

theorem coeFn_reL2 (f : L2C) : (reL2 f : Plane → ℝ) =ᵐ[volume] fun x => (f x).re :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem coeFn_imL2 (f : L2C) : (imL2 f : Plane → ℝ) =ᵐ[volume] fun x => (f x).im :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem coeFn_cplx (u v : L2) :
    ((complexL2 u + Complex.I • complexL2 v : L2C) : Plane → ℂ) =ᵐ[volume]
      fun x => (u x : ℂ) + Complex.I * (v x : ℂ) := by
  filter_upwards [Lp.coeFn_add (complexL2 u) (Complex.I • complexL2 v),
    Lp.coeFn_smul Complex.I (complexL2 v), LTFixedRank.coeFn_complexL2 u,
    LTFixedRank.coeFn_complexL2 v] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

theorem cplx_re_im (f : L2C) : complexL2 (reL2 f) + Complex.I • complexL2 (imL2 f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cplx (reL2 f) (imL2 f), coeFn_reL2 f, coeFn_imL2 f] with x h1 h2 h3
  rw [h1, h2, h3, mul_comm]
  exact Complex.re_add_im (f x)

/-! ### Integrability against the kernel -/

theorem memLp_freeKernel_sub {u : ℝ} (hu : 0 < u) (x : Plane) :
    MemLp (fun y => freeKernel u (x - y)) 2 volume := by
  have e : (fun y => freeKernel u (x - y)) = fun y => freeKernel u (y - x) :=
    funext fun y => LTFixedRank.freeKernel_sub_comm u x y
  rw [e]
  exact LTFixedRank.memLp_freeKernel_shift hu x

theorem integrable_freeKernel_mul {u : ℝ} (hu : 0 < u) (x : Plane) {f : Plane → ℝ}
    (hf : MemLp f 2 volume) : Integrable (fun y => freeKernel u (x - y) * f y) volume :=
  (memLp_freeKernel_sub hu x).integrable_mul hf

theorem integrable_freeKernel_mulC {u : ℝ} (hu : 0 < u) (x : Plane) {f : Plane → ℂ}
    (hf : MemLp f 2 volume) :
    Integrable (fun y => (freeKernel u (x - y) : ℂ) * f y) volume :=
  ((memLp_freeKernel_sub hu x).ofReal (K := ℂ)).integrable_mul hf

theorem re_integral_freeKernel_mul {u : ℝ} (hu : 0 < u) (x : Plane) {f : Plane → ℂ}
    (hf : MemLp f 2 volume) :
    (∫ y, (freeKernel u (x - y) : ℂ) * f y).re = ∫ y, freeKernel u (x - y) * (f y).re := by
  rw [← RCLike.re_to_complex, ← integral_re (integrable_freeKernel_mulC hu x hf)]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

theorem im_integral_freeKernel_mul {u : ℝ} (hu : 0 < u) (x : Plane) {f : Plane → ℂ}
    (hf : MemLp f 2 volume) :
    (∫ y, (freeKernel u (x - y) : ℂ) * f y).im = ∫ y, freeKernel u (x - y) * (f y).im := by
  rw [← RCLike.im_to_complex, ← integral_im (integrable_freeKernel_mulC hu x hf)]
  simp only [RCLike.im_to_complex, Complex.im_ofReal_mul]

end BandDataDom

open BandDataDom in
/-- At real momentum `u > 0`, `G(u²)` acts on complex `L²` by convolution with the real kernel
`(2π)⁻¹K₀(u|·|)`. -/
theorem freeResC_ofReal_sq_ae {u : ℝ} (hu : 0 < u) (h : L2C) :
    (freeResC ((u ^ 2 : ℝ) : ℂ) h : Plane → ℂ) =ᵐ[volume]
      fun x => ∫ y, (freeKernel u (x - y) : ℂ) * h y := by
  set R := LTFixedRank.resolvent 0 u
  have e : freeResC ((u ^ 2 : ℝ) : ℂ) h =
      complexL2 (R (reL2 h)) + Complex.I • complexL2 (R (imL2 h)) := by
    conv_lhs => rw [← cplx_re_im h]
    rw [map_add, map_smul, freeResC_complexL2_of_pos hu, freeResC_complexL2_of_pos hu]
  rw [e]
  filter_upwards [coeFn_cplx (R (reL2 h)) (R (imL2 h)), resolvent_zero_ae_eq hu (reL2 h),
    resolvent_zero_ae_eq hu (imL2 h)] with x h1 h2 h3
  rw [h1, h2, h3]
  have hre : ∫ y, freeKernel u (x - y) * reL2 h y = ∫ y, freeKernel u (x - y) * (h y).re :=
    integral_congr_ae (by filter_upwards [coeFn_reL2 h] with y hy; rw [hy])
  have him : ∫ y, freeKernel u (x - y) * imL2 h y = ∫ y, freeKernel u (x - y) * (h y).im :=
    integral_congr_ae (by filter_upwards [coeFn_imL2 h] with y hy; rw [hy])
  apply Complex.ext
  · rw [re_integral_freeKernel_mul hu x (Lp.memLp h), ← hre]
    simp
  · rw [im_integral_freeKernel_mul hu x (Lp.memLp h), ← him]
    simp

namespace BandDataDom

/-! ### Positivity -/

theorem freeResC_ofReal_ae {t : ℝ} (ht : 0 < t) (h : L2C) :
    (freeResC (t : ℂ) h : Plane → ℂ) =ᵐ[volume]
      fun x => ∫ y, (freeKernel (Real.sqrt t) (x - y) : ℂ) * h y := by
  have e := freeResC_ofReal_sq_ae (Real.sqrt_pos.2 ht) h
  rwa [Real.sq_sqrt ht.le] at e

/-- Positivity of the kernel: `|f| ≤ Re g` implies `|G(t) f| ≤ Re G(t) g`. -/
theorem norm_freeResC_apply_le {t : ℝ} (ht : 0 < t) {f g : L2C}
    (hfg : ∀ᵐ y ∂volume, ‖f y‖ ≤ (g y).re) :
    ∀ᵐ x ∂volume, ‖freeResC (t : ℂ) f x‖ ≤ (freeResC (t : ℂ) g x).re := by
  have hu : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  filter_upwards [freeResC_ofReal_ae ht f, freeResC_ofReal_ae ht g] with x h1 h2
  rw [h1, h2, re_integral_freeKernel_mul hu x (Lp.memLp g)]
  calc ‖∫ y, (freeKernel (Real.sqrt t) (x - y) : ℂ) * f y‖
      ≤ ∫ y, ‖(freeKernel (Real.sqrt t) (x - y) : ℂ) * f y‖ := norm_integral_le_integral_norm _
    _ = ∫ y, freeKernel (Real.sqrt t) (x - y) * ‖f y‖ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (LTFixedRank.freeKernel_nonneg _ _)]
    _ ≤ ∫ y, freeKernel (Real.sqrt t) (x - y) * (g y).re := by
        refine integral_mono_ae (integrable_freeKernel_mul hu x (Lp.memLp f).norm)
          (integrable_freeKernel_mul hu x (Lp.memLp g).re) ?_
        filter_upwards [hfg] with y hy
        exact mul_le_mul_of_nonneg_left hy (LTFixedRank.freeKernel_nonneg _ _)

/-- Pointwise closed conditions pass to `L²` limits. -/
theorem ae_mem_of_tendsto {F : ℕ → L2C} {G : L2C} (hF : Tendsto F atTop (𝓝 G))
    {S : Plane → Set ℂ} (hS : ∀ x, IsClosed (S x)) (h : ∀ n, ∀ᵐ x ∂volume, F n x ∈ S x) :
    ∀ᵐ x ∂volume, G x ∈ S x := by
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 h] with x hx hall
  exact (hS x).mem_of_tendsto hx (Eventually.of_forall fun i => hall (ns i))

/-- `|h|` as an element of `L²(ℝ²; ℂ)`. -/
def absL2C (h : L2C) : L2C :=
  MemLp.toLp (fun y => ((‖h y‖ : ℝ) : ℂ)) ((Lp.memLp h).norm.ofReal (K := ℂ))

theorem coeFn_absL2C (h : L2C) :
    (absL2C h : Plane → ℂ) =ᵐ[volume] fun y => ((‖h y‖ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

/-! ### Fixed points -/

theorem norm_freeResC_ofReal_le {t : ℝ} (ht : 0 < t) : ‖freeResC (t : ℂ)‖ ≤ 1 / t := by
  have e := norm_freeResC_le (s := (t : ℂ)) (by rwa [Complex.ofReal_re])
  rwa [Complex.ofReal_re] at e

theorem freeResC_sub_freeResC_apply {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) (f : L2C) :
    freeResC s f - freeResC t f = (t - s) • freeResC s (freeResC t f) := by
  have e := congrArg (fun T : L2C →L[ℂ] L2C => T f) (freeResC_sub_freeResC hs ht)
  simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] using e

/-- Fixed-point domination: if `v = G(t)(h + B v)` with `|B f| ≤ β |f|` pointwise and
`0 ≤ β < t`, then `|v| ≤ Re G(t − β)|h|`. -/
theorem norm_le_of_fixedPoint {t β : ℝ} (hβ : 0 ≤ β) (hβt : β < t) {B : L2C →L[ℂ] L2C}
    (hB : ∀ f : L2C, ∀ᵐ y ∂volume, ‖B f y‖ ≤ β * ‖f y‖) {h v : L2C}
    (hv : v = freeResC (t : ℂ) (h + B v)) :
    ∀ᵐ x ∂volume, ‖v x‖ ≤ (freeResC ((t - β : ℝ) : ℂ) (absL2C h) x).re := by
  have ht : 0 < t := hβ.trans_lt hβt
  have htβ : 0 < t - β := sub_pos.2 hβt
  set G := freeResC (t : ℂ) with hG
  set w := freeResC ((t - β : ℝ) : ℂ) (absL2C h) with hw_def
  have hw : w = G (absL2C h + (β : ℂ) • w) := by
    have e := freeResC_sub_freeResC_apply (s := (t : ℂ)) (t := ((t - β : ℝ) : ℂ))
      (by rwa [Complex.ofReal_re]) (by rwa [Complex.ofReal_re]) (absL2C h)
    have hc : ((t - β : ℝ) : ℂ) - (t : ℂ) = -(β : ℂ) := by push_cast; ring
    rw [hc, neg_smul, ← hG, ← hw_def] at e
    rw [map_add, map_smul]
    calc w = G (absL2C h) - (G (absL2C h) - w) := by abel
      _ = _ := by rw [e]; abel
  let P : ℕ → L2C := fun n => Nat.rec 0 (fun _ p => G (h + B p)) n
  have hP0 : P 0 = 0 := rfl
  have hPs : ∀ n, P (n + 1) = G (h + B (P n)) := fun n => rfl
  have hbound : ∀ n, ∀ᵐ x ∂volume, ‖P n x‖ ≤ (w x).re := by
    intro n
    induction n with
    | zero =>
      have e := norm_freeResC_apply_le htβ (f := 0) (g := absL2C h) (by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane), coeFn_absL2C h] with y h1 h2
        rw [h1, h2, Pi.zero_apply, norm_zero, Complex.ofReal_re]
        exact norm_nonneg _)
      rwa [map_zero] at e
    | succ n ih =>
      rw [hPs, hw]
      refine norm_freeResC_apply_le ht ?_
      filter_upwards [Lp.coeFn_add h (B (P n)), Lp.coeFn_add (absL2C h) ((β : ℂ) • w),
        Lp.coeFn_smul (β : ℂ) w, coeFn_absL2C h, hB (P n), ih] with y h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, Pi.smul_apply, h4, smul_eq_mul,
        Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      calc ‖h y + B (P n) y‖ ≤ ‖h y‖ + ‖B (P n) y‖ := norm_add_le _ _
        _ ≤ ‖h y‖ + β * (w y).re := by
          gcongr
          exact h5.trans (mul_le_mul_of_nonneg_left h6 hβ)
  have hstep : ∀ n, ‖v - P (n + 1)‖ ≤ β / t * ‖v - P n‖ := by
    intro n
    have e : v - P (n + 1) = G (B (v - P n)) := by
      conv_lhs => rw [hv]
      rw [hPs, ← map_sub, map_sub B, add_sub_add_left_eq_sub]
    rw [e]
    calc ‖G (B (v - P n))‖ ≤ ‖G‖ * ‖B (v - P n)‖ := G.le_opNorm _
      _ ≤ (1 / t) * (β * ‖v - P n‖) := by
        gcongr
        · exact norm_freeResC_ofReal_le ht
        · exact Lp.norm_le_mul_norm_of_ae_le_mul (hB _)
      _ = β / t * ‖v - P n‖ := by ring
  have hgeom : ∀ n, ‖v - P n‖ ≤ (β / t) ^ n * ‖v‖ := by
    intro n
    induction n with
    | zero => rw [hP0, sub_zero, pow_zero, one_mul]
    | succ n ih =>
      calc ‖v - P (n + 1)‖ ≤ β / t * ‖v - P n‖ := hstep n
        _ ≤ β / t * ((β / t) ^ n * ‖v‖) := by gcongr
        _ = (β / t) ^ (n + 1) * ‖v‖ := by ring
  have hconv : Tendsto P atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_sub_rev _ _).le.trans (hgeom n))
      ?_
    have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hβ ht.le)
      ((div_lt_one ht).2 hβt)
    simpa using hr.mul_const ‖v‖
  exact ae_mem_of_tendsto (S := fun x => {z | ‖z‖ ≤ (w x).re}) hconv
    (fun x => isClosed_le continuous_norm continuous_const) hbound

/-! ### Complex momentum -/

/-- `|M + Re s − s − r| ≤ M + δ` for `0 ≤ r ≤ 2M` and `(Im s)² ≤ 2Mδ`. -/
theorem norm_shift_sub_le {s : ℂ} {M δ r : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M) (hr0 : 0 ≤ r)
    (hrM : r ≤ 2 * M) (hM : s.im ^ 2 ≤ 2 * M * δ) :
    ‖((s.re + M : ℝ) : ℂ) - s - (r : ℂ)‖ ≤ M + δ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  nlinarith [mul_nonneg hr0 (sub_nonneg.2 hrM), sq_nonneg δ]

/-- `|v| ≤ Re G(Re s − δ)|h|` for `0 < δ < Re s`. -/
theorem norm_le_of_resolventEq_sub {s : ℂ} {q : Plane → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) {b : ℝ} (hqb : ∀ y, q y ≤ b) {h v : L2C}
    (hv : v = freeResC s (h - mulL2C (fun y => (q y : ℂ)) v)) {δ : ℝ} (hδ : 0 < δ)
    (hδs : δ < s.re) :
    ∀ᵐ x ∂volume, ‖v x‖ ≤ (freeResC ((s.re - δ : ℝ) : ℂ) (absL2C h) x).re := by
  have hs : 0 < s.re := hδ.trans hδs
  set M : ℝ := |b| + s.im ^ 2 / δ with hM
  have hM0 : 0 ≤ M := by positivity
  have hbM : |b| ≤ M := le_add_of_nonneg_right (by positivity)
  have hMδ : s.im ^ 2 ≤ 2 * M * δ := by
    have e : M * δ = |b| * δ + s.im ^ 2 := by
      rw [hM, add_mul, div_mul_cancel₀ _ hδ.ne']
    nlinarith [abs_nonneg b, sq_nonneg s.im]
  set m : Plane → ℂ := fun y => ((s.re + M : ℝ) : ℂ) - s - (q y : ℂ) with hm
  have hmm : Measurable m := measurable_const.sub (Complex.measurable_ofReal.comp hq)
  have hmb : ∀ y, ‖m y‖ ≤ M + δ := fun y =>
    norm_shift_sub_le hδ hM0 (hq0 y) (by linarith [hqb y, le_abs_self b]) hMδ
  have hqm : Measurable fun y => (q y : ℂ) := Complex.measurable_ofReal.comp hq
  have hqbd : ∀ y, ‖(q y : ℂ)‖ ≤ b := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hq0 y)]
    exact hqb y
  have hB : ∀ f : L2C, ∀ᵐ y ∂volume, ‖mulL2C m f y‖ ≤ (M + δ) * ‖f y‖ := fun f => by
    filter_upwards [coeFn_mulL2C hmm hmb f] with y hy
    rw [hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (hmb y) (norm_nonneg _)
  have hv' : v = freeResC ((s.re + M : ℝ) : ℂ) (h + mulL2C m v) := by
    set k := h - mulL2C (fun y => (q y : ℂ)) v with hk_def
    set G := freeResC ((s.re + M : ℝ) : ℂ) with hG
    have e := freeResC_sub_freeResC_apply (s := ((s.re + M : ℝ) : ℂ)) (t := s)
      (by rw [Complex.ofReal_re]; positivity) hs k
    rw [← hv, ← hG] at e
    have hk : h + mulL2C m v = k + (((s.re + M : ℝ) : ℂ) - s) • v := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add h (mulL2C m v), coeFn_mulL2C hmm hmb v,
        Lp.coeFn_add k ((((s.re + M : ℝ) : ℂ) - s) • v),
        Lp.coeFn_sub h (mulL2C (fun y => (q y : ℂ)) v), coeFn_mulL2C hqm hqbd v,
        Lp.coeFn_smul (((s.re + M : ℝ) : ℂ) - s) v] with y h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, h3, Pi.add_apply, hk_def, h4, Pi.sub_apply, h5, h6,
        Pi.smul_apply, smul_eq_mul, hm]
      ring
    rw [hk, map_add, map_smul]
    calc v = G k - (G k - v) := by abel
      _ = _ := by rw [e, ← neg_sub ((s.re + M : ℝ) : ℂ) s, neg_smul, sub_neg_eq_add]
  have e := norm_le_of_fixedPoint (t := s.re + M) (β := M + δ) (by positivity) (by linarith)
    hB hv'
  rwa [show s.re + M - (M + δ) = s.re - δ by ring] at e

end BandDataDom

open BandDataDom in
/-- Domination: if `v = G(s)(h − q v)` with `q ≥ 0` bounded measurable and `Re s > 0`, then
`|v| ≤ G(Re s)|h|` almost everywhere. -/
theorem norm_le_of_resolventEq {s : ℂ} (hs : 0 < s.re) {q : Plane → ℝ} (hq : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) {b : ℝ} (hqb : ∀ y, q y ≤ b) {h v : L2C}
    (hv : v = freeResC s (h - mulL2C (fun y => (q y : ℂ)) v)) :
    ∀ᵐ x ∂volume, ‖(v : Plane → ℂ) x‖ ≤
      ∫ y, freeKernel (Real.sqrt s.re) (x - y) * ‖(h : Plane → ℂ) y‖ := by
  set a := s.re
  set δn : ℕ → ℝ := fun n => a / (2 * ((n : ℝ) + 1)) with hδn_def
  have hδn : ∀ n, 0 < δn n := fun n => by positivity
  have hδn2 : ∀ n, δn n ≤ a / 2 := fun n => by
    rw [hδn_def]
    refine div_le_div_of_nonneg_left hs.le (by norm_num) ?_
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have hconv : Tendsto (fun n : ℕ => freeResC ((a - δn n : ℝ) : ℂ) (absL2C h)) atTop
      (𝓝 (freeResC (a : ℂ) (absL2C h))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (g := fun n : ℕ => ‖absL2C h‖ / a * (1 / ((n : ℝ) + 1))) ?_
    · have htn : 0 < a - δn n := by linarith [hδn2 n]
      rw [freeResC_sub_freeResC_apply (by rwa [Complex.ofReal_re]) (by rwa [Complex.ofReal_re]),
        norm_smul, ← Complex.ofReal_sub, sub_sub_cancel, Complex.norm_real,
        Real.norm_of_nonneg (hδn n).le]
      have h2 : ‖freeResC ((a - δn n : ℝ) : ℂ) (freeResC (a : ℂ) (absL2C h))‖ ≤
          1 / (a - δn n) * (1 / a * ‖absL2C h‖) := by
        refine ((freeResC _).le_opNorm _).trans ?_
        gcongr
        · exact norm_freeResC_ofReal_le htn
        · exact ((freeResC _).le_opNorm _).trans (by gcongr; exact norm_freeResC_ofReal_le hs)
      have h3 : 1 / (a - δn n) ≤ 2 / a := by
        rw [div_le_div_iff₀ htn hs]
        linarith [hδn2 n]
      calc δn n * ‖freeResC ((a - δn n : ℝ) : ℂ) (freeResC (a : ℂ) (absL2C h))‖
          ≤ δn n * (2 / a * (1 / a * ‖absL2C h‖)) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = ‖absL2C h‖ / a * (1 / ((n : ℝ) + 1)) := by
            rw [hδn_def]
            field_simp
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (‖absL2C h‖ / a)
  have hlim := ae_mem_of_tendsto (S := fun x => {z | ‖v x‖ ≤ z.re}) hconv
    (fun x => isClosed_le continuous_const Complex.continuous_re)
    (fun n => norm_le_of_resolventEq_sub hq hq0 hqb hv (hδn n) (by linarith [hδn2 n]))
  have hu : 0 < Real.sqrt a := Real.sqrt_pos.2 hs
  filter_upwards [hlim, freeResC_ofReal_ae hs (absL2C h)] with x h1 h2
  rw [h2, re_integral_freeKernel_mul hu x (Lp.memLp _)] at h1
  refine h1.trans_eq (integral_congr_ae ?_)
  filter_upwards [coeFn_absL2C h] with y hy
  rw [hy, Complex.ofReal_re]

end LTSmallExp.Comparison
