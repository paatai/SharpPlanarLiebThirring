import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Local.Separation.ResForm.Operator

/-!
# The free resolvent at complex momenta as an integral operator

For `|Im k| < Re k` the free resolvent `G(k²) = (-Δ + k²)⁻¹` on `L²(ℝ²; ℂ)`, defined as a Fourier
multiplier (`freeResC`), is the integral operator with the kernel `G_k(x - y)`,
`G_k(v) = K₀(k|v|)/(2π)`. Both sides are holomorphic in `k` in operator norm on the sector
`|Im k| < Re k` (the Fourier side by the resolvent identity, the kernel side by the Taylor bound
of `K₀`), and they agree for real `k > 0`; the sector is connected.

* `freeResC_sq_eq_kernelOpC`: `G(k²) = ∫ G_k(x - y) · dy` on the sector;
* `freeResC_sq_ae_eq_potC`: `G(k²) f = potC k f` almost everywhere.
-/

open MeasureTheory Metric Filter Topology Asymptotics ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2 L2C freeKernel KernelBound kernelOp complexL2)
open LTSmallExp.Local.ResForm (IsBoundedKernelC kernelOpC kernelApplyC kernelBound_const_mul
  norm_kernelOpC_le kernelOpC_ae_eq kernelOpC_sub kernelOpC_smul kernelOpC_ofReal ofRealL2 reL2
  imL2 ofRealL2_re_add_im re_gt_of_mem_ball)
open OneSiteBasic (sector isOpen_sector convex_sector)

/-- The free Green kernel `G_k(x - y)` at a complex momentum `k`. -/
def greenKer (k : ℂ) (x y : Plane) : ℂ := Local.ResForm.greenC k (x - y)

/-- The kernel `∂_k G_k(x - y)`. -/
def dgreenKer (k : ℂ) (x y : Plane) : ℂ := Local.ResForm.dgreenC k (x - y)

theorem greenC_eq_resForm (k : ℂ) (v : Plane) : greenC k v = Local.ResForm.greenC k v := by
  rw [greenC, Local.ResForm.greenC, div_eq_inv_mul]
  push_cast
  rfl

/-! ### Convolution kernels dominated by the real free kernel -/

theorem measurable_uncurry_sub {g : Plane → ℂ} (hg : Measurable g) :
    Measurable (Function.uncurry fun x y : Plane ↦ g (x - y)) :=
  hg.comp (measurable_fst.sub measurable_snd)

theorem isBoundedKernelC_sub {g : Plane → ℂ} (hg : Measurable g) {c u : ℝ} (hu : 0 < u)
    (hgc : ∀ v, ‖g v‖ ≤ c * freeKernel u v) :
    IsBoundedKernelC volume (fun x y : Plane ↦ g (x - y)) :=
  IsBoundedKernelC.of_le (measurable_uncurry_sub hg).aestronglyMeasurable
    (kernelBound_const_mul (LTFixedRank.kernelBound_freeKernel hu) c)
    (fun x y ↦ (hgc (x - y)).trans (le_abs_self _))

theorem norm_kernelOpC_sub_le {g : Plane → ℂ} (hg : Measurable g) {c u : ℝ} (hu : 0 < u)
    (hgc : ∀ v, ‖g v‖ ≤ c * freeKernel u v) :
    ‖kernelOpC volume (fun x y : Plane ↦ g (x - y))‖ ≤
      |c| * (∫⁻ x, ‖freeKernel u x‖ₑ).toNNReal := by
  have h := norm_kernelOpC_le (measurable_uncurry_sub hg).aestronglyMeasurable
    ((kernelBound_const_mul (LTFixedRank.kernelBound_freeKernel hu) c).mono fun x y ↦ by
      rw [abs_norm]; exact (hgc (x - y)).trans (le_abs_self _))
  simpa using h

theorem isBoundedKernelC_greenKer {k : ℂ} (hk : 0 < k.re) :
    IsBoundedKernelC volume (greenKer k) :=
  isBoundedKernelC_sub (Local.ResForm.measurable_greenC k) (c := 1) hk fun v ↦ by
    rw [one_mul]; exact Local.ResForm.norm_greenC_le k v

theorem isBoundedKernelC_dgreenKer {k : ℂ} (hk : 0 < k.re) :
    IsBoundedKernelC volume (dgreenKer k) :=
  isBoundedKernelC_sub (Local.ResForm.measurable_dgreenC k) (half_pos hk)
    (Local.ResForm.norm_dgreenC_le hk)

/-- The Taylor remainder of `k ↦ ∫ G_k(x - y) · dy` in operator norm. -/
theorem norm_kernelOpC_greenKer_taylor_le {k k' : ℂ} (hk : 0 < k.re)
    (hk' : k' ∈ ball k (k.re / 2)) :
    ‖kernelOpC volume (greenKer k') - kernelOpC volume (greenKer k) -
        (k' - k) • kernelOpC volume (dgreenKer k)‖ ≤
      16 / k.re ^ 2 * ‖k' - k‖ ^ 2 * (∫⁻ x, ‖freeKernel (k.re / 2) x‖ₑ).toNNReal := by
  have hk're : 0 < k'.re := by linarith [re_gt_of_mem_ball hk']
  have h1 := isBoundedKernelC_greenKer hk're
  have h2 := isBoundedKernelC_greenKer hk
  have h3 := isBoundedKernelC_dgreenKer hk
  have hg : Measurable fun v ↦ Local.ResForm.greenC k' v - Local.ResForm.greenC k v -
      (k' - k) * Local.ResForm.dgreenC k v :=
    ((Local.ResForm.measurable_greenC k').sub (Local.ResForm.measurable_greenC k)).sub
      (measurable_const.mul (Local.ResForm.measurable_dgreenC k))
  have e : kernelOpC volume (greenKer k') - kernelOpC volume (greenKer k) -
      (k' - k) • kernelOpC volume (dgreenKer k) =
      kernelOpC volume (fun x y : Plane ↦ (fun v ↦ Local.ResForm.greenC k' v -
        Local.ResForm.greenC k v - (k' - k) * Local.ResForm.dgreenC k v) (x - y)) := by
    rw [← kernelOpC_sub h1 h2, ← kernelOpC_smul _ h3, ← kernelOpC_sub (h1.sub h2) (h3.smul _)]
    rfl
  rw [e]
  refine (norm_kernelOpC_sub_le hg (half_pos hk)
    (Local.ResForm.norm_greenC_taylor_le hk hk')).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]

/-- Holomorphy of `k ↦ ∫ G_k(x - y) · dy` on `Re k > 0`, in operator norm. -/
theorem hasDerivAt_kernelOpC_greenKer {k : ℂ} (hk : 0 < k.re) :
    HasDerivAt (fun k ↦ kernelOpC volume (greenKer k)) (kernelOpC volume (dgreenKer k)) k := by
  set A : ℝ := 16 / k.re ^ 2 * (∫⁻ x, ‖freeKernel (k.re / 2) x‖ₑ).toNNReal
  have hA : 0 ≤ A := by positivity
  refine HasDerivAt.of_isLittleO (IsLittleO.of_bound fun ε hε ↦ ?_)
  have hδ : 0 < ε / (A + 1) := by positivity
  filter_upwards [ball_mem_nhds k (half_pos hk), ball_mem_nhds k hδ] with k' hk' hk''
  rw [mem_ball, dist_eq_norm] at hk''
  have h := norm_kernelOpC_greenKer_taylor_le hk hk'
  set t := ‖k' - k‖
  have ht : 0 ≤ t := norm_nonneg _
  have hAt : A * t ≤ ε := by
    calc A * t ≤ (A + 1) * t := by nlinarith
      _ ≤ (A + 1) * (ε / (A + 1)) := by gcongr
      _ = ε := by field_simp
  calc ‖kernelOpC volume (greenKer k') - kernelOpC volume (greenKer k) -
        (k' - k) • kernelOpC volume (dgreenKer k)‖ ≤ A * t * t := by
        refine h.trans (le_of_eq ?_); ring
    _ ≤ ε * t := mul_le_mul_of_nonneg_right hAt ht
    _ = ε * ‖k' - k‖ := rfl

/-! ### The Fourier side -/

/-- Holomorphy of `s ↦ G(s)` on `Re s > 0`, in operator norm, from the resolvent identity. -/
theorem hasDerivAt_freeResC {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt freeResC (-(freeResC s ∘L freeResC s)) s := by
  set A : ℝ := 2 / s.re ^ 3
  have hA : 0 ≤ A := by positivity
  refine HasDerivAt.of_isLittleO (IsLittleO.of_bound fun ε hε ↦ ?_)
  have hδ : 0 < ε / (A + 1) := by positivity
  filter_upwards [ball_mem_nhds s (half_pos hs), ball_mem_nhds s hδ] with s' hs' hs''
  rw [mem_ball, dist_eq_norm] at hs''
  have hs're : s.re / 2 < s'.re := re_gt_of_mem_ball hs'
  have hs'0 : 0 < s'.re := by linarith
  have h1 := freeResC_sub_freeResC hs'0 hs
  have h2 := freeResC_sub_freeResC hs hs'0
  have hR' : freeResC s' = freeResC s - (s' - s) • (freeResC s ∘L freeResC s') := by
    rw [← h2]; abel
  have key : freeResC s' ∘L freeResC s =
      freeResC s ∘L freeResC s - (s' - s) • ((freeResC s ∘L freeResC s') ∘L freeResC s) := by
    conv_lhs => rw [hR']
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
  have e : freeResC s' - freeResC s - (s' - s) • -(freeResC s ∘L freeResC s) =
      ((s' - s) * (s' - s)) • ((freeResC s ∘L freeResC s') ∘L freeResC s) := by
    rw [h1, key]; module
  have hn : ‖(freeResC s ∘L freeResC s') ∘L freeResC s‖ ≤ A := by
    calc ‖(freeResC s ∘L freeResC s') ∘L freeResC s‖
        ≤ (‖freeResC s‖ * ‖freeResC s'‖) * ‖freeResC s‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((1 / s.re) * (2 / s.re)) * (1 / s.re) := by
          gcongr
          · exact norm_freeResC_le hs
          · refine (norm_freeResC_le hs'0).trans ?_
            rw [div_le_div_iff₀ hs'0 hs]; linarith
          · exact norm_freeResC_le hs
      _ = A := by simp only [A]; field_simp
  set t := ‖s' - s‖
  have ht : 0 ≤ t := norm_nonneg _
  have hAt : A * t ≤ ε := by
    calc A * t ≤ (A + 1) * t := by nlinarith
      _ ≤ (A + 1) * (ε / (A + 1)) := by gcongr
      _ = ε := by field_simp
  rw [e, norm_smul, norm_mul]
  calc t * t * ‖(freeResC s ∘L freeResC s') ∘L freeResC s‖ ≤ t * t * A := by gcongr
    _ = A * t * t := by ring
    _ ≤ ε * t := mul_le_mul_of_nonneg_right hAt ht
    _ = ε * ‖s' - s‖ := rfl

theorem re_pos_of_mem_sector {k : ℂ} (hk : k ∈ sector) : 0 < k.re :=
  OneSiteBasic.sector_re_pos hk

theorem re_sq_pos_of_mem_sector {k : ℂ} (hk : k ∈ sector) : 0 < (k ^ 2).re :=
  OneSiteBasic.sector_sq_re_pos hk

theorem ofReal_mem_sector {u : ℝ} (hu : 0 < u) : (u : ℂ) ∈ sector := by
  simp [sector, hu]

/-! ### Real momenta -/

theorem freeResC_ofReal_sq {u : ℝ} (hu : 0 < u) :
    freeResC ((u : ℂ) ^ 2) = kernelOpC volume (greenKer u) := by
  have e : greenKer (u : ℂ) = fun x y ↦ ((freeKernel u (x - y) : ℝ) : ℂ) := by
    funext x y; exact Local.ResForm.greenC_ofReal u (x - y)
  have hb : IsBoundedKernelC volume (fun x y ↦ ((freeKernel u (x - y) : ℝ) : ℂ)) :=
    e ▸ isBoundedKernelC_greenKer (by simpa using hu)
  have hk : kernelOp volume (fun x y ↦ freeKernel u (x - y)) = LTFixedRank.resolvent 0 u :=
    LTFixedRank.Repulsive.kernelOp_gR hu
  have hs : (u : ℂ) ^ 2 = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  ext1 φ
  rw [e, kernelOpC_ofReal hb, hk]
  conv_lhs => rw [← ofRealL2_re_add_im φ]
  rw [map_add, map_smul, hs]
  exact congrArg₂ (· + ·) (freeResC_complexL2_of_pos hu _)
    (congrArg (Complex.I • ·) (freeResC_complexL2_of_pos hu _))

/-! ### The identity on the sector -/

theorem freeResC_sq_eq_kernelOpC {k : ℂ} (hk : k ∈ sector) :
    freeResC (k ^ 2) = kernelOpC volume (greenKer k) := by
  set H : ℂ → (L2C →L[ℂ] L2C) := fun k ↦ freeResC (k ^ 2) - kernelOpC volume (greenKer k)
  have hd : DifferentiableOn ℂ H sector := by
    intro k hk
    have h1 : HasDerivAt (fun k : ℂ ↦ freeResC (k ^ 2))
        ((2 * k) • -(freeResC (k ^ 2) ∘L freeResC (k ^ 2))) k := by
      have hsq : HasDerivAt (fun k : ℂ ↦ k ^ 2) (2 * k) k := by
        simpa using hasDerivAt_pow 2 k
      exact (hasDerivAt_freeResC (re_sq_pos_of_mem_sector hk)).scomp k hsq
    exact (h1.sub (hasDerivAt_kernelOpC_greenKer (re_pos_of_mem_sector hk))).differentiableAt
      |>.differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_sector
  have h1 : (1 : ℂ) ∈ sector := by simpa using ofReal_mem_sector one_pos
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), H z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hεU ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h
      have : ((1 + ε / 2 : ℝ) : ℂ).re = (1 : ℂ).re := by rw [show ((1 + ε / 2 : ℝ) : ℂ) = 1 from h]
      simp at this
      linarith
    · simp only [H]
      rw [freeResC_ofReal_sq (by positivity), sub_self]
  have := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero convex_sector.isPreconnected h1
    hfreq hk
  exact sub_eq_zero.1 this

/-- **`G(k²) f = potC k f` almost everywhere** on the sector. -/
theorem freeResC_sq_ae_eq_potC {k : ℂ} (hk : k ∈ sector) {f : Plane → ℂ} (hf : MemLp f 2) :
    (freeResC (k ^ 2) (hf.toLp f) : Plane → ℂ) =ᵐ[volume] potC k f := by
  rw [freeResC_sq_eq_kernelOpC hk]
  filter_upwards [kernelOpC_ae_eq (isBoundedKernelC_greenKer (re_pos_of_mem_sector hk))
    (hf.toLp f)] with y hy
  rw [hy, kernelApplyC, potC]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with w hw
  rw [hw, greenKer, greenC_eq_resForm]

theorem exp_mem_sector_of_im_le {z : ℂ} (hz : |z.im| ≤ 7 / 10) : Complex.exp z ∈ sector := by
  simp only [sector, Set.mem_ofPred_eq, Complex.exp_re, Complex.exp_im, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have h1 := Real.abs_sin_le_abs (x := z.im)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have h3 : z.im ^ 2 ≤ (7 / 10) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  linarith

theorem exp_two_mul_eq_sq (z : ℂ) : Complex.exp (2 * z) = Complex.exp z ^ 2 := by
  rw [sq, ← Complex.exp_add, two_mul]

/-- `G(e^{2z}) f = potC (e^z) f` almost everywhere, for `|Im z| ≤ 7/10`. -/
theorem freeResC_exp_ae_eq_potC {z : ℂ} (hz : |z.im| ≤ 7 / 10) {f : Plane → ℂ}
    (hf : MemLp f 2) :
    (freeResC (Complex.exp (2 * z)) (hf.toLp f) : Plane → ℂ) =ᵐ[volume]
      potC (Complex.exp z) f := by
  rw [exp_two_mul_eq_sq]
  exact freeResC_sq_ae_eq_potC (exp_mem_sector_of_im_le hz) hf

end LTSmallExp.Comparison.Cubes
