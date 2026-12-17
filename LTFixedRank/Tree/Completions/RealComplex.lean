import Mathlib

/-!
# Real functions and real matrices seen in `ℂ`

* `hasDerivAt_of_eqOn_real`: a holomorphic `f` that agrees with a real function `g` on the real
  points of an open set has, at a real point, `deriv f t = deriv g t` (and `g` is differentiable).
* `finrank_ker_map_ofReal`: the complex nullity of a real matrix equals its real nullity.
* `re_star_dotProduct_mulVec_ofReal`: `Re (v* (A v)) = aᵀ A a + bᵀ A b` for a real matrix `A` and
  `v = a + i b`.
-/

open Complex
open scoped Matrix

noncomputable section

namespace LTFixedRank

theorem hasDerivAt_of_eqOn_real {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {t : ℝ} (ht : (t : ℂ) ∈ U)
    (hfg : ∀ s : ℝ, (s : ℂ) ∈ U → f s = g s) :
    HasDerivAt g (deriv f t).re t ∧ deriv f t = ((deriv f t).re : ℂ) := by
  have hd : HasDerivAt f (deriv f t) t :=
    ((hf t ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => f s) (deriv f t) t := hd.comp_ofReal
  have hev : (fun s : ℝ => f s) =ᶠ[nhds t] fun s : ℝ => ((g s : ℝ) : ℂ) := by
    have : ∀ᶠ s : ℝ in nhds t, (s : ℂ) ∈ U :=
      (continuous_ofReal.continuousAt (x := t)).preimage_mem_nhds (hU.mem_nhds ht)
    filter_upwards [this] with s hs using hfg s hs
  have h2 : HasDerivAt (fun s : ℝ => ((g s : ℝ) : ℂ)) (deriv f t) t := h1.congr_of_eventuallyEq hev.symm
  have hre := (reCLM.hasFDerivAt (x := ((g t : ℝ) : ℂ))).comp_hasDerivAt t h2
  have him := (imCLM.hasFDerivAt (x := ((g t : ℝ) : ℂ))).comp_hasDerivAt t h2
  simp only [Function.comp_def, reCLM_apply, ofReal_re, imCLM_apply, ofReal_im] at hre him
  have h0 : (deriv f t).im = 0 := (him.unique (hasDerivAt_const t (0 : ℝ))).symm ▸ rfl
  refine ⟨hre, ?_⟩
  apply Complex.ext <;> simp [h0]

theorem deriv_eq_of_eqOn_real {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {t : ℝ} (ht : (t : ℂ) ∈ U)
    (hfg : ∀ s : ℝ, (s : ℂ) ∈ U → f s = g s) : deriv f t = ((deriv g t : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hasDerivAt_of_eqOn_real hU hf ht hfg
  rw [h1.deriv, ← h2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem re_star_dotProduct_mulVec_ofReal (A : Matrix ι ι ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (A.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re =
      ∑ i, ∑ k, (v i).re * A i k * (v k).re + ∑ i, ∑ k, (v i).im * A i k * (v k).im := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
    re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_re, star_def, conj_re, conj_im, ofReal_re, ofReal_im, mul_im]
  ring

/-- The kernel of the complexified matrix, as a real vector space, is two copies of the real
kernel. -/
def kerComplexEquiv (A : Matrix ι ι ℝ) :
    (LinearMap.ker (Matrix.toLin' A) × LinearMap.ker (Matrix.toLin' A)) ≃ₗ[ℝ]
      LinearMap.ker (Matrix.toLin' (A.map (fun x : ℝ => (x : ℂ)))) where
  toFun p := ⟨fun i => ((p.1 : ι → ℝ) i : ℂ) + ((p.2 : ι → ℝ) i : ℂ) * I, by
    have h1 := p.1.2; have h2 := p.2.2
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at h1 h2
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext i
    have e1 := congrFun h1 i; have e2 := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e1 e2 ⊢
    simp only [Matrix.map_apply, mul_add, Finset.sum_add_distrib]
    have : ∑ x, (A i x : ℂ) * ((p.1 : ι → ℝ) x : ℂ) = ((∑ x, A i x * (p.1 : ι → ℝ) x : ℝ) : ℂ) := by
      push_cast; rfl
    have h' : ∑ x, (A i x : ℂ) * (((p.2 : ι → ℝ) x : ℂ) * I) =
        ((∑ x, A i x * (p.2 : ι → ℝ) x : ℝ) : ℂ) * I := by
      push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this, h', e1, e2]; simp⟩
  invFun z := (⟨fun i => ((z : ι → ℂ) i).re, by
      have h := z.2
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at h
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
      funext i
      have e := congrArg Complex.re (congrFun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, re_sum, mul_re,
        ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at e ⊢
      exact e⟩,
    ⟨fun i => ((z : ι → ℂ) i).im, by
      have h := z.2
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at h
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
      funext i
      have e := congrArg Complex.im (congrFun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, im_sum, mul_im,
        ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at e ⊢
      exact e⟩)
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext i
    apply Complex.ext <;> simp
  map_add' p q := by
    ext i; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]
    push_cast; ring
  map_smul' r p := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, Complex.real_smul]; push_cast; ring

/-- The complex nullity of a real matrix equals its real nullity. -/
theorem finrank_ker_map_ofReal (A : Matrix ι ι ℝ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A.map (fun x : ℝ => (x : ℂ))))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) := by
  have h1 := (kerComplexEquiv A).finrank_eq
  rw [Module.finrank_prod] at h1
  have h2 : Module.finrank ℝ
      (LinearMap.ker (Matrix.toLin' (A.map (fun x : ℝ => (x : ℂ))))) =
      2 * Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A.map (fun x : ℝ => (x : ℂ))))) := by
    rw [← Complex.finrank_real_complex]
    exact (Module.finrank_mul_finrank ℝ ℂ _).symm
  omega

end LTFixedRank
