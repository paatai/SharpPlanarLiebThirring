import LTFixedRank.Tree.Terminal.RelDeriv

/-!
# The separate scalars near the real axis (paper §6.4, first paragraph)

From `f(ℓ) = 0`, real values on the real axis, slope `|f' - 1| ≤ ε` on the real axis and
`|f''| ≤ C` on the strip: on the thin strip `|im z| ≤ y₁ = min (β/4) (1/(8C))`,
`|f(z)| ≥ |z - ℓ| / 4` ("expansion at `Re z` and the real slope"), and
`α = f / (z - ℓ)` (`dslope f ℓ`) satisfies `1/4 ≤ |α| ≤ 2`, `|α - 1| ≤ ε` and `α` real on the
real axis, `|α'| ≤ 2 / y₁` on the real axis.
-/

open Complex Set Metric Filter
open scoped Topology

noncomputable section

namespace LTFixedRank

/-- The thin closed strip `{-β < re z < B + β, |im z| ≤ y₁}`. -/
def thinStrip (B β y₁ : ℝ) : Set ℂ := {z | -β < z.re ∧ z.re < B + β ∧ |z.im| ≤ y₁}

lemma convex_termStrip (B β : ℝ) : Convex ℝ (termStrip B β) := by
  have : termStrip B β = {z : ℂ | -β < z.re} ∩ {z | z.re < B + β} ∩ {z | z.im < β} ∩
      {z | -β < z.im} := by
    ext z; simp only [termStrip, mem_setOf_eq, mem_inter_iff, abs_lt]; tauto
  rw [this]
  exact (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (convex_halfSpace_im_lt _)).inter (convex_halfSpace_im_gt _)

lemma convex_thinStrip (B β y₁ : ℝ) : Convex ℝ (thinStrip B β y₁) := by
  have : thinStrip B β y₁ = {z : ℂ | -β < z.re} ∩ {z | z.re < B + β} ∩ {z | z.im ≤ y₁} ∩
      {z | -y₁ ≤ z.im} := by
    ext z; simp only [thinStrip, mem_setOf_eq, mem_inter_iff, abs_le]; tauto
  rw [this]
  exact (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (convex_halfSpace_im_le _)).inter (convex_halfSpace_im_ge _)

lemma thinStrip_subset {B β y₁ : ℝ} (hy₁ : y₁ < β) : thinStrip B β y₁ ⊆ termStrip B β :=
  fun z ⟨h1, h2, h3⟩ => ⟨h1, h2, lt_of_le_of_lt h3 hy₁⟩

/-- The data of one separate scalar. -/
structure SiteHyp (B β C ε : ℝ) (f : ℂ → ℂ) (ℓ : ℝ) : Prop where
  ell_mem : 0 ≤ ℓ ∧ ℓ ≤ B
  an : DifferentiableOn ℂ f (termStrip B β)
  real : ∀ t : ℝ, (t : ℂ) ∈ termStrip B β → (f t).im = 0
  zero : f ℓ = 0
  slope : ∀ t : ℝ, (t : ℂ) ∈ termStrip B β → ‖deriv f t - 1‖ ≤ ε
  curv : ∀ z ∈ termStrip B β, ‖deriv (deriv f) z‖ ≤ C

namespace SiteHyp

variable {B β C ε : ℝ} {f : ℂ → ℂ} {ℓ : ℝ} (h : SiteHyp B β C ε f ℓ)
include h

lemma ell_mem_strip (hβ : 0 < β) : ((ℓ : ℝ) : ℂ) ∈ termStrip B β := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [h.ell_mem.1, h.ell_mem.2]

lemma deriv_lipschitz (hβ : 0 < β) {z w : ℂ} (hz : z ∈ termStrip B β) (hw : w ∈ termStrip B β) :
    ‖deriv f z - deriv f w‖ ≤ C * ‖z - w‖ := by
  have hd := h.an.deriv (isOpen_termStrip B β)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt ((isOpen_termStrip B β).mem_nhds hx)) h.curv
    (convex_termStrip B β) hw hz

/-- The real-axis expansion: `|f(t) - (t - ℓ)| ≤ ε |t - ℓ|`. -/
lemma real_expansion (hβ : 0 < β) {t : ℝ} (ht : (t : ℂ) ∈ termStrip B β) :
    ‖f t - (t - ℓ)‖ ≤ ε * |t - ℓ| := by
  set s := {w : ℂ | w.im = 0} ∩ termStrip B β
  have hs : Convex ℝ s := by
    have : Convex ℝ {w : ℂ | w.im = 0} := by
      intro x hx y hy a b _ _ _
      simp only [mem_setOf_eq] at hx hy ⊢
      simp [hx, hy]
    exact this.inter (convex_termStrip B β)
  set ψ : ℂ → ℂ := fun w => f w - w
  have hψ : ∀ w ∈ s, DifferentiableAt ℂ ψ w := fun w hw =>
    ((h.an.differentiableAt ((isOpen_termStrip B β).mem_nhds hw.2)).sub differentiableAt_id)
  have hb : ∀ w ∈ s, ‖deriv ψ w‖ ≤ ε := by
    intro w hw
    have hw' : w = (w.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hw.1
    have hd : deriv ψ w = deriv f w - 1 := by
      have := ((h.an.differentiableAt ((isOpen_termStrip B β).mem_nhds hw.2)).hasDerivAt.sub
        (hasDerivAt_id w)).deriv
      exact this
    rw [hd, hw']
    exact h.slope w.re (hw' ▸ hw.2)
  have := Convex.norm_image_sub_le_of_norm_deriv_le hψ hb hs
    (⟨by simp, h.ell_mem_strip hβ⟩ : ((ℓ : ℝ) : ℂ) ∈ s) (⟨by simp, ht⟩ : ((t : ℝ) : ℂ) ∈ s)
  simp only [ψ, h.zero] at this
  rw [show f t - (t - ℓ) = f t - t - (0 - ℓ) by ring]
  refine this.trans (le_of_eq ?_)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The vertical expansion: `|f(t + iy) - f(t) - iy f'(t)| ≤ C y²`. -/
lemma vertical_expansion (hβ : 0 < β) (hC0 : 0 ≤ C) {z : ℂ} (hz : z ∈ termStrip B β) :
    ‖f z - f z.re - (z.im * I) * deriv f z.re‖ ≤ C * z.im ^ 2 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, z = x + y * I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  rw [hre, him]
  have hzr : (x : ℂ) ∈ termStrip B β := by
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨by simpa using h1, by simpa using h2, by simpa using hβ⟩
  set s := segment ℝ (x : ℂ) (x + y * I)
  have hsub : s ⊆ termStrip B β := (convex_termStrip B β).segment_subset hzr hz
  set φ : ℂ → ℂ := fun w => f w - w * deriv f x
  have hφ : ∀ w ∈ s, DifferentiableAt ℂ φ w := fun w hw =>
    (h.an.differentiableAt ((isOpen_termStrip B β).mem_nhds (hsub hw))).sub
      (differentiableAt_id.mul_const _)
  have hb : ∀ w ∈ s, ‖deriv φ w‖ ≤ C * |y| := by
    intro w hw
    have hd : deriv φ w = deriv f w - deriv f x := by
      have := ((h.an.differentiableAt ((isOpen_termStrip B β).mem_nhds (hsub hw))).hasDerivAt.sub
        ((hasDerivAt_id w).mul_const (deriv f x))).deriv
      rw [one_mul] at this
      exact this
    rw [hd]
    refine (h.deriv_lipschitz hβ (hsub hw) hzr).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have : a • (x : ℂ) + b • ((x : ℂ) + y * I) - x = b • ((y : ℂ) * I) := by
      rw [show a = 1 - b by linarith]
      simp only [Complex.real_smul]; push_cast; ring
    rw [this, norm_smul, Real.norm_of_nonneg hb, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have := Convex.norm_image_sub_le_of_norm_deriv_le hφ hb (convex_segment _ _)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simp only [φ] at this
  have e : f (x + y * I) - (x + y * I) * deriv f x - (f x - x * deriv f x) =
      f (x + y * I) - f x - (y * I) * deriv f x := by ring
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  rw [show (x : ℂ) + y * I - x = y * I by ring, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-- **Lower bound for the separate scalar near the real axis.** -/
lemma norm_ge (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4) {z : ℂ}
    (hz : z ∈ thinStrip B β (min (β / 4) (1 / (8 * C)))) : ‖z - ℓ‖ / 4 ≤ ‖f z‖ := by
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hzs : z ∈ termStrip B β :=
    ⟨hz1, hz2, lt_of_le_of_lt hz3 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hzr : (z.re : ℂ) ∈ termStrip B β := by
    exact ⟨by simpa using hz1, by simpa using hz2, by simpa using hβ⟩
  set t := z.re
  set y := z.im
  have hy8 : C * y ^ 2 ≤ |y| / 8 := by
    have : |y| ≤ 1 / (8 * C) := hz3.trans (min_le_right _ _)
    have hy0 := abs_nonneg y
    rw [← sq_abs]
    calc C * |y| ^ 2 = (C * |y|) * |y| := by ring
      _ ≤ (1 / 8) * |y| := by
          gcongr
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith
      _ = |y| / 8 := by ring
  have hreal := h.real_expansion hβ hzr
  have hvert := h.vertical_expansion hβ hC.le hzs
  have hft : f t = ((f t).re : ℂ) := by
    apply Complex.ext <;> simp [h.real t hzr]
  set a := (f t).re
  have ha : (1 - ε) * |t - ℓ| ≤ |a| := by
    have : ‖(f t : ℂ) - (t - ℓ)‖ ≤ ε * |t - ℓ| := hreal
    rw [hft, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at this
    have h2 := abs_sub_abs_le_abs_sub (t - ℓ) a
    rw [abs_sub_comm (t - ℓ) a] at h2
    linarith
  -- `|a + iy| ≥ 0.7 (|a| + |y|)`
  have hay : (7 / 10) * (|a| + |y|) ≤ ‖(a : ℂ) + y * I‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_abs a, sq_abs y, abs_nonneg a, abs_nonneg y, sq_nonneg (|a| - |y|)]
  have hslope := h.slope t hzr
  have hb : ‖(y * I) * deriv f t - y * I‖ ≤ ε * |y| := by
    rw [← mul_sub_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hslope (abs_nonneg y)
  have hdecomp : f z = ((a : ℂ) + y * I) + ((y * I) * deriv f t - y * I) +
      (f z - f t - (y * I) * deriv f t) := by linear_combination hft
  have hnorm : ‖z - ℓ‖ ≤ |t - ℓ| + |y| := by
    have := Complex.norm_le_abs_re_add_abs_im (z - ℓ)
    simpa [t, y] using this
  have h1 : ‖(a : ℂ) + y * I‖ ≤ ‖f z‖ + ε * |y| + C * y ^ 2 := by
    have e : (a : ℂ) + y * I = f z - ((y * I) * deriv f t - y * I) -
        (f z - f t - (y * I) * deriv f t) := by linear_combination -hft
    rw [e]
    calc ‖f z - ((y * I) * deriv f t - y * I) - (f z - f t - (y * I) * deriv f t)‖
        ≤ ‖f z - ((y * I) * deriv f t - y * I)‖ + ‖f z - f t - (y * I) * deriv f t‖ :=
          norm_sub_le _ _
      _ ≤ ‖f z‖ + ‖(y * I) * deriv f t - y * I‖ + ‖f z - f t - (y * I) * deriv f t‖ := by
          linarith [norm_sub_le (f z) ((y * I) * deriv f t - y * I)]
      _ ≤ ‖f z‖ + ε * |y| + C * y ^ 2 := by gcongr
  nlinarith [abs_nonneg y, abs_nonneg (t - ℓ)]

/-- The quotient `α = f / (z - ℓ)`. -/
def alpha (_ : SiteHyp B β C ε f ℓ) : ℂ → ℂ := dslope f ℓ

lemma eq_mul_alpha (z : ℂ) : f z = (z - ℓ) * h.alpha z := by
  have := sub_smul_dslope f ℓ z
  rw [h.zero, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma alpha_an (hβ : 0 < β) : DifferentiableOn ℂ h.alpha (termStrip B β) :=
  (Complex.differentiableOn_dslope ((isOpen_termStrip B β).mem_nhds (h.ell_mem_strip hβ))).2 h.an

lemma alpha_ell : h.alpha ℓ = deriv f ℓ := dslope_same f _

lemma norm_alpha_ge (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4) {z : ℂ}
    (hz : z ∈ thinStrip B β (min (β / 4) (1 / (8 * C)))) : 1 / 4 ≤ ‖h.alpha z‖ := by
  by_cases hzl : z = ℓ
  · subst hzl
    rw [alpha_ell]
    have := h.slope ℓ (h.ell_mem_strip hβ)
    have h2 := norm_sub_norm_le (1 : ℂ) (deriv f ℓ)
    rw [norm_sub_rev] at h2
    simp at h2
    linarith
  · have h1 := h.norm_ge hβ hC hε hz
    rw [h.eq_mul_alpha z, norm_mul] at h1
    have hpos : 0 < ‖z - ℓ‖ := norm_pos_iff.2 (sub_ne_zero.2 hzl)
    nlinarith

lemma norm_alpha_sub_one_real (hβ : 0 < β) {t : ℝ} (ht : (t : ℂ) ∈ termStrip B β) :
    ‖h.alpha t - 1‖ ≤ ε := by
  by_cases htl : t = ℓ
  · subst htl; rw [alpha_ell]; exact h.slope _ (h.ell_mem_strip hβ)
  · have hne : (t : ℂ) - ℓ ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact_mod_cast sub_ne_zero.2 htl
    have h1 := h.real_expansion hβ ht
    rw [h.eq_mul_alpha t, show ((t : ℂ) - ℓ) * h.alpha t - (t - ℓ) =
      ((t : ℂ) - ℓ) * (h.alpha t - 1) by ring, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have hpos : 0 < |t - ℓ| := abs_pos.2 (sub_ne_zero.2 htl)
    nlinarith

lemma alpha_real (hβ : 0 < β) {t : ℝ} (ht : (t : ℂ) ∈ termStrip B β) : (h.alpha t).im = 0 := by
  have hreal_ne : ∀ s : ℝ, (s : ℂ) ∈ termStrip B β → s ≠ ℓ → (h.alpha s).im = 0 := by
    intro s hs hsl
    have hne : (s : ℂ) - ℓ ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact_mod_cast sub_ne_zero.2 hsl
    have : h.alpha s = f s / ((s : ℂ) - ℓ) := by
      rw [h.eq_mul_alpha s]; field_simp
    rw [this, ← Complex.ofReal_sub]
    have hfs : f s = ((f s).re : ℂ) := by apply Complex.ext <;> simp [h.real s hs]
    rw [hfs, ← Complex.ofReal_div, Complex.ofReal_im]
  by_cases htl : t = ℓ
  · subst htl
    -- continuity of `im ∘ α` along the real axis
    have hcont : ContinuousAt (fun s : ℝ => (h.alpha s).im) t := by
      have := ((h.alpha_an hβ).differentiableAt ((isOpen_termStrip B β).mem_nhds
        ht)).continuousAt
      exact (Complex.continuous_im.continuousAt.comp this).comp
        Complex.continuous_ofReal.continuousAt
    have hev : ∀ᶠ s : ℝ in 𝓝[≠] t, (h.alpha (s : ℂ)).im = 0 := by
      have hmem : ∀ᶠ s in 𝓝 t, ((s : ℝ) : ℂ) ∈ termStrip B β :=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
          ((isOpen_termStrip B β).mem_nhds ht)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hst
      exact hreal_ne s hs hst
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm))
  · exact hreal_ne t ht htl

lemma norm_alpha_le (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4) {z : ℂ}
    (hz : z ∈ thinStrip B β (min (β / 4) (1 / (8 * C)))) : ‖h.alpha z‖ ≤ 2 := by
  set y₁ := min (β / 4) (1 / (8 * C))
  have hy₁β : y₁ < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hy₁C : C * y₁ ≤ 1 / 8 := by
    have : y₁ ≤ 1 / (8 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hsub := thinStrip_subset (B := B) hy₁β
  have hℓ : ((ℓ : ℝ) : ℂ) ∈ thinStrip B β y₁ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
    · linarith [h.ell_mem.1]
    · linarith [h.ell_mem.2]
    · positivity
  -- `|f'| ≤ 2` on the thin strip
  have hf' : ∀ w ∈ thinStrip B β y₁, ‖deriv f w‖ ≤ 2 := by
    intro w hw
    have hwr : (w.re : ℂ) ∈ termStrip B β :=
      ⟨by simpa using hw.1, by simpa using hw.2.1, by simpa using hβ⟩
    have h1 := h.deriv_lipschitz hβ (hsub hw) hwr
    have h2 := h.slope w.re hwr
    have hw' : ‖w - w.re‖ ≤ y₁ := by
      have : w - w.re = w.im * I := by
        have hw := Complex.re_add_im w
        linear_combination -hw
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      exact hw.2.2
    calc ‖deriv f w‖ = ‖(deriv f w - deriv f w.re) + (deriv f w.re - 1) + 1‖ := by ring_nf
      _ ≤ ‖deriv f w - deriv f w.re‖ + ‖deriv f w.re - 1‖ + ‖(1 : ℂ)‖ := norm_add₃_le
      _ ≤ C * y₁ + ε + 1 := by
          rw [norm_one]; gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hw' (by linarith))
      _ ≤ 2 := by linarith
  by_cases hzl : z = ℓ
  · subst hzl; rw [alpha_ell]; exact hf' _ hℓ
  · have hpos : 0 < ‖z - ℓ‖ := norm_pos_iff.2 (sub_ne_zero.2 hzl)
    have hdiff : ∀ w ∈ thinStrip B β y₁, DifferentiableAt ℂ f w := fun w hw =>
      h.an.differentiableAt ((isOpen_termStrip B β).mem_nhds (hsub hw))
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hf' (convex_thinStrip B β y₁)
      hℓ hz
    rw [h.zero, sub_zero, h.eq_mul_alpha z, norm_mul] at hmvt
    nlinarith

lemma norm_deriv_alpha_le (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4) {t : ℝ}
    (ht0 : -(β / 2) ≤ t) (ht1 : t ≤ B + β / 2) :
    ‖deriv h.alpha t‖ ≤ 2 / min (β / 4) (1 / (8 * C)) := by
  set y₁ := min (β / 4) (1 / (8 * C))
  have hy₁ : 0 < y₁ := lt_min (by positivity) (by positivity)
  have hy₁β : y₁ ≤ β / 4 := min_le_left _ _
  have hball : closedBall (t : ℂ) y₁ ⊆ thinStrip B β y₁ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_re_le_norm (z - t)).trans hz
    have him := (abs_im_le_norm (z - t)).trans hz
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at hre him
    rw [abs_le] at hre
    exact ⟨by linarith, by linarith, him⟩
  have hy₁lt : y₁ < β := lt_of_le_of_lt hy₁β (by linarith)
  exact norm_deriv_le_of_closedBall hy₁
    ((h.alpha_an hβ).mono ((hball.trans (thinStrip_subset hy₁lt))))
    (fun z hz => h.norm_alpha_le hβ hC hε (hball hz))

end SiteHyp

end LTFixedRank
