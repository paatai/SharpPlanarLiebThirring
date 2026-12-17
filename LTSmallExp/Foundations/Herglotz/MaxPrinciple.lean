import Mathlib

/-!
# A maximum principle on the upper half-plane

Two forms of the maximum principle on `ℍ = {z : 0 < Im z}` with boundary conditions that only hold
eventually near each boundary point (no continuity up to the boundary is assumed).

* `norm_le_one_of_upperHalfPlane`: if `g` is holomorphic on `ℍ` and `‖g‖ ≤ 1` near every real
  point and near infinity, then `‖g‖ ≤ 1` on `ℍ`. The set `{z ∈ ℍ : ‖g z‖ > 1}` is open, bounded
  and has its closure inside `ℍ`, so the maximum modulus principle applies to it.
* `im_nonneg_of_upperHalfPlane`: if `Φ` is holomorphic on `ℍ`, `Im Φ` is bounded below and
  `liminf Im Φ ≥ 0` at every real point except `a` and `b`, then `Im Φ ≥ 0` on `ℍ`. Apply the first
  form to `exp (i Φ + ε W)` with the barrier
  `W(z) = log ((z - a)/C_a) + log ((z - b)/C_b) - 3 log (z + i) - 1`, whose real part is
  `≤ -log |z + i| - 1`, tends to `-∞` at `a`, `b` and `∞`; then let `ε → 0`.

Used for the exponential Herglotz inequality (`herglotz_log_sub_le`).
-/

open Complex Filter Topology Set Metric

namespace LTSmallExp

/-- **Maximum principle on the upper half-plane.** A function holomorphic on the upper half-plane
whose modulus is eventually at most `1` near every real point and near infinity has modulus at
most `1` on the upper half-plane. -/
theorem norm_le_one_of_upperHalfPlane {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (hinf : ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ‖g z‖ ≤ 1)
    (hbd : ∀ t : ℝ, ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ), ‖g z‖ ≤ 1) :
    ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ 1 := by
  obtain ⟨R, hR⟩ := hinf
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set V : Set ℂ := {z | 0 < z.im ∧ 1 < ‖g z‖} with hVdef
  have hVH : V ⊆ {z : ℂ | 0 < z.im} := fun z hz => hz.1
  have hVo : IsOpen V := by
    have h := hg.continuousOn.norm.isOpen_inter_preimage hHo (isOpen_Ioi (a := (1 : ℝ)))
    convert h using 1
    ext z
    simp [hVdef]
  have hVb : Bornology.IsBounded V := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset ?_
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact absurd (hR z hz.1 (not_le.mp h)) (not_le.mpr hz.2)
  have hcl : closure V ⊆ {z : ℂ | 0 < z.im} := by
    intro w hw
    have hw0 : 0 ≤ w.im :=
      closure_minimal (show V ⊆ {z : ℂ | 0 ≤ z.im} from fun z hz => le_of_lt hz.1)
        (isClosed_le continuous_const continuous_im) hw
    rcases hw0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hwt : ((w.re : ℝ) : ℂ) = w := by
        apply Complex.ext <;> simp [h]
      have h1 := hbd w.re
      rw [hwt] at h1
      rw [mem_closure_iff_nhdsWithin_neBot] at hw
      have h2 : ∀ᶠ z in 𝓝[V] w, ‖g z‖ ≤ 1 := h1.filter_mono (nhdsWithin_mono w hVH)
      have h3 : ∀ᶠ z in 𝓝[V] w, 1 < ‖g z‖ := eventually_nhdsWithin_of_forall fun z hz => hz.2
      obtain ⟨z, hz1, hz2⟩ := (h2.and h3).exists
      exact absurd hz1 (not_le.mpr hz2)
  intro z hz
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hzV : z ∈ V := ⟨hz, hlt⟩
  have hd : DiffContOnCl ℂ g V := (hg.mono hcl).diffContOnCl
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le hVb hd (C := 1) ?_
    (subset_closure hzV)
  · exact absurd key (not_le.mpr hlt)
  · intro w hw
    have hwcl : w ∈ closure V := frontier_subset_closure hw
    have hwnV : w ∉ V := by
      rw [frontier, hVo.interior_eq] at hw
      exact hw.2
    by_contra h'
    exact hwnV ⟨hcl hwcl, not_le.mp h'⟩

/-- The logarithmic barrier `W(z) = log ((z - a)/C_a) + log ((z - b)/C_b) - 3 log (z + i) - 1`,
with `C_c = 1 + |c + i|`. -/
noncomputable def hpBarrier (a b : ℝ) (z : ℂ) : ℂ :=
  log ((z - a) / (1 + ‖(a : ℂ) + I‖ : ℝ)) + log ((z - b) / (1 + ‖(b : ℂ) + I‖ : ℝ))
    - 3 * log (z + I) - 1

/-- On the closed upper half-plane `|z + i| ≥ 1`. -/
theorem one_le_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + I‖ := by
  have h := Complex.abs_im_le_norm (z + I)
  simp only [add_im, I_im] at h
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- On the closed upper half-plane `log (|z - c| / C_c) ≤ log |z + i|`. -/
theorem log_norm_sub_div_le {z : ℂ} (hz : 0 ≤ z.im) (c : ℝ) :
    Real.log (‖z - c‖ / (1 + ‖(c : ℂ) + I‖)) ≤ Real.log ‖z + I‖ := by
  have h1 := one_le_norm_add_I hz
  have hC : 0 < 1 + ‖(c : ℂ) + I‖ := by positivity
  rcases (norm_nonneg (z - c)).lt_or_eq with h | h
  · apply Real.log_le_log (div_pos h hC)
    rw [div_le_iff₀ hC]
    calc ‖z - c‖ = ‖(z + I) - (c + I)‖ := by ring_nf
      _ ≤ ‖z + I‖ + ‖(c : ℂ) + I‖ := norm_sub_le _ _
      _ ≤ ‖z + I‖ + ‖z + I‖ * ‖(c : ℂ) + I‖ := by
          gcongr; exact le_mul_of_one_le_left (norm_nonneg _) h1
      _ = ‖z + I‖ * (1 + ‖(c : ℂ) + I‖) := by ring
  · rw [← h, zero_div, Real.log_zero]
    exact Real.log_nonneg h1

theorem div_mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) (c : ℝ) :
    (z - c) / (1 + ‖(c : ℂ) + I‖ : ℝ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  have hC : 0 < 1 + ‖(c : ℂ) + I‖ := by positivity
  rw [div_ofReal_im]
  simp only [sub_im, ofReal_im, sub_zero]
  exact (div_pos hz hC).ne'

theorem add_I_mem_slitPlane {z : ℂ} (hz : 0 ≤ z.im) : z + I ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  simp only [add_im, I_im]
  linarith

theorem differentiableOn_hpBarrier (a b : ℝ) :
    DifferentiableOn ℂ (hpBarrier a b) {z | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  apply DifferentiableAt.differentiableWithinAt
  unfold hpBarrier
  have h1 : DifferentiableAt ℂ (fun w : ℂ => log ((w - a) / (1 + ‖(a : ℂ) + I‖ : ℝ))) z :=
    ((differentiableAt_id.sub_const _).div_const _).clog (div_mem_slitPlane_of_im_pos hz' a)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => log ((w - b) / (1 + ‖(b : ℂ) + I‖ : ℝ))) z :=
    ((differentiableAt_id.sub_const _).div_const _).clog (div_mem_slitPlane_of_im_pos hz' b)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => log (w + I)) z :=
    (differentiableAt_id.add_const _).clog (add_I_mem_slitPlane hz'.le)
  exact ((h1.add h2).sub (h3.const_mul 3)).sub_const 1

theorem re_log_div (z : ℂ) (c : ℝ) :
    (log ((z - c) / (1 + ‖(c : ℂ) + I‖ : ℝ))).re = Real.log (‖z - c‖ / (1 + ‖(c : ℂ) + I‖)) := by
  have hC : 0 < 1 + ‖(c : ℂ) + I‖ := by positivity
  rw [log_re, norm_div, norm_real, Real.norm_of_nonneg hC.le]

theorem re_hpBarrier (a b : ℝ) (z : ℂ) :
    (hpBarrier a b z).re = Real.log (‖z - a‖ / (1 + ‖(a : ℂ) + I‖))
      + Real.log (‖z - b‖ / (1 + ‖(b : ℂ) + I‖)) - 3 * Real.log ‖z + I‖ - 1 := by
  unfold hpBarrier
  rw [sub_re, sub_re, add_re, re_log_div, re_log_div, one_re,
    show (3 : ℂ) * log (z + I) = ((3 : ℝ) : ℂ) * log (z + I) by norm_num, re_ofReal_mul, log_re]

/-- `Re W(z) ≤ -log |z + i| - 1` on the closed upper half-plane. -/
theorem re_hpBarrier_le (a b : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    (hpBarrier a b z).re ≤ -Real.log ‖z + I‖ - 1 := by
  rw [re_hpBarrier]
  have := log_norm_sub_div_le hz a
  have := log_norm_sub_div_le hz b
  linarith

/-- `Re W(z) ≤ log (|z - a| / C_a)` on the closed upper half-plane. -/
theorem re_hpBarrier_le_left (a b : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    (hpBarrier a b z).re ≤ Real.log (‖z - a‖ / (1 + ‖(a : ℂ) + I‖)) := by
  rw [re_hpBarrier]
  have := log_norm_sub_div_le hz b
  have := Real.log_nonneg (one_le_norm_add_I hz)
  linarith

/-- `Re W(z) ≤ log (|z - b| / C_b)` on the closed upper half-plane. -/
theorem re_hpBarrier_le_right (a b : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    (hpBarrier a b z).re ≤ Real.log (‖z - b‖ / (1 + ‖(b : ℂ) + I‖)) := by
  rw [re_hpBarrier]
  have := log_norm_sub_div_le hz a
  have := Real.log_nonneg (one_le_norm_add_I hz)
  linarith

/-- **Maximum principle for `Im Φ` with two exceptional boundary points.** If `Φ` is holomorphic
on the upper half-plane, `Im Φ` is bounded below there, and `liminf Im Φ ≥ 0` at every real point
other than `a` and `b`, then `Im Φ ≥ 0` on the upper half-plane. -/
theorem im_nonneg_of_upperHalfPlane {Φ : ℂ → ℂ} {a b M : ℝ}
    (hΦ : DifferentiableOn ℂ Φ {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → -M ≤ (Φ z).im)
    (hbd : ∀ t : ℝ, t ≠ a → t ≠ b → ∀ c < 0,
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ), c < (Φ z).im) :
    ∀ z : ℂ, 0 < z.im → 0 ≤ (Φ z).im := by
  -- for every `ε > 0`, `Im Φ ≥ ε Re W`
  have key : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, 0 < z.im → ε * (hpBarrier a b z).re ≤ (Φ z).im := by
    intro ε hε
    set g : ℂ → ℂ := fun z => exp (I * Φ z + ε * hpBarrier a b z) with hg
    have hgn : ∀ z, ‖g z‖ = Real.exp (-(Φ z).im + ε * (hpBarrier a b z).re) := by
      intro z
      simp only [hg, norm_exp, add_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
        ofReal_re, ofReal_im, sub_zero]
    have hgd : DifferentiableOn ℂ g {z | 0 < z.im} := by
      intro z hz
      have h1 := hΦ z hz
      have h2 := differentiableOn_hpBarrier a b z hz
      exact ((h1.const_mul I).add (h2.const_mul (ε : ℂ))).cexp
    have hle : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ 1 := by
      apply norm_le_one_of_upperHalfPlane hgd
      · refine ⟨Real.exp ((M + 1) / ε) + 1, fun z hz hzR => ?_⟩
        rw [hgn, Real.exp_le_one_iff]
        have h1 : Real.exp ((M + 1) / ε) < ‖z + I‖ := by
          have := norm_sub_norm_le z (-I)
          simp only [sub_neg_eq_add, norm_neg, norm_I] at this
          linarith
        have h2 : (M + 1) / ε < Real.log ‖z + I‖ := by
          rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos ((M + 1) / ε)])]
          exact h1
        have h3 := re_hpBarrier_le a b hz.le
        have h4 := hM z hz
        have h5 : M + 1 < ε * Real.log ‖z + I‖ := by
          rwa [div_lt_iff₀ hε, mul_comm] at h2
        nlinarith
      · intro t
        by_cases hta : t = a
        · -- near `a`
          subst hta
          set Ca : ℝ := 1 + ‖(t : ℂ) + I‖ with hCa
          have hCa0 : 0 < Ca := by positivity
          have hball : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ),
              z ∈ ball (t : ℂ) (Ca * Real.exp (-M / ε)) :=
            mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (mul_pos hCa0 (Real.exp_pos _)))
          filter_upwards [hball, self_mem_nhdsWithin] with z hzb hz
          rw [hgn, Real.exp_le_one_iff]
          have h1 := re_hpBarrier_le_left t b hz.le
          have h2 := hM z hz
          have hpos : 0 < ‖z - t‖ := by
            rw [norm_pos_iff, sub_ne_zero]
            intro h
            rw [h] at hz
            simp at hz
          have h3 : Real.log (‖z - t‖ / Ca) ≤ -M / ε := by
            rw [mem_ball, dist_eq] at hzb
            rw [Real.log_le_iff_le_exp (div_pos hpos hCa0), div_le_iff₀ hCa0, mul_comm]
            exact hzb.le
          have h4 : ε * Real.log (‖z - t‖ / Ca) ≤ -M := by
            have := mul_le_mul_of_nonneg_left h3 hε.le
            rwa [mul_div_cancel₀ _ hε.ne'] at this
          nlinarith
        by_cases htb : t = b
        · subst htb
          set Cb : ℝ := 1 + ‖(t : ℂ) + I‖ with hCb
          have hCb0 : 0 < Cb := by positivity
          have hball : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ),
              z ∈ ball (t : ℂ) (Cb * Real.exp (-M / ε)) :=
            mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (mul_pos hCb0 (Real.exp_pos _)))
          filter_upwards [hball, self_mem_nhdsWithin] with z hzb hz
          rw [hgn, Real.exp_le_one_iff]
          have h1 := re_hpBarrier_le_right a t hz.le
          have h2 := hM z hz
          have hpos : 0 < ‖z - t‖ := by
            rw [norm_pos_iff, sub_ne_zero]
            intro h
            rw [h] at hz
            simp at hz
          have h3 : Real.log (‖z - t‖ / Cb) ≤ -M / ε := by
            rw [mem_ball, dist_eq] at hzb
            rw [Real.log_le_iff_le_exp (div_pos hpos hCb0), div_le_iff₀ hCb0, mul_comm]
            exact hzb.le
          have h4 : ε * Real.log (‖z - t‖ / Cb) ≤ -M := by
            have := mul_le_mul_of_nonneg_left h3 hε.le
            rwa [mul_div_cancel₀ _ hε.ne'] at this
          nlinarith
        · filter_upwards [hbd t hta htb (-ε) (by linarith), self_mem_nhdsWithin] with z hz hzH
          rw [hgn, Real.exp_le_one_iff]
          have h1 := re_hpBarrier_le a b (le_of_lt hzH)
          have h2 := Real.log_nonneg (one_le_norm_add_I (le_of_lt hzH))
          nlinarith
    intro z hz
    have := hle z hz
    rw [hgn, Real.exp_le_one_iff] at this
    linarith
  intro z hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  set w := (hpBarrier a b z).re
  set ε : ℝ := (-(Φ z).im) / (2 * (|w| + 1)) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have h1 := key ε hε z hz
  have h2 : -(ε * w) ≤ ε * (|w| + 1) := by
    have := neg_abs_le w
    nlinarith
  have h3 : ε * (|w| + 1) = -(Φ z).im / 2 := by
    rw [hεdef]; field_simp
  linarith

end LTSmallExp
