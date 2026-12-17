import LTSmallExp.Comparison.TraceExp.DefsAux

/-!
# Section 10, exterior poles: analytic tools

(paper, lines 1826–1844.) Tools for the diagonal exterior terms:
* for `v` analytic on a conjugation invariant open set `U`, the function `ψ(z) = ⟨v(z̄), v(z)⟩`
  is analytic on `U` (`differentiableOn_inner_conj`, `DefsAux.lean`); `ψ(z̄) = conj ψ(z)`, and
  `ψ(x) = ‖v(x)‖²` on the real axis;
* Cauchy's formula on a circle `|z − c| = R`, written as a circle average: for `|w − c| < R`,
  `|ψ(w)| ≤ R/(R − |w − c|) ⨍|ψ|` and
  `|ψ(w₁) − ψ(w₂)| ≤ |w₁ − w₂| R/((R − |w₁ − c|)(R − |w₂ − c|)) ⨍|ψ|`;
* `Σ_k ⨍|ψ_k| ≤ sup_{|z − c| = R} Σ_k |ψ_k|`.
Together these replace the disk mean inequality and the averaged Cauchy estimates of the paper
(lines 1835–1844): one circle controls every point of a concentric disk of comparable radius, so
the sum over the poles of the values at different points is bounded by the circle average of
`Σ_k |ψ_k| ≤ ‖f(z̄)‖‖f(z)‖`.
-/

open Complex Metric Real Set

noncomputable section

namespace LTSmallExp.Comparison

section InnerConj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `ψ(z̄) = conj ψ(z)` for `ψ(z) = ⟨v(z̄), v(z)⟩`. -/
theorem inner_conj_conj (v : ℂ → E) (z : ℂ) :
    inner ℂ (v (starRingEnd ℂ (starRingEnd ℂ z))) (v (starRingEnd ℂ z)) =
      starRingEnd ℂ (inner ℂ (v (starRingEnd ℂ z)) (v z)) := by
  rw [Complex.conj_conj, inner_conj_symm]

/-- On the real axis `ψ(x) = ⟨v(x), v(x)⟩ = ‖v(x)‖²`. -/
theorem inner_conj_ofReal (v : ℂ → E) (x : ℝ) :
    inner ℂ (v (starRingEnd ℂ (x : ℂ))) (v x) = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- `|ψ(z)| ≤ ‖v(z̄)‖ ‖v(z)‖`. -/
theorem norm_inner_conj_le (v : ℂ → E) (z : ℂ) :
    ‖inner ℂ (v (starRingEnd ℂ z)) (v z)‖ ≤ ‖v (starRingEnd ℂ z)‖ * ‖v z‖ :=
  norm_inner_le_norm _ _

end InnerConj

/-- A closed disk with real center `c` lies in the band rectangle and to the right of `b` as
soon as its horizontal and vertical extents do. -/
theorem closedBall_subset_bandRect {d b c R : ℝ} (h1 : c + R < 7 / 10 * d)
    (h2 : -(7 / 10 * d) < c - R) (h4 : b ≤ c - R) :
    ∀ z ∈ closedBall (c : ℂ) R, z ∈ bandRect d ∧ b ≤ z.re := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re - c| ≤ R := by
    have := abs_re_le_norm (z - c)
    simp only [sub_re, ofReal_re] at this
    linarith
  have him : |z.im| ≤ R := by
    have := abs_im_le_norm (z - c)
    simp only [sub_im, ofReal_im, sub_zero] at this
    linarith
  have hre' := abs_le.1 hre
  refine ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩

/-- The distance between two real points, computed in `ℂ`. -/
theorem norm_ofReal_sub_ofReal (p c : ℝ) : ‖(p : ℂ) - (c : ℂ)‖ = |p - c| := by
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs]

section Circle

/-- A circle average of a `ℂ`-valued function is bounded by the circle average of its norm. -/
theorem norm_le_circleAverage_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} {v : E} (h : circleAverage f c R = v) :
    ‖v‖ ≤ circleAverage (fun z => ‖f z‖) c R :=
  h ▸ norm_circleAverage_le_circleAverage_norm

/-- The difference of two circle averages `⨍ k₁ψ − ⨍ k₂ψ` is bounded by `⨍ |(k₁ − k₂)ψ|`. -/
theorem norm_sub_le_circleAverage_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k₁ k₂ : ℂ → ℂ} {ψ : ℂ → E} {c : ℂ} {R : ℝ} {u v : E}
    (hk₁ : ContinuousOn k₁ (sphere c |R|)) (hk₂ : ContinuousOn k₂ (sphere c |R|))
    (hψ : ContinuousOn ψ (sphere c |R|))
    (h₁ : circleAverage (fun z => k₁ z • ψ z) c R = u)
    (h₂ : circleAverage (fun z => k₂ z • ψ z) c R = v) :
    ‖u - v‖ ≤ circleAverage (fun z => ‖(k₁ z - k₂ z) • ψ z‖) c R := by
  have i₁ : CircleIntegrable (fun z => k₁ z • ψ z) c R := (hk₁.smul hψ).circleIntegrable'
  have i₂ : CircleIntegrable (fun z => k₂ z • ψ z) c R := (hk₂.smul hψ).circleIntegrable'
  rw [← h₁, ← h₂, ← circleAverage_fun_sub i₁ i₂]
  simp_rw [← sub_smul]
  exact norm_circleAverage_le_circleAverage_norm

/-- `⨍ |kψ| ≤ B ⨍ |ψ|` if `|k| ≤ B` on the circle. -/
theorem circleAverage_mul_norm_le {k ψ : ℂ → ℂ} {c : ℂ} {R B : ℝ} (hR : 0 < R)
    (hk : ContinuousOn k (sphere c R)) (hψ : ContinuousOn ψ (sphere c R))
    (hB : ∀ z ∈ sphere c R, ‖k z‖ ≤ B) :
    circleAverage (fun z => ‖k z * ψ z‖) c R ≤ B * circleAverage (fun z => ‖ψ z‖) c R := by
  have e : B * circleAverage (fun z => ‖ψ z‖) c R =
      circleAverage (fun z => B * ‖ψ z‖) c R := by
    rw [← smul_eq_mul, ← circleAverage_fun_smul]; rfl
  rw [e]
  refine circleAverage_mono ((hk.mul hψ).norm.circleIntegrable hR.le)
    ((continuousOn_const.mul hψ.norm).circleIntegrable hR.le) ?_
  intro z hz
  rw [abs_of_pos hR] at hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _)

theorem sub_ne_zero_of_mem_sphere_ball {c z w : ℂ} {R : ℝ} (hz : z ∈ sphere c R)
    (hw : w ∈ ball c R) : z - w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [h, mem_sphere] at hz
  rw [mem_ball] at hw
  linarith

theorem norm_sub_ge_of_mem_sphere {c z w : ℂ} {R : ℝ} (hz : z ∈ sphere c R) :
    R - ‖w - c‖ ≤ ‖z - w‖ := by
  rw [mem_sphere, dist_eq_norm] at hz
  have := norm_sub_norm_le (z - c) (w - c)
  rw [show z - c - (w - c) = z - w by ring] at this
  linarith

theorem continuousOn_cauchyKernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (fun z => (z - c) / (z - w)) (sphere c R) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have := sub_ne_zero_of_mem_sphere_ball hz hw
  fun_prop (disch := exact this)

/-- Cauchy's formula on a circle: `|ψ(w)| ≤ R/(R − |w − c|) ⨍_{|z − c| = R} |ψ|`. -/
theorem norm_le_mul_circleAverage {ψ : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : DiffContOnCl ℂ ψ (ball c R)) (hw : w ∈ ball c R) :
    ‖ψ w‖ ≤ R / (R - ‖w - c‖) * circleAverage (fun z => ‖ψ z‖) c R := by
  have hR' : |R| = R := abs_of_pos hR
  have h := norm_le_circleAverage_of_eq
    (DiffContOnCl.circleAverage_smul_div (R := R) (by rwa [hR']) (by rwa [hR']))
  simp only [smul_eq_mul] at h
  refine h.trans (circleAverage_mul_norm_le hR (continuousOn_cauchyKernel hw) ?_ ?_)
  · have := hψ.continuousOn
    rw [closure_ball c hR.ne'] at this
    exact this.mono sphere_subset_closedBall
  · have hwc : ‖w - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hw
    intro z hz
    have h1 := norm_sub_ge_of_mem_sphere (w := w) hz
    have h2 : ‖z - c‖ = R := by rwa [mem_sphere, dist_eq_norm] at hz
    rw [norm_div, h2]
    exact div_le_div_of_nonneg_left hR.le (by linarith) h1

/-- Cauchy's formula on a circle for divided differences:
`|ψ(w₁) − ψ(w₂)| ≤ |w₁ − w₂| R/((R − |w₁ − c|)(R − |w₂ − c|)) ⨍_{|z − c| = R} |ψ|`. -/
theorem norm_sub_le_mul_circleAverage {ψ : ℂ → ℂ} {c w₁ w₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : DiffContOnCl ℂ ψ (ball c R)) (hw₁ : w₁ ∈ ball c R) (hw₂ : w₂ ∈ ball c R) :
    ‖ψ w₁ - ψ w₂‖ ≤
      ‖w₁ - w₂‖ * R / ((R - ‖w₁ - c‖) * (R - ‖w₂ - c‖)) *
        circleAverage (fun z => ‖ψ z‖) c R := by
  have hR' : |R| = R := abs_of_pos hR
  have hc := hψ.continuousOn
  rw [closure_ball c hR.ne'] at hc
  have hcs : ContinuousOn ψ (sphere c R) := hc.mono sphere_subset_closedBall
  have hk₁ := continuousOn_cauchyKernel hw₁
  have hk₂ := continuousOn_cauchyKernel hw₂
  have hψ' : DiffContOnCl ℂ ψ (ball c |R|) := by rwa [hR']
  have h := norm_sub_le_circleAverage_of_eq (k₁ := fun z => (z - c) / (z - w₁))
    (k₂ := fun z => (z - c) / (z - w₂)) (ψ := ψ) (by rwa [hR']) (by rwa [hR']) (by rwa [hR'])
    (DiffContOnCl.circleAverage_smul_div (f := ψ) (c := c) (w := w₁) hψ' (by rwa [hR']))
    (DiffContOnCl.circleAverage_smul_div (f := ψ) (c := c) (w := w₂) hψ' (by rwa [hR']))
  simp only [smul_eq_mul] at h
  refine h.trans (circleAverage_mul_norm_le hR (hk₁.sub hk₂) hcs ?_)
  have hw₁c : ‖w₁ - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hw₁
  have hw₂c : ‖w₂ - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hw₂
  intro z hz
  have e1 := norm_sub_ge_of_mem_sphere (w := w₁) hz
  have e2 := norm_sub_ge_of_mem_sphere (w := w₂) hz
  have h2 : ‖z - c‖ = R := by rwa [mem_sphere, dist_eq_norm] at hz
  have n1 := sub_ne_zero_of_mem_sphere_ball hz hw₁
  have n2 := sub_ne_zero_of_mem_sphere_ball hz hw₂
  have e : (z - c) / (z - w₁) - (z - c) / (z - w₂) =
      (z - c) * (w₁ - w₂) / ((z - w₁) * (z - w₂)) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_mul, h2]
  have p1 : 0 < R - ‖w₁ - c‖ := by linarith
  have p2 : 0 < R - ‖w₂ - c‖ := by linarith
  rw [mul_comm R]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul e1 e2 p2.le (norm_nonneg _))

/-- `Σ_k ⨍|ψ_k| ≤ M` if `Σ_k |ψ_k| ≤ M` on the circle. -/
theorem sum_circleAverage_le {ι : Type*} (s : Finset ι) {ψ : ι → ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hψ : ∀ i ∈ s, ContinuousOn (ψ i) (sphere c R))
    (hM : ∀ z ∈ sphere c R, ∑ i ∈ s, ‖ψ i z‖ ≤ M) :
    ∑ i ∈ s, circleAverage (fun z => ‖ψ i z‖) c R ≤ M := by
  rw [← circleAverage_fun_sum fun i hi => ((hψ i hi).norm).circleIntegrable hR.le]
  refine circleAverage_mono_on_of_le_circle ?_ (by rwa [abs_of_pos hR])
  exact (continuousOn_finsetSum s fun i hi => (hψ i hi).norm).circleIntegrable hR.le

theorem circleAverage_norm_nonneg (ψ : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    0 ≤ circleAverage (fun z => ‖ψ z‖) c R :=
  circleAverage_nonneg_of_nonneg fun _ _ => norm_nonneg _

end Circle

end LTSmallExp.Comparison
