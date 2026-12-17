import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.TraceExp.ElimColOps

/-!
# Section 9: the active sources of the band data

(paper, line 1241.) Basic properties of `toL2CFun` and of the active sources
`f_i(z) = ξ̂_i(z) μ̂_i` of `Reduction/BandData.lean`.

* `toL2CFun f` represents `f ∈ L²`, commutes with conjugation, and `‖ξ m‖ ≤ C ‖m‖₂` for a
  measurable multiplier `|ξ| ≤ C`.
* If `z ↦ ξ(z)(y)` is holomorphic on an open set `U` for every `y` with `|ξ| ≤ C`, then
  `z ↦ ξ(z) m` is holomorphic in `L²` for every `m ∈ L²`: on `B(z₀, 3r) ⊆ U` the Cauchy estimates
  give `|∂_zξ(z₀)| ≤ C/r` and `|ξ(w) − ξ(z₀) − ∂_zξ(z₀)(w − z₀)| ≤ C|w − z₀|²/r²` uniformly in
  `y`, so the remainder is `O(|w − z₀|²)` in `L²`; `∂_zξ(z₀)` is measurable as a limit of
  difference quotients.
* With a site vector for the native well, the band-unit coordinate
  `ξ̂_i(z)(y) = ξ̃_i(z + log(κ/t_i))((t_i/κ)y − t_i x_i)` is measurable, bounded by `C`, real
  (`ξ̂_i(z̄) = conj ξ̂_i(z)`, the shift `log(κ/t_i)` being real) and holomorphic where
  `z + log(κ/t_i)` lies in the site disk. Hence there `f_i(z̄) = conj f_i(z)`, and for
  `μ̂_i ∈ L²` the source `f_i` is holomorphic with `‖f_i(z)‖ ≤ C ‖μ̂_i‖₂`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace BandDataSrc

/-- A bounded measurable multiple of an `L²` function is in `L²`. -/
theorem memLp_mul {ξ m : Plane → ℂ} {C : ℝ} (hξ : AEStronglyMeasurable ξ volume)
    (hb : ∀ y, ‖ξ y‖ ≤ C) (hm : MemLp m 2 volume) : MemLp (fun y => ξ y * m y) 2 volume := by
  refine (hm.const_mul (C : ℂ)).of_le (hξ.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hb y).trans (le_abs_self C)) (norm_nonneg _)

theorem memLp_conj {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun y => starRingEnd ℂ (f y)) 2 volume :=
  hf.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => (Complex.norm_conj (f y)).le)

theorem memLp_ofReal {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun y => (f y : ℂ)) 2 volume :=
  hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => (Complex.norm_real (f y)).le)

theorem eLpNorm_ofReal {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun y => (f y : ℂ)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun y => Complex.norm_real (f y))

/-- **Taylor's bound from Cauchy estimates**: a holomorphic function bounded by `M` on `B(z, 3ρ)`
has `|f'(z)| ≤ M/ρ` and `|f(w) - f(z) - f'(z)(w - z)| ≤ M |w - z|²/ρ²` on `B(z, ρ)`. -/
theorem norm_sub_sub_deriv_le {f : ℂ → ℂ} {z : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball z (3 * ρ))) (hM : ∀ ξ ∈ ball z (3 * ρ), ‖f ξ‖ ≤ M) :
    ‖deriv f z‖ ≤ M / ρ ∧
      ∀ w ∈ ball z ρ, ‖f w - f z - deriv f z * (w - z)‖ ≤ M / ρ ^ 2 * ‖w - z‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have h1 : ∀ ξ ∈ ball z (2 * ρ), ‖deriv f ξ‖ ≤ M / ρ := by
    intro ξ hξ
    have hsub : closedBall ξ ρ ⊆ ball z (3 * ρ) := by
      intro η hη
      rw [mem_closedBall] at hη
      rw [mem_ball] at hξ ⊢
      linarith [dist_triangle η ξ z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_
      fun η hη => hM η (hsub (sphere_subset_closedBall hη))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ξ hρ.ne']
    exact hf.mono hsub
  have hf' : DifferentiableOn ℂ (deriv f) (ball z (3 * ρ)) := hf.deriv isOpen_ball
  have h2 : ∀ ξ ∈ ball z ρ, ‖deriv (deriv f) ξ‖ ≤ M / ρ / ρ := by
    intro ξ hξ
    have hsub : closedBall ξ ρ ⊆ ball z (2 * ρ) := by
      intro η hη
      rw [mem_closedBall] at hη
      rw [mem_ball] at hξ ⊢
      linarith [dist_triangle η ξ z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_
      fun η hη => h1 η (hsub (sphere_subset_closedBall hη))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ξ hρ.ne']
    exact hf'.mono (hsub.trans (ball_subset_ball (by linarith)))
  refine ⟨h1 z (mem_ball_self (by linarith)), fun w hw => ?_⟩
  set s := ‖w - z‖ with hs
  have hsρ : s < ρ := by rw [hs, ← dist_eq_norm]; exact mem_ball.1 hw
  have hball : closedBall z s ⊆ ball z ρ := closedBall_subset_ball hsρ
  have hdiff : ∀ ξ ∈ closedBall z s, DifferentiableAt ℂ f ξ := fun ξ hξ =>
    hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hball hξ)))
  have hg : ∀ ξ ∈ closedBall z s,
      HasDerivAt (fun ξ => f ξ - deriv f z * (ξ - z)) (deriv f ξ - deriv f z) ξ := by
    intro ξ hξ
    have h3 : HasDerivAt (fun ξ => deriv f z * (ξ - z)) (deriv f z) ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const z).const_mul (deriv f z)
    exact (hdiff ξ hξ).hasDerivAt.fun_sub h3
  have hd2 : ∀ η ∈ ball z ρ, DifferentiableAt ℂ (deriv f) η := fun η hη =>
    hf'.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hη))
  have hbound : ∀ ξ ∈ closedBall z s, ‖deriv f ξ - deriv f z‖ ≤ M / ρ ^ 2 * s := by
    intro ξ hξ
    have h3 := (convex_ball z ρ).norm_image_sub_le_of_norm_deriv_le hd2 h2 (mem_ball_self hρ)
      (hball hξ)
    have h4 : ‖ξ - z‖ ≤ s := by rw [← dist_eq_norm]; exact mem_closedBall.1 hξ
    calc ‖deriv f ξ - deriv f z‖ ≤ M / ρ / ρ * ‖ξ - z‖ := h3
      _ ≤ M / ρ / ρ * s := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = M / ρ ^ 2 * s := by rw [div_div, sq]
  have hmv := (convex_closedBall z s).norm_image_sub_le_of_norm_deriv_le
    (fun ξ hξ => (hg ξ hξ).differentiableAt)
    (fun ξ hξ => by rw [(hg ξ hξ).deriv]; exact hbound ξ hξ)
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have he : f w - deriv f z * (w - z) - (f z - deriv f z * (z - z)) =
      f w - f z - deriv f z * (w - z) := by ring
  rw [he] at hmv
  calc ‖f w - f z - deriv f z * (w - z)‖ ≤ M / ρ ^ 2 * s * ‖w - z‖ := hmv
    _ = M / ρ ^ 2 * ‖w - z‖ ^ 2 := by rw [hs]; ring

/-- The `z`-derivative at `z₀` of a family of measurable functions, complex differentiable in `z`
at `z₀`, is measurable: it is the limit of the difference quotients. -/
theorem measurable_deriv {ξ : ℂ → Plane → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hξm : ∀ z ∈ ball z₀ r, Measurable (ξ z))
    (hd : ∀ y, DifferentiableAt ℂ (fun z => ξ z y) z₀) :
    Measurable fun y => deriv (fun z => ξ z y) z₀ := by
  set h : ℕ → ℝ := fun n => r / 2 * (1 / ((n : ℝ) + 1)) with hh
  have hpos : ∀ n, 0 < h n := fun n => by rw [hh]; positivity
  have hmem : ∀ n, z₀ + (h n : ℂ) ∈ ball z₀ r := fun n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (hpos n).le]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    show r / 2 * (1 / ((n : ℝ) + 1)) < r
    nlinarith
  have hlim : Tendsto (fun n => z₀ + (h n : ℂ)) atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto h atTop (𝓝 0) := by
        have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
        rwa [mul_zero] at h2
      have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => z₀) atTop (𝓝 z₀)).add
        ((Complex.continuous_ofReal.tendsto 0).comp h1)
      rwa [Complex.ofReal_zero, add_zero] at h2
    · rw [mem_compl_singleton_iff, ne_eq, add_eq_left]
      exact Complex.ofReal_ne_zero.2 (hpos n).ne'
  refine measurable_of_tendsto_metrizable
    (f := fun n y => slope (fun z => ξ z y) z₀ (z₀ + h n)) (fun n => ?_) ?_
  · have h1 := hξm _ (hmem n)
    have h2 := hξm _ (mem_ball_self hr)
    simp only [slope_def_module]
    fun_prop
  · exact tendsto_pi_nhds.2 fun y =>
      (hasDerivAt_iff_tendsto_slope.1 (hd y).hasDerivAt).comp hlim

end BandDataSrc

/-! ### `L²` functions -/

/-- `toL2CFun f = f` almost everywhere for `f ∈ L²`. -/
theorem BandDataSrc.coeFn_toL2CFun {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    (toL2CFun f : Plane → ℂ) =ᵐ[volume] f := by
  rw [toL2CFun, dite_eq_left hf]
  exact hf.coeFn_toLp

/-- `toL2CFun` commutes with complex conjugation. -/
theorem toL2CFun_conj (f : Plane → ℂ) :
    toL2CFun (fun y => starRingEnd ℂ (f y)) = conjL2 (toL2CFun f) := by
  by_cases hf : MemLp f 2 volume
  · have hc := BandDataSrc.memLp_conj hf
    refine Lp.ext ?_
    filter_upwards [BandDataSrc.coeFn_toL2CFun hc, coeFn_conjL2 (toL2CFun f),
      BandDataSrc.coeFn_toL2CFun hf] with y h1 h2 h3
    rw [h1, h2, h3]
  · have hc : ¬MemLp (fun y => starRingEnd ℂ (f y)) 2 volume := fun h =>
      hf (by simpa only [Complex.conj_conj] using BandDataSrc.memLp_conj h)
    rw [toL2CFun, dite_eq_right hc, toL2CFun, dite_eq_right hf, map_zero]

/-- `‖ξ m‖₂ ≤ C ‖m‖₂` for a measurable multiplier `|ξ| ≤ C`. -/
theorem norm_toL2CFun_mul_le {ξ m : Plane → ℂ} {C : ℝ} (hξ : Measurable ξ)
    (hb : ∀ y, ‖ξ y‖ ≤ C) (hm : MemLp m 2 volume) :
    ‖toL2CFun (fun y => ξ y * m y)‖ ≤ C * (eLpNorm m 2 volume).toReal := by
  rw [← Lp.norm_toLp m hm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards
    [BandDataSrc.coeFn_toL2CFun (BandDataSrc.memLp_mul hξ.aestronglyMeasurable hb hm),
      hm.coeFn_toLp] with y h1 h2
  rw [h1, h2, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

/-- Holomorphic families of bounded multipliers of a fixed `L²` function are holomorphic in
`L²`. -/
theorem differentiableOn_toL2CFun {U : Set ℂ} (hU : IsOpen U) {ξ : ℂ → Plane → ℂ}
    {m : Plane → ℂ} {C : ℝ} (hξm : ∀ z ∈ U, Measurable (ξ z))
    (hholo : ∀ y, DifferentiableOn ℂ (fun z => ξ z y) U) (hbd : ∀ z ∈ U, ∀ y, ‖ξ z y‖ ≤ C)
    (hm : MemLp m 2 volume) :
    DifferentiableOn ℂ (fun z => toL2CFun fun y => ξ z y * m y) U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ ε = 3 * r := ⟨ε / 3, by positivity, by ring⟩
  have hrU : ball z₀ r ⊆ U := (ball_subset_ball (by linarith)).trans hεU
  set D : Plane → ℂ := fun y => deriv (fun w => ξ w y) z₀
  have htay : ∀ y, ‖D y‖ ≤ C / r ∧ ∀ w ∈ ball z₀ r,
      ‖ξ w y - ξ z₀ y - D y * (w - z₀)‖ ≤ C / r ^ 2 * ‖w - z₀‖ ^ 2 := fun y =>
    BandDataSrc.norm_sub_sub_deriv_le hr ((hholo y).mono hεU) fun w hw => hbd w (hεU hw) y
  have hDm : Measurable D := BandDataSrc.measurable_deriv hr (fun w hw => hξm w (hrU hw))
    fun y => (hholo y).differentiableAt (hU.mem_nhds hz₀)
  have hF : ∀ w ∈ U, MemLp (fun y => ξ w y * m y) 2 volume := fun w hw =>
    BandDataSrc.memLp_mul (hξm w hw).aestronglyMeasurable (hbd w hw) hm
  have hF' : MemLp (fun y => D y * m y) 2 volume :=
    BandDataSrc.memLp_mul hDm.aestronglyMeasurable (fun y => (htay y).1) hm
  have hbound : ∀ w ∈ ball z₀ r,
      ‖(toL2CFun fun y => ξ w y * m y) - (toL2CFun fun y => ξ z₀ y * m y) -
        (w - z₀) • toL2CFun (fun y => D y * m y)‖ ≤
        C / r ^ 2 * ‖w - z₀‖ ^ 2 * ‖hm.toLp m‖ := by
    intro w hw
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub ((toL2CFun fun y => ξ w y * m y) -
        toL2CFun fun y => ξ z₀ y * m y) ((w - z₀) • toL2CFun fun y => D y * m y),
      Lp.coeFn_sub (toL2CFun fun y => ξ w y * m y) (toL2CFun fun y => ξ z₀ y * m y),
      Lp.coeFn_smul (w - z₀) (toL2CFun fun y => D y * m y),
      BandDataSrc.coeFn_toL2CFun (hF w (hrU hw)), BandDataSrc.coeFn_toL2CFun (hF z₀ hz₀),
      BandDataSrc.coeFn_toL2CFun hF', hm.coeFn_toLp] with y h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, h7, smul_eq_mul]
    calc ‖ξ w y * m y - ξ z₀ y * m y - (w - z₀) * (D y * m y)‖
        = ‖ξ w y - ξ z₀ y - D y * (w - z₀)‖ * ‖m y‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ C / r ^ 2 * ‖w - z₀‖ ^ 2 * ‖m y‖ :=
        mul_le_mul_of_nonneg_right ((htay y).2 w hw) (norm_nonneg _)
  have hderiv : HasDerivAt (fun z => toL2CFun fun y => ξ z y * m y)
      (toL2CFun fun y => D y * m y) z₀ := by
    rw [hasDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound (C / r ^ 2 * ‖hm.toLp m‖) ?_).trans_isLittleO
      (Asymptotics.isLittleO_pow_sub_sub z₀ one_lt_two)
    filter_upwards [ball_mem_nhds z₀ hr] with w hw
    rw [norm_pow, norm_norm]
    calc _ ≤ C / r ^ 2 * ‖w - z₀‖ ^ 2 * ‖hm.toLp m‖ := hbound w hw
      _ = C / r ^ 2 * ‖hm.toLp m‖ * ‖w - z₀‖ ^ 2 := by ring
  exact hderiv.differentiableAt.differentiableWithinAt

/-! ### The active sources -/

namespace BandSites

variable {ι : Type*} (S : BandSites ι) (κc : BandConsts) (i : ι)

private theorem xi_eq
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) (z : ℂ) (y : Plane) :
    S.xi κc i z y = hsv.some.ξ (z + (Real.log (S.κ / S.t i) : ℂ))
      ((S.t i / S.κ) • y - S.t i • S.x i) := by
  rw [xi, nativeXi, dite_eq_left hsv]

/-- The band-unit coordinate `ξ̂_i(z)` is measurable. -/
theorem measurable_xi
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) (z : ℂ) : Measurable (S.xi κc i z) := by
  rw [show S.xi κc i z = _ from funext (xi_eq S κc i hsv z)]
  exact (hsv.some.measurable _).comp ((continuous_const_smul _).sub continuous_const).measurable

/-- `|ξ̂_i(z)| ≤ C` where `z + log(κ/t_i)` lies in the site disk. -/
theorem norm_xi_le
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) {z : ℂ}
    (hz : z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) (y : Plane) :
    ‖S.xi κc i z y‖ ≤ κc.Cξ := by
  rw [xi_eq S κc i hsv]
  exact hsv.some.bound _ hz _

/-- `ξ̂_i(z̄) = conj ξ̂_i(z)`. -/
theorem xi_conj
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) {z : ℂ}
    (hz : z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) (y : Plane) :
    S.xi κc i (starRingEnd ℂ z) y = starRingEnd ℂ (S.xi κc i z y) := by
  rw [xi_eq S κc i hsv, xi_eq S κc i hsv, ← hsv.some.conj_eq _ hz, map_add,
    Complex.conj_ofReal]

/-- `f_i(z) = ξ̂_i(z) μ̂_i` almost everywhere. -/
theorem coeFn_actSrc
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) (hdens : MemLp (dens (S.bs (S.Y i))) 2 volume) {z : ℂ}
    (hz : z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) :
    (S.actSrc κc i z : Plane → ℂ) =ᵐ[volume]
      fun y => S.xi κc i z y * (dens (S.bs (S.Y i)) y : ℂ) :=
  BandDataSrc.coeFn_toL2CFun
    (BandDataSrc.memLp_mul (S.measurable_xi κc i hsv z).aestronglyMeasurable
      (S.norm_xi_le κc i hsv hz) (BandDataSrc.memLp_ofReal hdens))

/-- `‖f_i(z)‖ ≤ C ‖μ̂_i‖₂`. -/
theorem norm_actSrc_le
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) (hdens : MemLp (dens (S.bs (S.Y i))) 2 volume) {z : ℂ}
    (hz : z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) :
    ‖S.actSrc κc i z‖ ≤ κc.Cξ * (eLpNorm (dens (S.bs (S.Y i))) 2 volume).toReal := by
  have h := norm_toL2CFun_mul_le (S.measurable_xi κc i hsv z) (S.norm_xi_le κc i hsv hz)
    (BandDataSrc.memLp_ofReal hdens)
  rwa [BandDataSrc.eLpNorm_ofReal hdens.aestronglyMeasurable] at h

/-- `f_i(z̄) = conj f_i(z)`. -/
theorem actSrc_conj
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) {z : ℂ}
    (hz : z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) :
    S.actSrc κc i (starRingEnd ℂ z) = conjL2 (S.actSrc κc i z) := by
  rw [actSrc, actSrc, ← toL2CFun_conj]
  congr 1
  funext y
  rw [S.xi_conj κc i hsv hz, map_mul, Complex.conj_ofReal]

/-- `f_i` is holomorphic where `z + log(κ/t_i)` lies in the site disk. -/
theorem differentiableOn_actSrc
    (hsv : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ)) (hdens : MemLp (dens (S.bs (S.Y i))) 2 volume) {U : Set ℂ} (hUo : IsOpen U)
    (hU : ∀ z ∈ U, z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) :
    DifferentiableOn ℂ (S.actSrc κc i) U := by
  refine differentiableOn_toL2CFun (ξ := S.xi κc i)
    (m := fun y => (dens (S.bs (S.Y i)) y : ℂ)) hUo (fun z _ => S.measurable_xi κc i hsv z)
    (fun y => ?_) (fun z hz => S.norm_xi_le κc i hsv (hU z hz)) (BandDataSrc.memLp_ofReal hdens)
  rw [show (fun z => S.xi κc i z y) = _ from funext fun z => xi_eq S κc i hsv z y]
  exact (hsv.some.holo _).comp (differentiableOn_id.add_const _) fun z hz => hU z hz

end BandSites

end LTSmallExp.Comparison
