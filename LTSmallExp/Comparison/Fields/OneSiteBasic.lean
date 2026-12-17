import LTSmallExp.Comparison.Fields.Band
import LTFixedRank.Cut.Fields.Holder

/-!
# One site: densities and complex momenta (paper, Section 8, lines 1206–1207, 1436–1437)

Proofs of the basic one-site estimates stated in `Comparison/Fields/OneSite.lean`.

* (B1) `eLpNorm_dens_bound`: in native units the site densities have bounded `L^p` norm. The
  rescaled core `W` has `∫ W^p ≤ 3/L₁(g) ≤ 3g/c` by its price bound and mass at least `2πg`, and
  `X^{1/(1+g)} ≤ X + g`; the rescaled tail is at most `e^{-1/g} e^{-10⁵|y|}` (Minkowski).
* (B2) `tail_div_mass_bound`: the mass of the well is at least `2πg` (or `0` if the tail is not
  integrable), and `e^{-1/(2g)} ≤ 2g`.
* Complex momenta, `re_pairC_conj_le_sqrt`: heat subordination
  `G_k(x) = ∫₀^∞ e^{-k²t} h_t(x) dt` extends from real momenta to the sector `|Im k| < Re k` by
  the identity theorem, and Fubini (justified by Young's inequality) gives
  `⟨s̄, G_k s⟩ = ∫₀^∞ e^{-k²t} A(t) dt` with `A(t) = ∬ s̄(y) h_t(y - x) s(x) = ‖h_{t/2} * s‖₂²`
  (semigroup law). Hence `Re ⟨s̄, G_k s⟩ ≤ ∫₀^∞ e^{-t Re k²} A(t) dt = ⟨s̄, G_{√(Re k²)} s⟩`. For
  `Re k < 0` the integral defining `besselK0C` diverges, so the pairing at `k` vanishes.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1 rescale besselK0C besselK0 freeKernel heatKernel)
open LTFixedRank.Exps (p r Q)

namespace OneSiteBasic

/-! ### (B1), (B2) -/

/-- `e^{-1/u} ≤ u` for `u > 0`. -/
lemma exp_neg_inv_le {u : ℝ} (hu : 0 < u) : Real.exp (-(1 / u)) ≤ u := by
  have h := Real.add_one_le_exp (1 / u)
  rw [Real.exp_neg]
  calc (Real.exp (1 / u))⁻¹ ≤ (1 / u)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
    _ = u := by rw [one_div, inv_inv]

section Densities

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

lemma mass_core_ge (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    2 * Real.pi * g ≤ mass Cc := by
  have h1 := H.template.abs_mass_sub_le
  rw [mass_rescale H.t_pos] at h1
  have h2 := (abs_le.1 h1).1
  have h3 : ν * (4 * Real.pi * g) ≤ 1 / 2 * (4 * Real.pi * g) :=
    mul_le_mul_of_nonneg_right hν (by positivity)
  linarith

lemma integrable_core (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    Integrable Cc := by
  refine Integrable.of_integral_ne_zero ?_
  have := mass_core_ge H hν hg
  have : 0 < mass Cc := lt_of_lt_of_le (by positivity) this
  exact this.ne'

/-- The mass of the well is at least `2πg` if the tail is integrable, and `0` otherwise. -/
lemma mass_ge_or_eq_zero (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    (Integrable σ ∧ 2 * Real.pi * g ≤ mass (Cc + σ)) ∨ mass (Cc + σ) = 0 := by
  have hC := integrable_core H hν hg
  by_cases hσ : Integrable σ
  · refine Or.inl ⟨hσ, ?_⟩
    have h1 : mass (Cc + σ) = mass Cc + mass σ := integral_add hC hσ
    have h2 : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
    linarith [mass_core_ge H hν hg]
  · refine Or.inr (integral_undef fun h => hσ ?_)
    have := h.sub hC
    simpa using this

/-- `X^{1/(1+g)} ≤ X + g` (weighted arithmetic–geometric means against `1`). -/
lemma rpow_inv_one_add_le {X g : ℝ} (hX : 0 ≤ X) (hg : 0 < g) : X ^ (1 + g)⁻¹ ≤ X + g := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1 + g)⁻¹) (w₂ := g / (1 + g))
    (p₁ := X) (p₂ := 1) (by positivity) (by positivity) hX zero_le_one (by field_simp)
  rw [Real.one_rpow, mul_one] at h
  have h1 : (1 + g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : g / (1 + g) ≤ g := div_le_self hg.le (by linarith)
  nlinarith

lemma p_pos (hg : 0 < g) : 0 < p g := by simp only [p]; linarith

lemma toReal_ofReal_p (hg : 0 < g) : (ENNReal.ofReal (p g)).toReal = 1 + g :=
  ENNReal.toReal_ofReal (p_pos hg).le

lemma rescale_add (t : ℝ) (x : Plane) (A B : Plane → ℝ) :
    rescale t x (A + B) = rescale t x A + rescale t x B := by
  funext y; simp only [rescale, Pi.add_apply]; ring

lemma eLpNorm_dens (q : ℝ≥0∞) (Y : Plane → ℝ) :
    eLpNorm (dens Y) q volume = ENNReal.ofReal |(mass Y)⁻¹| * eLpNorm Y q volume := by
  have : dens Y = (mass Y)⁻¹ • Y := by funext y; simp [dens, div_eq_inv_mul]
  rw [this, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

/-- The rescaled core has `L^p` norm at most `(3/c + 1) g`, by its price bound. -/
lemma eLpNorm_core_le {c : ℝ} (hc : 0 < c) (hL : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → c / γ ≤ L1 γ)
    (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hg1 : g ≤ 1) :
    eLpNorm (rescale t x Cc) (ENNReal.ofReal (p g)) volume ≤
      ENNReal.ofReal ((3 / c + 1) * g) := by
  have hadm := H.template.admissible
  have hW0 : ∀ y, 0 ≤ rescale t x Cc y := hadm.2.1
  have hWp : MemLp (rescale t x Cc) (ENNReal.ofReal (p g)) := hadm.2.2.1
  rw [hWp.eLpNorm_eq_integral_rpow_norm (by simpa using p_pos hg) ENNReal.ofReal_ne_top,
    toReal_ofReal_p hg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint : ∫ y, ‖rescale t x Cc y‖ ^ (1 + g) = ∫ y, rescale t x Cc y ^ p g := by
    congr 1; funext y; rw [Real.norm_of_nonneg (hW0 y)]; rfl
  rw [hint]
  have hprice := H.template.price_le
  rw [price_eq] at hprice
  have hL1 := hL g hg hg1
  have hI0 : 0 ≤ ∫ y, rescale t x Cc y ^ p g :=
    integral_nonneg fun y => Real.rpow_nonneg (hW0 y) _
  have hI : ∫ y, rescale t x Cc y ^ p g ≤ 3 * g / c := by
    have h1 : c / g * ∫ y, rescale t x Cc y ^ p g ≤ 3 :=
      le_trans (mul_le_mul_of_nonneg_right hL1 hI0) hprice
    rw [le_div_iff₀ hc]
    rw [div_mul_eq_mul_div, div_le_iff₀ hg] at h1
    linarith
  calc (∫ y, rescale t x Cc y ^ p g) ^ (1 + g)⁻¹ ≤ (3 * g / c) ^ (1 + g)⁻¹ :=
        Real.rpow_le_rpow hI0 hI (by positivity)
    _ ≤ 3 * g / c + g := rpow_inv_one_add_le (by positivity) hg
    _ = (3 / c + 1) * g := by ring

/-- The rescaled tail is bounded by `e^{-1/g} e^{-10⁵|y|}`. -/
lemma rescale_tail_le (H : SiteHyp g ν β t x Cc σ) (y : Plane) :
    rescale t x σ y ≤ Real.exp (-(1 / g)) * Real.exp (-(10 ^ 5 * ‖y‖)) := by
  have ht := H.t_pos
  have h := H.tail_le (x + t⁻¹ • y)
  have hd : 10 ^ 5 * t * dist (x + t⁻¹ • y) x = 10 ^ 5 * ‖y‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    field_simp
  rw [profile, hd] at h
  calc rescale t x σ y = t⁻¹ ^ 2 * σ (x + t⁻¹ • y) := rfl
    _ ≤ t⁻¹ ^ 2 * (Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * ‖y‖))) := by gcongr
    _ = Real.exp (-(1 / g)) * Real.exp (-(10 ^ 5 * ‖y‖)) := by field_simp

/-- `‖e^{-10⁵|·|}‖_p ≤ 1` for `p ≥ 1`. -/
lemma eLpNorm_exp_le_one (hg : 0 < g) :
    eLpNorm (fun y : Plane => Real.exp (-(10 ^ 5 * ‖y‖))) (ENNReal.ofReal (p g)) volume ≤ 1 := by
  have hp := p_pos hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (by fun_prop : Measurable fun y : Plane => Real.exp (-(10 ^ 5 * ‖y‖))).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_le_one ?_ (by positivity)
  have e : ∀ y : Plane, ‖Real.exp (-(10 ^ 5 * ‖y‖))‖ₑ ^ p g =
      ENNReal.ofReal (Real.exp (-(10 ^ 5 * p g * ‖y - 0‖))) := by
    intro y
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le, ← Real.exp_mul, sub_zero]
    congr 2; ring
  simp_rw [e]
  rw [LTFixedRank.lintegral_exp_neg_norm (by positivity) 0, ENNReal.ofReal_le_one]
  have h1 : 1 ≤ p g := by simp only [p]; linarith
  rw [div_le_one (by positivity)]
  nlinarith [Real.pi_lt_four]

/-- The rescaled tail has `L^p` norm at most `e^{-1/g}`. -/
lemma eLpNorm_rescale_tail_le (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) :
    eLpNorm (rescale t x σ) (ENNReal.ofReal (p g)) volume ≤
      ENNReal.ofReal (Real.exp (-(1 / g))) := by
  have hm : AEStronglyMeasurable (rescale t x σ) volume :=
    (measurable_const.mul (H.tail_meas.comp
      ((measurable_const_add x).comp (measurable_const_smul t⁻¹)))).aestronglyMeasurable
  have h1 := eLpNorm_mono_real (p := ENNReal.ofReal (p g))
    (g := fun y : Plane => Real.exp (-(1 / g)) * Real.exp (-(10 ^ 5 * ‖y‖))) hm (fun y => by
    rw [Real.norm_of_nonneg (show 0 ≤ rescale t x σ y from
      mul_nonneg (by positivity) (H.tail_nonneg _))]
    exact rescale_tail_le H y)
  refine h1.trans ?_
  have e : (fun y : Plane => Real.exp (-(1 / g)) * Real.exp (-(10 ^ 5 * ‖y‖))) =
      Real.exp (-(1 / g)) • fun y : Plane => Real.exp (-(10 ^ 5 * ‖y‖)) := rfl
  rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ ENNReal.ofReal (Real.exp (-(1 / g))) * 1 := by gcongr; exact eLpNorm_exp_le_one hg
    _ = _ := mul_one _

end Densities

/-- (B1); see `Comparison.eLpNorm_dens_le`. -/
theorem eLpNorm_dens_bound : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      eLpNorm (dens (rescale t x (Cc + σ))) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal C ∧
      eLpNorm (dens (rescale t x Cc)) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, hL⟩ := LTFixedRank.L1_lower
  refine ⟨(3 / c + 1) / (2 * Real.pi) + 1, by positivity, fun β _ ν _ hν2 => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with g ⟨hg, hg1⟩
  intro t x Cc σ H
  have ht := H.t_pos
  have hW := eLpNorm_core_le hc hL H hg hg1
  have hmC := mass_core_ge H hν2 hg
  have hπ : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  constructor
  · rw [eLpNorm_dens, mass_rescale ht, rescale_add]
    rcases mass_ge_or_eq_zero H hν2 hg with ⟨_, hm⟩ | hm
    · have hmpos : 0 < mass (Cc + σ) := lt_of_lt_of_le (by positivity) hm
      rw [abs_of_pos (inv_pos.2 hmpos)]
      have hsum := (eLpNorm_add_le (μ := volume) (f := rescale t x Cc) (g := rescale t x σ)
        (p := ENNReal.ofReal (p g)) (by simp only [p]; simp; linarith)).trans
          (add_le_add hW (eLpNorm_rescale_tail_le H hg))
      have he := exp_neg_inv_le hg
      calc _ ≤ ENNReal.ofReal (mass (Cc + σ))⁻¹ *
            (ENNReal.ofReal ((3 / c + 1) * g) + ENNReal.ofReal (Real.exp (-(1 / g)))) := by
            gcongr
        _ = ENNReal.ofReal ((mass (Cc + σ))⁻¹ * ((3 / c + 1) * g + Real.exp (-(1 / g)))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc (mass (Cc + σ))⁻¹ * ((3 / c + 1) * g + Real.exp (-(1 / g)))
                ≤ (2 * Real.pi * g)⁻¹ * ((3 / c + 1) * g + g) := by
                  gcongr
              _ = (3 / c + 1) / (2 * Real.pi) + 1 / (2 * Real.pi) := by field_simp
              _ ≤ _ := by linarith
    · rw [hm, inv_zero, abs_zero, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  · rw [eLpNorm_dens, mass_rescale ht]
    have hmpos : 0 < mass Cc := lt_of_lt_of_le (by positivity) hmC
    rw [abs_of_pos (inv_pos.2 hmpos)]
    calc _ ≤ ENNReal.ofReal (mass Cc)⁻¹ * ENNReal.ofReal ((3 / c + 1) * g) := by gcongr
      _ = ENNReal.ofReal ((mass Cc)⁻¹ * ((3 / c + 1) * g)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (mass Cc)⁻¹ * ((3 / c + 1) * g) ≤ (2 * Real.pi * g)⁻¹ * ((3 / c + 1) * g) := by
                gcongr
            _ = (3 / c + 1) / (2 * Real.pi) := by field_simp
            _ ≤ _ := by linarith

/-- (B2); see `Comparison.tail_div_mass_le`. -/
theorem tail_div_mass_bound : ∀ β : ℝ, 0 < β → ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      ∀ y, σ y / mass (Cc + σ) ≤
        Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) := by
  intro β _ ν _ hν2
  filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
  intro t x Cc σ H y
  have ht := H.t_pos
  rcases mass_ge_or_eq_zero H hν2 hg with ⟨_, hm⟩ | hm
  · have hpos : 0 < mass (Cc + σ) := lt_of_lt_of_le (by positivity) hm
    rw [div_le_iff₀ hpos]
    have he : Real.exp (-(1 / (2 * g))) ≤ 2 * g := exp_neg_inv_le (by positivity)
    have hd : 0 ≤ t * dist y x := mul_nonneg ht.le dist_nonneg
    have h1 : Real.exp (-(10 ^ 5 * t * dist y x)) ≤ Real.exp (-(10 ^ 4 * t * dist y x)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-(1 / g)) = Real.exp (-(1 / (2 * g))) * Real.exp (-(1 / (2 * g))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have h3 : 2 * g ≤ mass (Cc + σ) := le_trans (by nlinarith [Real.pi_gt_three]) hm
    calc σ y ≤ profile g t x y := H.tail_le y
      _ = Real.exp (-(1 / (2 * g))) * Real.exp (-(1 / (2 * g))) * t ^ 2 *
            Real.exp (-(10 ^ 5 * t * dist y x)) := by rw [profile, h2]
      _ ≤ Real.exp (-(1 / (2 * g))) * (2 * g) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) := by
        gcongr
      _ ≤ Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
            mass (Cc + σ) := by
        have : 0 ≤ Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) := by
          positivity
        nlinarith
  · rw [hm, div_zero]; positivity

/-! ### Complex momenta -/

/-- `K₀(w) = 0` for `Re w ≤ 0` (the defining integral diverges). -/
lemma besselK0C_eq_zero {w : ℂ} (hw : w.re ≤ 0) : besselK0C w = 0 := by
  unfold besselK0C
  refine integral_undef fun h => ?_
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
    refine h.norm.mono' aestronglyMeasurable_const (Eventually.of_forall fun t => ?_)
    rw [norm_one, Complex.norm_exp]
    have : (-(w * (Real.cosh t : ℂ))).re = -(w.re * Real.cosh t) := by simp
    rw [this, Real.one_le_exp_iff]
    have := Real.cosh_pos t
    nlinarith
  rw [integrableOn_const_iff] at h1
  simp at h1

lemma greenC_eq_zero {k : ℂ} (hk : k.re ≤ 0) (x : Plane) : greenC k x = 0 := by
  rw [greenC, besselK0C_eq_zero (by simpa using mul_nonpos_of_nonpos_of_nonneg hk (norm_nonneg x)),
    mul_zero]

lemma pairC_eq_zero {k : ℂ} (hk : k.re ≤ 0) (s s' : Plane → ℂ) : pairC k s s' = 0 := by
  have h : ∀ y, potC k s' y = 0 := fun y => by
    simp only [potC, greenC_eq_zero hk, zero_mul, integral_zero]
  simp only [pairC, h, mul_zero, integral_zero]

/-- The Laplace transform `w ↦ ∫₀^∞ e^{-wt} h_t(x) dt` of the heat kernel at `x`. -/
def heatLaplace (x : Plane) (w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-(w * t)) * (heatKernel t x : ℂ)

lemma measurable_heatKernel_left (x : Plane) : Measurable fun t : ℝ => heatKernel t x := by
  unfold heatKernel; fun_prop

lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : Plane) : 0 ≤ heatKernel t x :=
  (LTFixedRank.FreeKernel.heatKernel_pos ht x).le

lemma norm_exp_mul_heat (w : ℂ) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖Complex.exp (-(w * t)) * (heatKernel t x : ℂ)‖ = Real.exp (-(w.re * t)) * heatKernel t x := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (heatKernel_nonneg ht x)]
  simp

lemma re_gt_of_mem_ball {w₀ : ℂ} {b : ℝ} (hb : b = w₀.re / 2) :
    ∀ w ∈ ball w₀ b, b < w.re := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := Complex.abs_re_le_norm (w - w₀)
  rw [Complex.sub_re] at h1
  have h2 := (abs_lt.1 (h1.trans_lt hw)).1
  linarith

lemma measurable_exp_mul_heat (x : Plane) (w : ℂ) :
    Measurable fun t : ℝ => Complex.exp (-(w * t)) * (heatKernel t x : ℂ) := by
  have := measurable_heatKernel_left x
  fun_prop

lemma integrable_exp_mul_heat {x : Plane} (hx : x ≠ 0) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    Integrable (fun t : ℝ => Complex.exp (-(w₀ * t)) * (heatKernel t x : ℂ))
      (volume.restrict (Ioi 0)) := by
  have hu : 0 < Real.sqrt w₀.re := Real.sqrt_pos.2 hw₀
  refine (LTFixedRank.FreeKernel.integrableOn_subInt hu hx).mono'
    (measurable_exp_mul_heat x w₀).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_exp_mul_heat w₀ ht x, LTFixedRank.FreeKernel.subInt, Real.sq_sqrt hw₀.le]

lemma integrable_mul_exp_mul_heat (x : Plane) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => t * Real.exp (-(b * t)) * heatKernel t x)
      (volume.restrict (Ioi 0)) := by
  refine ((exp_neg_integrableOn_Ioi 0 hb).const_mul (4 * Real.pi)⁻¹).mono'
    ((measurable_id.mul (by fun_prop)).mul (measurable_heatKernel_left x)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by have := heatKernel_nonneg ht x; positivity)]
  have h1 := LTFixedRank.FreeKernel.heatKernel_le ht x
  calc t * Real.exp (-(b * t)) * heatKernel t x
      ≤ t * Real.exp (-(b * t)) * (4 * Real.pi * t)⁻¹ := by gcongr
    _ = (4 * Real.pi)⁻¹ * Real.exp (-b * t) := by rw [neg_mul]; field_simp

lemma norm_deriv_exp_mul_heat_le {x : Plane} {w₀ : ℂ} {b : ℝ} (hb : b = w₀.re / 2) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ ball w₀ b,
      ‖-(t : ℂ) * Complex.exp (-(w * t)) * (heatKernel t x : ℂ)‖ ≤
        t * Real.exp (-(b * t)) * heatKernel t x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  intro w hw
  rw [mul_assoc, norm_mul, norm_exp_mul_heat w ht x, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg ht.le, ← mul_assoc]
  have := re_gt_of_mem_ball hb w hw
  have := heatKernel_nonneg ht x
  gcongr

lemma hasDerivAt_exp_mul_heat (x : Plane) (w₀ : ℂ) (b : ℝ) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ ball w₀ b,
      HasDerivAt (fun w : ℂ => Complex.exp (-(w * t)) * (heatKernel t x : ℂ))
        (-(t : ℂ) * Complex.exp (-(w * t)) * (heatKernel t x : ℂ)) w := by
  filter_upwards with t
  intro w _
  have h1 : HasDerivAt (fun w : ℂ => -(w * t)) (-(1 * t)) w :=
    ((hasDerivAt_id w).mul_const (t : ℂ)).neg
  have h2 := (h1.cexp).mul_const (heatKernel t x : ℂ)
  convert h2 using 1
  ring

/-- The Laplace transform of the heat kernel is holomorphic in `Re w > 0` (differentiation
under the integral). -/
lemma hasDerivAt_heatLaplace {x : Plane} (hx : x ≠ 0) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasDerivAt (heatLaplace x)
      (∫ t in Ioi (0 : ℝ), -(t : ℂ) * Complex.exp (-(w₀ * t)) * (heatKernel t x : ℂ)) w₀ := by
  have hb : 0 < w₀.re / 2 := by positivity
  have hm' : Measurable fun t : ℝ =>
      -(t : ℂ) * Complex.exp (-(w₀ * t)) * (heatKernel t x : ℂ) := by
    have := measurable_heatKernel_left x
    fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hb)
    (Eventually.of_forall fun w => (measurable_exp_mul_heat x w).aestronglyMeasurable)
    (integrable_exp_mul_heat hx hw₀) hm'.aestronglyMeasurable (norm_deriv_exp_mul_heat_le rfl)
    (integrable_mul_exp_mul_heat x hb) (hasDerivAt_exp_mul_heat x w₀ _)).2

lemma differentiableOn_heatLaplace {x : Plane} (hx : x ≠ 0) :
    DifferentiableOn ℂ (heatLaplace x) {w : ℂ | 0 < w.re} :=
  fun _ hw => (hasDerivAt_heatLaplace hx hw).differentiableAt.differentiableWithinAt

lemma heatLaplace_ofReal {u : ℝ} (hu : 0 < u) {x : Plane} (hx : x ≠ 0) :
    heatLaplace x ((u : ℂ) ^ 2) = (freeKernel u x : ℂ) := by
  rw [LTFixedRank.freeKernel_eq_integral_heatKernel hu hx, ← integral_complex_ofReal, heatLaplace]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast
  rfl

lemma greenC_ofReal (u : ℝ) (x : Plane) : greenC (u : ℂ) x = (freeKernel u x : ℂ) := by
  rw [greenC, ← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal, LTFixedRank.freeKernel]
  push_cast
  rfl

/-- The sector `|Im k| < Re k`. -/
def sector : Set ℂ := {k | |k.im| < k.re}

lemma isOpen_sector : IsOpen sector :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re

lemma convex_sector : Convex ℝ sector := by
  intro a ha b hb θ φ hθ hφ hθφ
  simp only [sector, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul] at ha hb ⊢
  rw [abs_lt] at ha hb ⊢
  rcases hθ.lt_or_eq with hθ' | rfl
  · constructor <;> nlinarith
  · simp only [zero_add] at hθφ
    subst hθφ
    constructor <;> linarith

lemma sector_re_pos {k : ℂ} (hk : k ∈ sector) : 0 < k.re :=
  lt_of_le_of_lt (abs_nonneg _) hk

lemma sector_sq_re_pos {k : ℂ} (hk : k ∈ sector) : 0 < (k ^ 2).re := by
  have h := abs_lt.1 (show |k.im| < k.re from hk)
  have : (k ^ 2).re = k.re ^ 2 - k.im ^ 2 := by simp [sq]
  rw [this]
  nlinarith

lemma mem_sector_of {k : ℂ} (h1 : 0 < k.re) (h2 : 0 < (k ^ 2).re) : k ∈ sector := by
  have : (k ^ 2).re = k.re ^ 2 - k.im ^ 2 := by simp [sq]
  rw [this] at h2
  show |k.im| < k.re
  exact abs_lt_of_sq_lt_sq (by linarith) h1.le

/-- Heat subordination at complex momenta in the sector `|Im k| < Re k`. -/
lemma greenC_eq_heatLaplace {k : ℂ} (hk : k ∈ sector) {x : Plane} (hx : x ≠ 0) :
    greenC k x = heatLaplace x (k ^ 2) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hf : AnalyticOnNhd ℂ (fun k => greenC k x) sector := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_sector
    refine DifferentiableOn.const_mul ?_ _
    refine LTFixedRank.differentiableOn_besselK0C.comp
      (differentiable_id.mul_const _).differentiableOn fun k hk => ?_
    show 0 < (k * (‖x‖ : ℂ)).re
    rw [Complex.re_mul_ofReal]
    exact mul_pos (sector_re_pos hk) hxn
  have hg : AnalyticOnNhd ℂ (fun k => heatLaplace x (k ^ 2)) sector := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_sector
    exact (differentiableOn_heatLaplace hx).comp (differentiable_pow 2).differentiableOn
      fun k hk => sector_sq_re_pos hk
  have h1 : (1 : ℂ) ∈ sector := by simp [sector]
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), greenC z x = heatLaplace x (z ^ 2) := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    rw [greenC_ofReal, heatLaplace_ofReal hu hx]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg convex_sector.isPreconnected h1 hfreq hk

/-! ### Heat representation of the pairing -/

lemma lintegral_sq_ne_top {s : Plane → ℂ} (hs2 : MemLp s 2) : ∫⁻ x, ‖s x‖ₑ ^ (2 : ℝ) ≠ ∞ := by
  have h := hs2.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hs2.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat] at h
  exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h).ne

/-- Young's inequality `∬ |s(y)| G(y - x) |s(x)| ≤ ‖s‖₂² ‖G‖₁`, in the form needed below. -/
lemma lintegral_young_ne_top {s : Plane → ℂ} (hs : Measurable s) (hs2 : MemLp s 2)
    {G : Plane → ℝ≥0∞} (hG : Measurable G) (hGi : ∫⁻ x, G x ≠ ∞) :
    ∫⁻ q : Plane × Plane, ‖s q.1‖ₑ * G (q.1 - q.2) * ‖s q.2‖ₑ ∂(volume.prod volume) ≠ ∞ := by
  have hm : Measurable fun q : Plane × Plane => ‖s q.1‖ₑ * G (q.1 - q.2) * ‖s q.2‖ₑ :=
    ((hs.eNorm.comp measurable_fst).mul (hG.comp (measurable_fst.sub measurable_snd))).mul
      (hs.eNorm.comp measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  have h := LTFixedRank.lintegral_mul_sub_le (μ := (volume : Measure Plane))
    (f := fun y => ‖s y‖ₑ) (g := G) (h := fun x => ‖s x‖ₑ)
    hs.eNorm.aemeasurable hG hs.eNorm.aemeasurable (a := 2) (b := 1) (c := 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ne_top_of_le_ne_top ?_ h
  have h2 := lintegral_sq_ne_top hs2
  simp only [ENNReal.rpow_one, div_one]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hGi) ?_ <;>
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) h2

/-- The heat pairing `A(t) = ∬ s̄(y) h_t(y - x) s(x)`. -/
def heatPair (s : Plane → ℂ) (t : ℝ) : ℂ :=
  ∫ q : Plane × Plane, conj (s q.1) * (heatKernel t (q.1 - q.2) : ℂ) * s q.2 ∂(volume.prod volume)

/-- The integrand of the heat representation of `pairC k s̄ s`. -/
def pairInt (k : ℂ) (s : Plane → ℂ) (q : Plane × Plane) (t : ℝ) : ℂ :=
  conj (s q.1) * (Complex.exp (-(k ^ 2 * t)) * (heatKernel t (q.1 - q.2) : ℂ)) * s q.2

lemma measurable_pairInt (k : ℂ) {s : Plane → ℂ} (hs : Measurable s) :
    Measurable (Function.uncurry (pairInt k s)) := by
  have h1 : Measurable fun p : (Plane × Plane) × ℝ => heatKernel p.2 (p.1.1 - p.1.2) := by
    unfold heatKernel; fun_prop
  have h2 : Measurable fun p : (Plane × Plane) × ℝ => conj (s p.1.1) :=
    Complex.continuous_conj.measurable.comp (hs.comp (measurable_fst.comp measurable_fst))
  have h3 : Measurable fun p : (Plane × Plane) × ℝ => s p.1.2 :=
    hs.comp (measurable_snd.comp measurable_fst)
  have h4 : Measurable fun p : (Plane × Plane) × ℝ => Complex.exp (-(k ^ 2 * (p.2 : ℂ))) := by
    fun_prop
  exact (h2.mul (h4.mul (Complex.measurable_ofReal.comp h1))).mul h3

lemma eNorm_pairInt {k : ℂ} (hk : 0 < (k ^ 2).re) (s : Plane → ℂ) (q : Plane × Plane) {t : ℝ}
    (ht : 0 < t) :
    ‖pairInt k s q t‖ₑ = ‖s q.1‖ₑ *
      ENNReal.ofReal (LTFixedRank.FreeKernel.subInt (Real.sqrt (k ^ 2).re) (q.1 - q.2, t)) *
        ‖s q.2‖ₑ := by
  rw [pairInt, eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp _ * _),
    norm_exp_mul_heat _ ht, LTFixedRank.FreeKernel.subInt, Real.sq_sqrt hk.le, RCLike.eNorm_conj]

lemma integrable_pairInt {k : ℂ} (hk : 0 < (k ^ 2).re) {s : Plane → ℂ} (hs : Measurable s)
    (hs2 : MemLp s 2) :
    Integrable (Function.uncurry (pairInt k s))
      ((volume.prod volume).prod (volume.restrict (Ioi 0))) := by
  set κ := Real.sqrt (k ^ 2).re
  have hκ : 0 < κ := Real.sqrt_pos.2 hk
  have hm := measurable_pairInt k hs
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hSm : Measurable fun p : Plane × ℝ => ENNReal.ofReal (LTFixedRank.FreeKernel.subInt κ p) :=
    ENNReal.measurable_ofReal.comp (LTFixedRank.FreeKernel.measurable_subInt κ)
  set G : Plane → ℝ≥0∞ := fun w =>
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (LTFixedRank.FreeKernel.subInt κ (w, t))
  have hG : Measurable G := hSm.lintegral_prod_right'
  have hGi : ∫⁻ w, G w ≠ ∞ := by
    have e : ∫⁻ w, G w = ∫⁻ p, ENNReal.ofReal (LTFixedRank.FreeKernel.subInt κ p)
        ∂(volume.prod (volume.restrict (Ioi 0))) := (lintegral_prod _ hSm.aemeasurable).symm
    rw [e]
    exact ne_top_of_le_ne_top (LTFixedRank.FreeKernel.integrable_subInt hκ).hasFiniteIntegral.ne
      (lintegral_mono fun p => Real.ofReal_le_eNorm _)
  have e : ∀ q : Plane × Plane, ∫⁻ t in Ioi (0 : ℝ), ‖Function.uncurry (pairInt k s) (q, t)‖ₑ =
      ‖s q.1‖ₑ * G (q.1 - q.2) * ‖s q.2‖ₑ := by
    intro q
    simp only [Function.uncurry_apply_pair]
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => eNorm_pairInt hk s q ht),
      lintegral_mul_const' _ _ eNorm_ne_top, lintegral_const_mul' _ _ eNorm_ne_top]
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  simp_rw [e]
  exact (lintegral_young_ne_top hs hs2 hG hGi).lt_top

lemma potC_eq {k : ℂ} (hk : k ∈ sector) (s : Plane → ℂ) (y : Plane) :
    potC k s y = ∫ x, ∫ t in Ioi (0 : ℝ),
      Complex.exp (-(k ^ 2 * t)) * (heatKernel t (y - x) : ℂ) * s x := by
  refine integral_congr_ae ?_
  have hy : ∀ᵐ x : Plane, x ≠ y := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure Plane)) y)
    simpa using this
  filter_upwards [hy] with x hx
  rw [greenC_eq_heatLaplace hk (sub_ne_zero.2 (Ne.symm hx)), heatLaplace, integral_mul_const]

/-- Heat representation `⟨s̄, G_k s⟩ = ∫₀^∞ e^{-k²t} A(t) dt` in the sector. -/
lemma pairC_eq_integral {k : ℂ} (hk : k ∈ sector) {s : Plane → ℂ} (hs : Measurable s)
    (hs2 : MemLp s 2) :
    pairC k (fun y => conj (s y)) s =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(k ^ 2 * t)) * heatPair s t ∧
      IntegrableOn (fun t : ℝ => Complex.exp (-(k ^ 2 * t)) * heatPair s t) (Ioi 0) := by
  have hI := integrable_pairInt (sector_sq_re_pos hk) hs hs2
  have h1 : ∀ y, conj (s y) * potC k s y = ∫ x, ∫ t in Ioi (0 : ℝ), pairInt k s (y, x) t := by
    intro y
    rw [potC_eq hk, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [pairInt]
    ring
  have h2 : ∀ t : ℝ, ∫ q, pairInt k s q t ∂(volume.prod volume) =
      Complex.exp (-(k ^ 2 * t)) * heatPair s t := by
    intro t
    rw [heatPair, ← integral_const_mul]
    congr 1
    funext q
    simp only [pairInt]
    ring
  refine ⟨?_, ?_⟩
  · calc pairC k (fun y => conj (s y)) s
        = ∫ y, ∫ x, ∫ t in Ioi (0 : ℝ), pairInt k s (y, x) t := by
          simp only [pairC, h1]
      _ = ∫ q, (∫ t in Ioi (0 : ℝ), pairInt k s q t) ∂(volume.prod volume) :=
          (integral_prod _ hI.integral_prod_left).symm
      _ = ∫ t in Ioi (0 : ℝ), ∫ q, pairInt k s q t ∂(volume.prod volume) :=
          integral_integral_swap hI
      _ = _ := by simp only [h2]
  · have := hI.integral_prod_right
    refine this.congr (Eventually.of_forall fun t => ?_)
    exact h2 t

/-- The triple integrand for the positivity of the heat pairing. -/
def tripInt (s : Plane → ℂ) (t : ℝ) (q : Plane × Plane) (z : Plane) : ℂ :=
  conj (s q.1) * ((heatKernel (t / 2) (z - q.1) * heatKernel (t / 2) (z - q.2) : ℝ) : ℂ) * s q.2

lemma integrable_tripInt {s : Plane → ℂ} (hs : Measurable s) (hs2 : MemLp s 2) {t : ℝ}
    (ht : 0 < t) :
    Integrable (Function.uncurry (tripInt s t)) ((volume.prod volume).prod volume) := by
  have hm : Measurable (Function.uncurry (tripInt s t)) := by
    have h1 : Measurable fun p : (Plane × Plane) × Plane =>
        heatKernel (t / 2) (p.2 - p.1.1) * heatKernel (t / 2) (p.2 - p.1.2) := by
      unfold heatKernel; fun_prop
    have h2 : Measurable fun p : (Plane × Plane) × Plane => conj (s p.1.1) :=
      Complex.continuous_conj.measurable.comp (hs.comp (measurable_fst.comp measurable_fst))
    have h3 : Measurable fun p : (Plane × Plane) × Plane => s p.1.2 :=
      hs.comp (measurable_snd.comp measurable_fst)
    exact (h2.mul (Complex.measurable_ofReal.comp h1)).mul h3
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have e : ∀ q : Plane × Plane, ∫⁻ z, ‖Function.uncurry (tripInt s t) (q, z)‖ₑ =
      ‖s q.1‖ₑ * ENNReal.ofReal (heatKernel t (q.1 - q.2)) * ‖s q.2‖ₑ := by
    intro q
    have e1 : ∀ z, ‖Function.uncurry (tripInt s t) (q, z)‖ₑ = ‖s q.1‖ₑ *
        (ENNReal.ofReal (LTFixedRank.FreeKernel.subInt 0 (z - q.1, t / 2)) *
          ENNReal.ofReal (LTFixedRank.FreeKernel.subInt 0 (z - q.2, t / 2))) * ‖s q.2‖ₑ := by
      intro z
      have hz1 := heatKernel_nonneg (half_pos ht) (z - q.1)
      have hz2 := heatKernel_nonneg (half_pos ht) (z - q.2)
      simp only [Function.uncurry_apply_pair, tripInt, LTFixedRank.FreeKernel.subInt, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero, Real.exp_zero,
        one_mul]
      rw [eNorm_mul, eNorm_mul, ← ofReal_norm (((_ : ℝ) : ℂ)), Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hz1 hz2), ENNReal.ofReal_mul hz1, RCLike.eNorm_conj]
    simp_rw [e1]
    rw [lintegral_mul_const' _ _ eNorm_ne_top, lintegral_const_mul' _ _ eNorm_ne_top,
      LTFixedRank.FreeKernel.lintegral_subInt_mul_subInt 0 (half_pos ht) (half_pos ht), add_halves]
    simp
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  simp_rw [e]
  have hG : Measurable fun w : Plane => ENNReal.ofReal (heatKernel t w) := by
    unfold heatKernel; fun_prop
  have hGi : ∫⁻ w, ENNReal.ofReal (heatKernel t w) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (LTFixedRank.FreeKernel.integrable_heatKernel ht)
      (Eventually.of_forall fun w => heatKernel_nonneg ht w),
      LTFixedRank.FreeKernel.integral_heatKernel ht]
    exact ENNReal.ofReal_ne_top
  exact (lintegral_young_ne_top hs hs2 hG hGi).lt_top

/-- `A(t) = ∫ |h_{t/2} * s|²`, by the semigroup law. -/
lemma heatPair_eq {s : Plane → ℂ} (hs : Measurable s) (hs2 : MemLp s 2) {t : ℝ} (ht : 0 < t) :
    heatPair s t = ((∫ z, ‖∫ x, (heatKernel (t / 2) (z - x) : ℂ) * s x‖ ^ 2 : ℝ) : ℂ) := by
  have hT := integrable_tripInt hs hs2 ht
  have h1 : ∀ q : Plane × Plane,
      ∫ z, tripInt s t q z = conj (s q.1) * (heatKernel t (q.1 - q.2) : ℂ) * s q.2 := by
    intro q
    simp only [tripInt]
    rw [integral_mul_const, integral_const_mul, integral_complex_ofReal,
      LTFixedRank.FreeKernel.integral_heatKernel_mul_heatKernel (half_pos ht) (half_pos ht),
      add_halves]
  have h2 : ∀ z, ∫ q, tripInt s t q z ∂(volume.prod volume) =
      conj (∫ x, (heatKernel (t / 2) (z - x) : ℂ) * s x) *
        ∫ x, (heatKernel (t / 2) (z - x) : ℂ) * s x := by
    intro z
    have e : ∀ q : Plane × Plane, tripInt s t q z =
        (conj (s q.1) * (heatKernel (t / 2) (z - q.1) : ℂ)) *
          ((heatKernel (t / 2) (z - q.2) : ℂ) * s q.2) := by
      intro q; simp only [tripInt]; push_cast; ring
    simp_rw [e]
    have hpm := integral_prod_mul (μ := (volume : Measure Plane)) (ν := (volume : Measure Plane))
      (fun y => conj (s y) * (heatKernel (t / 2) (z - y) : ℂ))
      (fun x => (heatKernel (t / 2) (z - x) : ℂ) * s x)
    rw [hpm, ← integral_conj]
    congr 1
    congr 1
    funext y
    rw [map_mul, Complex.conj_ofReal, mul_comm]
  calc heatPair s t = ∫ q, ∫ z, tripInt s t q z ∂volume ∂(volume.prod volume) := by
        simp only [heatPair, h1]
    _ = ∫ z, ∫ q, tripInt s t q z ∂(volume.prod volume) := integral_integral_swap hT
    _ = ∫ z, ((‖∫ x, (heatKernel (t / 2) (z - x) : ℂ) * s x‖ ^ 2 : ℝ) : ℂ) := by
        congr 1; funext z; rw [h2, Complex.conj_mul']; push_cast; rfl
    _ = _ := integral_complex_ofReal

lemma heatPair_real {s : Plane → ℂ} (hs : Measurable s) (hs2 : MemLp s 2) {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 ≤ r ∧ heatPair s t = r :=
  ⟨_, integral_nonneg fun z => by positivity, heatPair_eq hs hs2 ht⟩

lemma pairC_congr_ae {k : ℂ} {s s' : Plane → ℂ} (h : s =ᵐ[volume] s') :
    pairC k (fun y => conj (s y)) s = pairC k (fun y => conj (s' y)) s' := by
  have hp : ∀ y, potC k s y = potC k s' y := fun y =>
    integral_congr_ae (h.mono fun x hx => by simp only [hx])
  simp only [pairC, hp]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

lemma re_integral {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), f t).re = ∫ t in Ioi (0 : ℝ), (f t).re := by
  have := integral_re hf
  simp only [RCLike.re_to_complex] at this
  exact this.symm

/-- `re_pairC_conj_le_sqrt` for measurable `s`. -/
lemma re_pairC_conj_le_aux {k : ℂ} (hk : 0 < (k ^ 2).re) {s : Plane → ℂ} (hs : Measurable s)
    (hs2 : MemLp s 2) :
    (pairC k (fun y => conj (s y)) s).re ≤
      (pairC (Real.sqrt (k ^ 2).re) (fun y => conj (s y)) s).re := by
  set a := (k ^ 2).re with ha
  have hκ : 0 < Real.sqrt a := Real.sqrt_pos.2 hk
  have hκsec : ((Real.sqrt a : ℝ) : ℂ) ∈ sector := by
    show |((Real.sqrt a : ℝ) : ℂ).im| < ((Real.sqrt a : ℝ) : ℂ).re
    simpa using hκ
  have hκ2 : ((Real.sqrt a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hk.le]
  obtain ⟨hrepκ, hintκ⟩ := pairC_eq_integral hκsec hs hs2
  have hg : ∀ t ∈ Ioi (0 : ℝ), ∃ r : ℝ, 0 ≤ r ∧ heatPair s t = r ∧
      (Complex.exp (-(((Real.sqrt a : ℝ) : ℂ) ^ 2 * t)) * heatPair s t).re =
        Real.exp (-(a * t)) * r := by
    intro t ht
    obtain ⟨r, hr0, hr⟩ := heatPair_real hs hs2 ht
    refine ⟨r, hr0, hr, ?_⟩
    rw [hκ2, hr, Complex.re_mul_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hrepκ, re_integral hintκ]
  rcases lt_trichotomy k.re 0 with hneg | hzero | hpos
  · rw [pairC_eq_zero hneg.le, Complex.zero_re]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    obtain ⟨r, hr0, _, he⟩ := hg t ht
    rw [he]
    positivity
  · exfalso
    have : a = k.re ^ 2 - k.im ^ 2 := by rw [ha]; simp [sq]
    rw [this, hzero] at hk
    nlinarith [sq_nonneg k.im]
  · obtain ⟨hrep, hint⟩ := pairC_eq_integral (mem_sector_of hpos hk) hs hs2
    rw [hrep, re_integral hint]
    refine setIntegral_mono_on hint.re hintκ.re measurableSet_Ioi fun t ht => ?_
    obtain ⟨r, hr0, hr, he⟩ := hg t ht
    rw [he, hr, Complex.re_mul_ofReal]
    refine mul_le_mul_of_nonneg_right ?_ hr0
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]

/-- Complex momenta; see `Comparison.re_pairC_conj_le`. -/
theorem re_pairC_conj_le_sqrt {k : ℂ} (hk : 0 < (k ^ 2).re) {s : Plane → ℂ} (hs1 : Integrable s)
    (hs2 : MemLp s 2) :
    (pairC k (fun y => conj (s y)) s).re ≤
      (pairC (Real.sqrt (k ^ 2).re) (fun y => conj (s y)) s).re := by
  have hss' : s =ᵐ[volume] hs1.aestronglyMeasurable.mk s := hs1.aestronglyMeasurable.ae_eq_mk
  rw [pairC_congr_ae hss', pairC_congr_ae hss']
  exact re_pairC_conj_le_aux hk hs1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hs2.ae_eq hss')

end OneSiteBasic

end LTSmallExp.Comparison
