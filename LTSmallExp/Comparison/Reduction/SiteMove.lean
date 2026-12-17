import LTSmallExp.Comparison.TraceExp.PairEntrySite

/-!
# Site vectors under dilations

A site vector of the dilated well `rescale s x₀ Y` (the well `Y` in units of momentum `s` about
`x₀`) gives a site vector of `Y`, `ξ(z)(y) = ξ̃(z − log s)(s(y − x₀))` (paper, lines 1201 and
1222–1241: the site vectors are constructed in native units and used in physical and in band
units). The change of units `y ↦ s(y − x₀)` carries the site measure of `Y` to that of the
dilated well, the Green kernel satisfies `G_{sk}(v) = G_k(sv)`, and so the site form, the
neutral directions and the entries of a pair are carried over, with the band parameter shifted
by `log s`.

* `SiteMove.measurePreserving_siteMeasure`: the change of units preserves site measures.
* `SiteMove.pairC_units`, `SiteMove.siteForm_units`: the pairing and the site form.
* `SiteVector.move`: the moved site vector; `SiteVector.move_ξ`, `SiteVector.move_src`.
* `SiteVector.pairEntry_move`: `Q_ij(z)` of a pair moved with the same units is `Q_ij(z − log s)`.
-/

open MeasureTheory Set Metric
open scoped ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

namespace SiteMove

variable {s : ℝ}

/-- The change of units `y ↦ s(y − x₀)`, a measurable equivalence of the plane for `s ≠ 0`. -/
def unitsEquiv (hs : s ≠ 0) (x₀ : Plane) : Plane ≃ᵐ Plane where
  toFun y := s • (y - x₀)
  invFun y := x₀ + s⁻¹ • y
  left_inv y := by simp [smul_smul, inv_mul_cancel₀ hs]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ hs]
  measurable_toFun := by
    change Measurable fun y : Plane => s • (y - x₀)
    fun_prop
  measurable_invFun := by
    change Measurable fun y : Plane => x₀ + s⁻¹ • y
    fun_prop

theorem coe_unitsEquiv (hs : s ≠ 0) (x₀ : Plane) :
    (unitsEquiv hs x₀ : Plane → Plane) = fun y => s • (y - x₀) := rfl

theorem unitsEquiv_symm_apply (hs : s ≠ 0) (x₀ y : Plane) :
    (unitsEquiv hs x₀).symm (s • (y - x₀)) = y :=
  (unitsEquiv hs x₀).symm_apply_apply y

/-- Lebesgue measure under the change of units. -/
theorem map_volume_units (hs : 0 < s) (x₀ : Plane) :
    Measure.map (fun y : Plane => s • (y - x₀)) volume = ENNReal.ofReal (s ^ 2)⁻¹ • volume := by
  have h1 : (fun y : Plane => s • (y - x₀)) = (fun y => s • y) ∘ fun y => y - x₀ := rfl
  rw [h1, ← Measure.map_map (measurable_const_smul s) (measurable_sub_const x₀),
    map_sub_right_eq_self, Measure.map_addHaar_smul volume hs.ne',
    finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

/-- Integrals under the change of units. -/
theorem integral_units {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : 0 < s)
    (x₀ : Plane) (F : Plane → E) : ∫ y, F (s • (y - x₀)) = (s ^ 2)⁻¹ • ∫ y, F y := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure Plane)) (fun y => F (s • y)) x₀
  beta_reduce at h
  rw [h, Measure.integral_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

theorem dens_units (hs : 0 < s) (x₀ : Plane) (Y : Plane → ℝ) (y : Plane) :
    dens (rescale s x₀ Y) (s • (y - x₀)) = (s ^ 2)⁻¹ * dens Y y := by
  simp only [dens, mass_rescale hs, rescale, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
    add_sub_cancel]
  ring

/-- **The change of units preserves site measures.** -/
theorem measurePreserving_siteMeasure (hs : 0 < s) (x₀ : Plane) (Y : Plane → ℝ) :
    MeasurePreserving (unitsEquiv hs.ne' x₀) (siteMeasure Y) (siteMeasure (rescale s x₀ Y)) := by
  set A := unitsEquiv hs.ne' x₀ with hAdef
  have hA : Measurable A := A.measurable
  refine ⟨hA, ?_⟩
  ext S hS
  rw [Measure.map_apply hA hS, siteMeasure, siteMeasure, withDensity_apply _ (hA hS),
    withDensity_apply _ hS, ← lintegral_indicator (hA hS), ← lintegral_indicator hS]
  have hpt : ∀ y, (A ⁻¹' S).indicator (fun y => ENNReal.ofReal (dens Y y)) y =
      ENNReal.ofReal (s ^ 2) *
        S.indicator (fun v => ENNReal.ofReal (dens (rescale s x₀ Y) v)) (A y) := by
    intro y
    by_cases hy : A y ∈ S
    · rw [indicator_of_mem (show y ∈ A ⁻¹' S from hy), indicator_of_mem hy,
        ← ENNReal.ofReal_mul (by positivity), hAdef, coe_unitsEquiv, dens_units hs]
      congr 1
      field_simp
    · rw [indicator_of_notMem (show y ∉ A ⁻¹' S from hy), indicator_of_notMem hy, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map_equiv (fun v => S.indicator (fun v => ENNReal.ofReal
      (dens (rescale s x₀ Y) v)) v) A, hAdef, coe_unitsEquiv, map_volume_units hs,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Site integrals under the change of units. -/
theorem integral_siteMeasure_units {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : 0 < s) (x₀ : Plane) (Y : Plane → ℝ) (F : Plane → E) :
    ∫ y, F (s • (y - x₀)) ∂siteMeasure Y = ∫ y, F y ∂siteMeasure (rescale s x₀ Y) :=
  (measurePreserving_siteMeasure hs x₀ Y).integral_comp' F

/-- `G_{sk}(v) = G_k(sv)`. -/
theorem greenC_units (hs : 0 < s) (k : ℂ) (v : Plane) :
    greenC ((s : ℂ) * k) v = greenC k (s • v) := by
  simp only [greenC, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  congr 2
  push_cast
  ring

/-- The potential of a source moved to new units. -/
theorem potC_units (hs : 0 < s) (x₀ : Plane) (k : ℂ) (T T' : Plane → ℂ)
    (hT : ∀ w, T' w = ((s ^ 2 : ℝ) : ℂ) * T (s • (w - x₀))) (y : Plane) :
    potC ((s : ℂ) * k) T' y = potC k T (s • (y - x₀)) := by
  have e : ∀ w, greenC ((s : ℂ) * k) (y - w) * T' w =
      ((s ^ 2 : ℝ) : ℂ) * (greenC k (s • (y - x₀) - s • (w - x₀)) * T (s • (w - x₀))) := by
    intro w
    rw [hT, greenC_units hs, ← smul_sub, sub_sub_sub_cancel_right]
    ring
  have h := integral_units hs x₀ fun v => greenC k (s • (y - x₀) - v) * T v
  beta_reduce at h
  simp only [potC]
  simp_rw [e]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **The pairing of sources moved to new units.** -/
theorem pairC_units (hs : 0 < s) (x₀ : Plane) (k : ℂ) (S T S' T' : Plane → ℂ)
    (hS : ∀ y, S' y = ((s ^ 2 : ℝ) : ℂ) * S (s • (y - x₀)))
    (hT : ∀ y, T' y = ((s ^ 2 : ℝ) : ℂ) * T (s • (y - x₀))) :
    pairC ((s : ℂ) * k) S' T' = pairC k S T := by
  have e : ∀ y, S' y * potC ((s : ℂ) * k) T' y =
      ((s ^ 2 : ℝ) : ℂ) * (S (s • (y - x₀)) * potC k T (s • (y - x₀))) := by
    intro y
    rw [hS, potC_units hs x₀ k T T' hT]
    ring
  have h := integral_units hs x₀ fun v => S v * potC k T v
  beta_reduce at h
  simp only [pairC]
  simp_rw [e]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **The site form in new units.** -/
theorem siteForm_units (hs : 0 < s) (x₀ : Plane) (Y : Plane → ℝ) (k : ℂ) (h h' H H' : Plane → ℂ)
    (hH : ∀ y, H y = h (s • (y - x₀))) (hH' : ∀ y, H' y = h' (s • (y - x₀))) :
    siteForm Y ((s : ℂ) * k) H H' = siteForm (rescale s x₀ Y) k h h' := by
  have hd : ∀ y, (dens Y y : ℂ) =
      ((s ^ 2 : ℝ) : ℂ) * (dens (rescale s x₀ Y) (s • (y - x₀)) : ℂ) := by
    intro y
    rw [dens_units hs, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hI := integral_siteMeasure_units hs x₀ Y fun v => h v * h' v
  beta_reduce at hI
  simp only [siteForm]
  rw [pairC_units hs x₀ k (fun v => h v * (dens (rescale s x₀ Y) v : ℂ))
      (fun v => h' v * (dens (rescale s x₀ Y) v : ℂ)) _ _ (fun y => by rw [hH, hd]; ring)
      (fun y => by rw [hH', hd]; ring), mass_rescale hs]
  simp_rw [hH, hH']
  rw [hI]

/-- `e^z = s e^{z − log s}`. -/
theorem exp_eq_mul_exp_sub_log (hs : 0 < s) (z : ℂ) :
    Complex.exp z = (s : ℂ) * Complex.exp (z - (Real.log s : ℂ)) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hs]
  field_simp

theorem log_pole_rescale (hs : 0 < s) (x₀ : Plane) {Y : Plane → ℝ} (hp : pole Y ≠ 0) :
    Real.log (pole (rescale s x₀ Y)) = Real.log (pole Y) - Real.log s := by
  rw [pole_rescale hs, Real.log_mul (inv_ne_zero hs.ne') hp, Real.log_inv]
  ring

theorem sub_log_mem_siteDisk (hs : 0 < s) (x₀ : Plane) {Y : Plane → ℝ} (hp : pole Y ≠ 0)
    {r : ℝ} {z : ℂ} (hz : z ∈ siteDisk Y r) :
    z - (Real.log s : ℂ) ∈ siteDisk (rescale s x₀ Y) r := by
  simp only [siteDisk, mem_ball] at hz ⊢
  rwa [log_pole_rescale hs x₀ hp, Complex.ofReal_sub, dist_sub_right]

end SiteMove

open SiteMove

namespace SiteVector

variable {s : ℝ} {g ρ c C : ℝ} {Y Yt : Plane → ℝ}

/-- **A site vector moved to new units**: from a site vector `ξ̃` of `rescale s x₀ Y` (the well
`Y` in units of momentum `s` about `x₀`), the site vector `ξ(z)(y) = ξ̃(z − log s)(s(y − x₀))`
of `Y`. -/
def move (hs : 0 < s) (x₀ : Plane) (hY : Yt = rescale s x₀ Y) (hp : pole Y ≠ 0)
    (sv : SiteVector g Yt ρ c C) : SiteVector g Y ρ c C where
  ξ z y := sv.ξ (z - (Real.log s : ℂ)) (s • (y - x₀))
  measurable z :=
    (sv.measurable _).comp ((measurable_const_smul s).comp (measurable_sub_const x₀))
  holo y := by
    subst hY
    exact (sv.holo _).comp (differentiableOn_id.sub_const _)
      fun z hz => sub_log_mem_siteDisk hs x₀ hp hz
  bound z hz y := by
    subst hY
    exact sv.bound _ (sub_log_mem_siteDisk hs x₀ hp hz) _
  deriv_bound z hz y := by
    subst hY
    rw [deriv_comp_sub_const (f := fun w => sv.ξ w (s • (y - x₀)))]
    exact sv.deriv_bound _ (sub_log_mem_siteDisk hs x₀ hp hz) _
  conj_eq z hz y := by
    subst hY
    rw [show conj z - (Real.log s : ℂ) = conj (z - (Real.log s : ℂ)) by
      rw [map_sub, Complex.conj_ofReal]]
    exact sv.conj_eq _ (sub_log_mem_siteDisk hs x₀ hp hz) _
  form_self z hz := by
    subst hY
    rw [exp_eq_mul_exp_sub_log hs z, siteForm_units hs x₀ Y _ (sv.ξ (z - (Real.log s : ℂ)))
      (sv.ξ (z - (Real.log s : ℂ))) _ _ (fun _ => rfl) (fun _ => rfl),
      sv.form_self _ (sub_log_mem_siteDisk hs x₀ hp hz), log_pole_rescale hs x₀ hp]
    push_cast
    ring
  form_neutral z hz h hh hn := by
    subst hY
    have hmp := measurePreserving_siteMeasure hs x₀ Y
    have hh' : MemLp (fun v => h ((unitsEquiv hs.ne' x₀).symm v)) 2
        (siteMeasure (rescale s x₀ Y)) :=
      hh.comp_measurePreserving (hmp.symm (unitsEquiv hs.ne' x₀))
    have hn' : IsNeutral (rescale s x₀ Y) fun v => h ((unitsEquiv hs.ne' x₀).symm v) := by
      unfold IsNeutral at hn ⊢
      rw [← hmp.integral_comp' fun v => h ((unitsEquiv hs.ne' x₀).symm v)]
      simpa only [MeasurableEquiv.symm_apply_apply] using hn
    rw [exp_eq_mul_exp_sub_log hs z, siteForm_units hs x₀ Y _ (sv.ξ (z - (Real.log s : ℂ)))
      (fun v => h ((unitsEquiv hs.ne' x₀).symm v)) _ _ (fun _ => rfl)
      (fun y => by rw [unitsEquiv_symm_apply])]
    exact sv.form_neutral _ (sub_log_mem_siteDisk hs x₀ hp hz) _ hh' hn'
  mean_close z hz := by
    subst hY
    rw [integral_siteMeasure_units hs x₀ Y (sv.ξ (z - (Real.log s : ℂ)))]
    exact sv.mean_close _ (sub_log_mem_siteDisk hs x₀ hp hz)
  deriv_small z hz := by
    subst hY
    have e : ∀ y, deriv (fun w => sv.ξ (w - (Real.log s : ℂ)) (s • (y - x₀))) z =
        deriv (fun w => sv.ξ w (s • (y - x₀))) (z - (Real.log s : ℂ)) := fun y => by
      rw [deriv_comp_sub_const (f := fun w => sv.ξ w (s • (y - x₀)))]
    have hI := integral_siteMeasure_units hs x₀ Y
      fun v => ‖deriv (fun w => sv.ξ w v) (z - (Real.log s : ℂ))‖ ^ 2
    beta_reduce at hI
    simp only [e]
    rw [hI]
    exact sv.deriv_small _ (sub_log_mem_siteDisk hs x₀ hp hz)
  nonneg_pole y := by
    subst hY
    have h := sv.nonneg_pole (s • (y - x₀))
    rw [log_pole_rescale hs x₀ hp, Complex.ofReal_sub] at h
    exact h

theorem move_ξ (hs : 0 < s) (x₀ : Plane) (hY : Yt = rescale s x₀ Y) (hp : pole Y ≠ 0)
    (sv : SiteVector g Yt ρ c C) (z : ℂ) (y : Plane) :
    (sv.move hs x₀ hY hp).ξ z y = sv.ξ (z - (Real.log s : ℂ)) (s • (y - x₀)) := rfl

theorem move_src (hs : 0 < s) (x₀ : Plane) (hY : Yt = rescale s x₀ Y) (hp : pole Y ≠ 0)
    (sv : SiteVector g Yt ρ c C) (z : ℂ) (y : Plane) :
    (sv.move hs x₀ hY hp).src z y =
      ((s ^ 2 : ℝ) : ℂ) * sv.src (z - (Real.log s : ℂ)) (s • (y - x₀)) := by
  subst hY
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  simp only [src, move_ξ, dens_units hs]
  push_cast
  field_simp

variable {ρ' c' C' : ℝ} {Y' Yt' : Plane → ℝ}

/-- **The entry of a pair moved with the same units**: `Q_ij(z) = Q̃_ij(z − log s)`. -/
theorem pairEntry_move (hs : 0 < s) (x₀ : Plane) (hY : Yt = rescale s x₀ Y) (hp : pole Y ≠ 0)
    (hY' : Yt' = rescale s x₀ Y') (hp' : pole Y' ≠ 0) (svi : SiteVector g Yt ρ c C)
    (svj : SiteVector g Yt' ρ' c' C') (z : ℂ) :
    pairEntry (svi.move hs x₀ hY hp) (svj.move hs x₀ hY' hp') z =
      pairEntry svi svj (z - (Real.log s : ℂ)) := by
  simp only [pairEntry]
  rw [exp_eq_mul_exp_sub_log hs z, pairC_units hs x₀ _ (svi.src (z - (Real.log s : ℂ)))
    (svj.src (z - (Real.log s : ℂ))) _ _ (move_src hs x₀ hY hp svi z)
    (move_src hs x₀ hY' hp' svj z)]

end SiteVector

end LTSmallExp.Comparison
