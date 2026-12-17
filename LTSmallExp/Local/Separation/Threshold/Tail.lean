import LTSmallExp.Local.Separation.Threshold.Defs

/-!
# The tail `G(a) = ∫_a^∞ e^{rz} H_I(z) dz` (paper, lines 965–983)

* `sepTail_nonneg`, `sepTail_anti`: `G ≥ 0` and `G` is antitone;
* `tail_le_of_ineq`: the comparison principle for `G' + κ G ≤ β`, written without derivatives:
  if `κ G(a) - φ(a) ≤ β` on `[a₁, a₂]` for `G(a) = ∫_a^∞ φ` with `φ` continuous, then
  `G(a₂) ≤ e^{-κ(a₂ - a₁)} G(a₁) + (β/κ)(1 - e^{-κ(a₂ - a₁)})`, since `e^{κa}(G(a) - β/κ)` is
  antitone on `[a₁, a₂]`;
* `sepTail_le_of_ineq`: the same for the tail of the trace excess of a collection of sites.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuous_exp_mul_traceGap (ρ U : ℝ) (s : ι → ℝ) (x : ι → Plane) :
    Continuous fun z => Real.exp (ρ * z) * Trace.traceGap U s x z :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (Trace.continuous_traceGap U s x)

/-- **Comparison principle** for `G' + κ G ≤ β` with `G(a) = ∫_a^∞ φ` and `G' = -φ`. -/
theorem tail_le_of_ineq {φ : ℝ → ℝ} {κ β a₁ a₂ : ℝ} (hφc : Continuous φ)
    (hφi : IntegrableOn φ (Ioi a₁)) (hκ : 0 < κ) (h12 : a₁ ≤ a₂)
    (h : ∀ a, a₁ ≤ a → a ≤ a₂ → κ * (∫ z in Ioi a, φ z) - φ a ≤ β) :
    ∫ z in Ioi a₂, φ z ≤
      Real.exp (-(κ * (a₂ - a₁))) * (∫ z in Ioi a₁, φ z) +
        β / κ * (1 - Real.exp (-(κ * (a₂ - a₁)))) := by
  set G₁ := ∫ z in Ioi a₁, φ z
  set G' : ℝ → ℝ := fun u => G₁ - ∫ z in a₁..u, φ z with hG'
  have hsplit : ∀ u, a₁ ≤ u → ∫ z in Ioi u, φ z = G' u := by
    intro u hu
    have hU : Ioc a₁ u ∪ Ioi u = Ioi a₁ := Ioc_union_Ioi_eq_Ioi hu
    have h := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hφi.mono_set (hU ▸ subset_union_left)) (hφi.mono_set (hU ▸ subset_union_right))
    rw [hU] at h
    simp only [hG', G₁, h, intervalIntegral.integral_of_le hu]
    ring
  have hderG : ∀ u, HasDerivAt G' (-φ u) u := fun u =>
    ((hφc.integral_hasStrictDerivAt a₁ u).hasDerivAt.const_sub G₁)
  set F : ℝ → ℝ := fun u => Real.exp (κ * u) * (G' u - β / κ) with hF
  have hderF : ∀ u, HasDerivAt F (κ * Real.exp (κ * u) * (G' u - β / κ) +
      Real.exp (κ * u) * -φ u) u := by
    intro u
    have he : HasDerivAt (fun u => Real.exp (κ * u)) (Real.exp (κ * u) * κ) u := by
      simpa using ((hasDerivAt_id u).const_mul κ).exp
    have := he.mul ((hderG u).sub_const (β / κ))
    convert this using 1
    ring
  have hanti : AntitoneOn F (Icc a₁ a₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a₁ a₂)
      (fun u _ => (hderF u).continuousAt.continuousWithinAt)
      (fun u _ => (hderF u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hGu := hsplit u (le_of_lt hu.1)
    have hineq := h u (le_of_lt hu.1) (le_of_lt hu.2)
    rw [hGu] at hineq
    have he : 0 < Real.exp (κ * u) := Real.exp_pos _
    have : κ * Real.exp (κ * u) * (G' u - β / κ) + Real.exp (κ * u) * -φ u =
        Real.exp (κ * u) * (κ * G' u - φ u - β) := by
      field_simp
      ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have hF12 := hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  simp only [hF] at hF12
  rw [hsplit a₂ h12]
  have hG₁ : G' a₁ = G₁ := by simp [hG']
  rw [hG₁] at hF12
  have he₂ : 0 < Real.exp (κ * a₂) := Real.exp_pos _
  have hexp : Real.exp (-(κ * (a₂ - a₁))) = Real.exp (κ * a₁) / Real.exp (κ * a₂) := by
    rw [← Real.exp_sub]
    ring_nf
  rw [hexp]
  have key : G' a₂ - β / κ ≤ Real.exp (κ * a₁) / Real.exp (κ * a₂) * (G₁ - β / κ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he₂]
    linarith
  linarith

end General

variable {m : ℕ}

theorem sepGap_nonneg (U g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m))
    (z : ℝ) : 0 ≤ sepGap U g b Z x I z :=
  Trace.traceGap_nonneg _ _ _ _

theorem continuous_sepGap (U g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) :
    Continuous fun z => Real.exp (r g * z) * sepGap U g b Z x I z :=
  continuous_exp_mul_traceGap _ _ _ _

theorem integrableOn_sepGap {U : ℝ} (hU : 0 < U) (g b : ℝ) (Z : Plane → ℝ) {x : Fin m → Plane}
    (hx : Function.Injective x) (I : Finset (Fin m)) (a : ℝ) :
    IntegrableOn (fun z => Real.exp (r g * z) * sepGap U g b Z x I z) (Ioi a) :=
  integrableOn_exp_mul_traceGap (hx.comp Subtype.val_injective) _ hU _ a

theorem sepTail_nonneg (U g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m))
    (a : ℝ) : 0 ≤ sepTail U g b Z x I a :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (sepGap_nonneg _ _ _ _ _ _ _)

theorem sepTail_anti {U : ℝ} (hU : 0 < U) (g b : ℝ) (Z : Plane → ℝ) {x : Fin m → Plane}
    (hx : Function.Injective x) (I : Finset (Fin m)) {a a' : ℝ} (h : a ≤ a') :
    sepTail U g b Z x I a' ≤ sepTail U g b Z x I a :=
  setIntegral_mono_set (integrableOn_sepGap hU g b Z hx I a)
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sepGap_nonneg _ _ _ _ _ _ _))
    (Eventually.of_forall (Ioi_subset_Ioi h))

/-- The comparison principle for the tail of the trace excess of a collection of sites. -/
theorem sepTail_le_of_ineq {U : ℝ} (hU : 0 < U) (g b : ℝ) (Z : Plane → ℝ) {x : Fin m → Plane}
    (hx : Function.Injective x) (I : Finset (Fin m)) {κ β a₁ a₂ : ℝ} (hκ : 0 < κ) (h12 : a₁ ≤ a₂)
    (h : ∀ a, a₁ ≤ a → a ≤ a₂ →
      κ * sepTail U g b Z x I a - Real.exp (r g * a) * sepGap U g b Z x I a ≤ β) :
    sepTail U g b Z x I a₂ ≤
      Real.exp (-(κ * (a₂ - a₁))) * sepTail U g b Z x I a₁ +
        β / κ * (1 - Real.exp (-(κ * (a₂ - a₁)))) :=
  tail_le_of_ineq (continuous_sepGap U g b Z x I) (integrableOn_sepGap hU g b Z hx I a₁) hκ h12 h

theorem injective_of_localCores {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}
    (hcsep : 0 < csep) (h : Disks.LocalCores g ν b csep Z m x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have := h.sep i j hne
  rw [hij, dist_self] at this
  linarith

end LTSmallExp.Local
