import LTSmallExp.Local.Matrix.Iteration.Radii
import LTSmallExp.Local.Matrix.Iteration.Penalty

/-!
# The spatial iteration: consequences (paper, lines 792–816)

Plan: `docs/blueprint/local-iteration.md` §6. The outputs of the spatial iteration used in
Section 5, with the statements `Local.static`, `Local.spat` and `Local.hlocal` of
`Matrix/Outputs.lean`:

* `static_main` (**(static)**, lines 812–813): `A[v] ≥ -e^{-T/50} ‖v‖²` for zero sums `v`
  supported within `e^{T/1000}` of a site. If not, `iteration_strong` with `B = 0`,
  `W = span{v}` and `R = e^{.94T}` gives `1 ≤ (Cν + η)(1 + Q_R)`, while `Q_R ≤ C₀`
  (`iterQ_bounded`).
* `spat_main` (**(spat)**, lines 805–811): the same test with a penalty `B ≥ 0`, now
  `1 ≤ (1 + η') Π + (Cν + η')(1 + C₀)` with `Π ≥ 0`; the core tolerance `ν₀` depends on `η`.
* `hlocal_main` (**(hlocal)**, lines 814–816): `P(e^{.0008T}) ≤ P(4R₀) ≤ (T/g) Q_{R₀} ≤ C₀ T/g`
  for `R₀ = e^{.94T}`, and the bad sites of `J ⊆ J(2R₀)` cost
  `≤ e^{-F₀/2} C (1 + T⁴ e^{60A}/g)(1 + C₀) ≤ e^{-F₀/3}` (`card_bad_le`).
-/

open Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

variable {m : ℕ}

/-- The line spanned by a zero sum `v ≠ 0` supported in `J(u)`. -/
theorem span_singleton_le_zeroSumOn {x : Fin m → Plane} {c : Plane} {u : ℝ} {v : Fin m → ℝ}
    (hsum : ∑ i, v i = 0) (hsupp : ∀ i, v i ≠ 0 → dist (x i) c ≤ u) :
    Submodule.span ℝ {v} ≤ zeroSumOn (sitesNear x c u) := by
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨fun i hi => ?_, hsum⟩)
  by_contra h
  exact hi (by simpa [sitesNear] using hsupp i h)

/-- A quotient bound for `v` holds on its span. -/
theorem quotient_le_on_span {X : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ} {a : ℝ}
    (hv : v ⬝ᵥ (X *ᵥ v) ≤ -(a * (v ⬝ᵥ v))) :
    ∀ w ∈ Submodule.span ℝ {v}, w ⬝ᵥ (X *ᵥ w) ≤ -(a * (w ⬝ᵥ w)) := by
  intro w hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hv (mul_self_nonneg t)]

theorem exp_le_exp_mul_T {g : ℝ} (hg : 0 < g) {a b : ℝ} (hab : a ≤ b) :
    Real.exp (a * Scales.T g) ≤ Real.exp (b * Scales.T g) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab (Scales.T_pos hg).le)

/-- `e^{.90T} ≤ e^{.94T} ≤ e^T`. -/
theorem radius_bounds {g : ℝ} (hg : 0 < g) :
    Real.exp (90 / 100 * Scales.T g) ≤ Real.exp (94 / 100 * Scales.T g) ∧
      Real.exp (94 / 100 * Scales.T g) ≤ Real.exp (Scales.T g) := by
  refine ⟨exp_le_exp_mul_T hg (by norm_num), ?_⟩
  simpa using exp_le_exp_mul_T hg (by norm_num : (94 / 100 : ℝ) ≤ 1)

/-- **(static)** (lines 812–813): the statement `Local.static` of `Matrix/Outputs.lean`. -/
theorem static_main : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (i₀ : Fin m) (v : Fin m → ℝ), ∑ i, v i = 0 →
          (∀ i, v i ≠ 0 → dist (x i) (x i₀) ≤ Real.exp (Scales.T g / 1000)) →
          -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v)) ≤
            v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v) := by
  intro b csep hb hcsep
  obtain ⟨ν₁, C₀, hν₁, hC₀, hQ⟩ := iterQ_bounded b csep hb hcsep
  obtain ⟨ν₂, C, c, hν₂, hC, hc, hit⟩ := iteration_strong b csep hb hcsep
  set η : ℝ := 1 / (4 * (1 + C₀)) with hη_def
  have hη : 0 < η := by positivity
  refine ⟨min (min ν₁ ν₂) (1 / (4 * C * (1 + C₀))), by positivity, fun ν hν hνle => ?_⟩
  have hν1 : ν ≤ ν₁ := hνle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : ν ≤ ν₂ := hνle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν3 : ν ≤ 1 / (4 * C * (1 + C₀)) := hνle.trans (min_le_right _ _)
  filter_upwards [hQ ν hν hν1, hit ν hν hν2 η hη, self_mem_nhdsWithin]
    with g hQg hitg (hg : 0 < g) n Cs lam ε Z m x H i₀ v hsum hsupp
  by_contra hlt
  rw [not_le] at hlt
  have hv0 : v ≠ 0 := by rintro rfl; simp at hlt
  obtain ⟨hR90, hR1⟩ := radius_bounds hg
  have key := hitg n Cs lam ε Z m x H (x i₀) (Real.exp (94 / 100 * Scales.T g))
    (Real.exp (Scales.T g / 1000)) 0 0 (Submodule.span ℝ {v}) hR90 hR1 le_rfl
    (by have := Real.exp_pos (94 / 100 * Scales.T g); linarith) PosSemidef.zero
    (fun i j h => absurd rfl h) (span_singleton_le_zeroSumOn hsum hsupp)
    (quotient_le_on_span (by rw [sub_zero]; exact hlt.le))
  rw [finrank_span_singleton hv0, penCost_zero hg H] at key
  have hP : 0 ≤ c * g / Scales.T g * excessInt g b Z x (sitesNear x (x i₀) (4 * 0)) :=
    mul_nonneg (by have := Scales.T_pos hg; positivity) (excessInt_nonneg _ _ _ _ _)
  have hQ' := hQg n Cs lam ε Z m x H (x i₀)
  have hCν : C * ν ≤ 1 / (4 * (1 + C₀)) := by
    calc C * ν ≤ C * (1 / (4 * C * (1 + C₀))) := mul_le_mul_of_nonneg_left hν3 hC.le
      _ = 1 / (4 * (1 + C₀)) := by field_simp
  have h1 : (C * ν + η) * (1 + iterQ g b Z x (x i₀) (Real.exp (94 / 100 * Scales.T g))) ≤
      (2 * (1 / (4 * (1 + C₀)))) * (1 + C₀) := by
    refine mul_le_mul (by rw [hη_def]; linarith) (by linarith) ?_ (by positivity)
    have := iterQ_nonneg hg b Z x (x i₀) (Real.exp (94 / 100 * Scales.T g))
    positivity
  have h2 : (2 * (1 / (4 * (1 + C₀)))) * (1 + C₀) = 1 / 2 := by field_simp; ring
  push_cast at key
  linarith

/-- **(spat)** (lines 805–811): the statement `Local.spat` of `Matrix/Outputs.lean`. -/
theorem spat_main : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ η : ℝ, 0 < η → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (i₀ : Fin m) (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) (x i₀) ≤ Real.exp (Scales.T g / 1000) ∧
            dist (x j) (x i₀) ≤ Real.exp (Scales.T g / 1000)) →
          ∑ i, v i = 0 → (∀ i, v i ≠ 0 → dist (x i) (x i₀) ≤ Real.exp (Scales.T g / 1000)) →
          v ≠ 0 →
          v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v)) →
          1 ≤ (1 + η) * penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) + η := by
  intro b csep hb hcsep η hη
  obtain ⟨ν₁, C₀, hν₁, hC₀, hQ⟩ := iterQ_bounded b csep hb hcsep
  obtain ⟨ν₂, C, c, hν₂, hC, hc, hit⟩ := iteration_strong b csep hb hcsep
  set η' : ℝ := η / (2 * (1 + C₀)) with hη'_def
  have hη' : 0 < η' := by positivity
  have hη'η : η' ≤ η := by
    rw [hη'_def, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min (min ν₁ ν₂) (η / (2 * C * (1 + C₀))), by positivity, fun ν hν hνle => ?_⟩
  have hν1 : ν ≤ ν₁ := hνle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : ν ≤ ν₂ := hνle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν3 : ν ≤ η / (2 * C * (1 + C₀)) := hνle.trans (min_le_right _ _)
  filter_upwards [hQ ν hν hν1, hit ν hν hν2 η' hη', self_mem_nhdsWithin]
    with g hQg hitg (hg : 0 < g) n Cs lam ε Z m x H i₀ B v hB hBsupp hsum hsupp hv0 hquot
  obtain ⟨hR90, hR1⟩ := radius_bounds hg
  have key := hitg n Cs lam ε Z m x H (x i₀) (Real.exp (94 / 100 * Scales.T g))
    (Real.exp (Scales.T g / 1000)) 0 B (Submodule.span ℝ {v}) hR90 hR1 le_rfl
    (by have := Real.exp_pos (94 / 100 * Scales.T g); linarith) hB hBsupp
    (span_singleton_le_zeroSumOn hsum hsupp) (quotient_le_on_span hquot)
  rw [finrank_span_singleton hv0] at key
  have hP : 0 ≤ c * g / Scales.T g * excessInt g b Z x (sitesNear x (x i₀) (4 * 0)) :=
    mul_nonneg (by have := Scales.T_pos hg; positivity) (excessInt_nonneg _ _ _ _ _)
  have hPi := penCost_nonneg hg H hB (Real.exp (-(25 * Scales.T g)))
  have hQ' := hQg n Cs lam ε Z m x H (x i₀)
  have hQ0 := iterQ_nonneg hg b Z x (x i₀) (Real.exp (94 / 100 * Scales.T g))
  have hCν : C * ν ≤ η' := by
    calc C * ν ≤ C * (η / (2 * C * (1 + C₀))) := mul_le_mul_of_nonneg_left hν3 hC.le
      _ = η' := by rw [hη'_def]; field_simp
  have h1 : (C * ν + η') * (1 + iterQ g b Z x (x i₀) (Real.exp (94 / 100 * Scales.T g))) ≤
      (2 * η') * (1 + C₀) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : (2 * η') * (1 + C₀) = η := by rw [hη'_def]; field_simp
  have h3 : (1 + η') * penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) ≤
      (1 + η) * penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) :=
    mul_le_mul_of_nonneg_right (by linarith) hPi
  push_cast at key
  linarith

/-- **(hlocal)** (lines 814–816): the statement `Local.hlocal` of `Matrix/Outputs.lean`. -/
theorem hlocal_main : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C : ℝ, 0 < ν₀ ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ i₀ : Fin m,
          excessInt g b Z x (sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000))) ≤
              C * Scales.T g / g ∧
            ∀ J ⊆ sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000)),
              -Real.exp (-(Scales.F₀ g / 3)) ≤ extraErr g b Z x J := by
  intro b csep hb hcsep
  obtain ⟨ν₁, C₀, hν₁, hC₀, hQ⟩ := iterQ_bounded b csep hb hcsep
  obtain ⟨Cb, hCb, hbad⟩ := card_bad_le b csep hb hcsep
  refine ⟨ν₁, C₀, hν₁, hC₀, fun ν hν hνle => ?_⟩
  filter_upwards [hQ ν hν hνle, hbad ν, eventually_bad_cost_le (Cb * (1 + C₀)),
    self_mem_nhdsWithin] with g hQg hbadg hcost (hg : 0 < g) n Cs lam ε Z m x H i₀
  have hT := Scales.T_pos hg
  set R₀ := Real.exp (94 / 100 * Scales.T g) with hR₀
  have hR₀1 : 1 ≤ R₀ := Real.one_le_exp (by positivity)
  have hR₀T : R₀ ≤ Real.exp (Scales.T g) := (radius_bounds hg).2
  have hsmall : Real.exp (8 * Scales.T g / 10000) ≤ R₀ := by
    rw [hR₀]; exact Real.exp_le_exp.2 (by linarith)
  have hJ4 := sitesNear_mono x (x i₀) (show Real.exp (8 * Scales.T g / 10000) ≤ 4 * R₀ by linarith)
  have hJ2 := sitesNear_mono x (x i₀) (show Real.exp (8 * Scales.T g / 10000) ≤ 2 * R₀ by linarith)
  have hQ' := hQg n Cs lam ε Z m x H (x i₀)
  have hQ0 := iterQ_nonneg hg b Z x (x i₀) R₀
  refine ⟨?_, fun J hJ => ?_⟩
  · calc excessInt g b Z x (sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000)))
        ≤ excessInt g b Z x (sitesNear x (x i₀) (4 * R₀)) :=
          excessInt_mono hg b Z (H.sites_injective hcsep) hJ4
      _ ≤ Scales.T g / g * iterQ g b Z x (x i₀) R₀ := excessInt_le_iterQ hg b Z x (x i₀) R₀
      _ ≤ Scales.T g / g * C₀ := mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = C₀ * Scales.T g / g := by ring
  · have hcard := (hbadg n Cs lam ε Z m x H (x i₀) R₀ hR₀1 hR₀T).trans
      (card_bad_bound_le_iterQ hg hCb b Z x (x i₀) R₀)
    have hE := neg_extraErr_le_of_card_bad (hJ.trans hJ2) hcard
    have hK : 0 ≤ Cb * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) := by positivity
    have h1 : Real.exp (-(Scales.F₀ g / 2)) *
          (Cb * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) *
            (1 + iterQ g b Z x (x i₀) R₀)) ≤
        Real.exp (-(Scales.F₀ g / 2)) *
          (Cb * (1 + C₀) * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc Cb * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) *
            (1 + iterQ g b Z x (x i₀) R₀)
          ≤ Cb * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g) * (1 + C₀) :=
            mul_le_mul_of_nonneg_left (by linarith) hK
        _ = _ := by ring
    linarith

end LTSmallExp.Local
