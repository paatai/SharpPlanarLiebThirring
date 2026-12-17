import LTSmallExp.Comparison.Fields.Affine.Gradient

/-!
# The gradient bound (A3) from the remainder bound (A1)

Paper lines 1325–1352. For a site `j` (disk `B_j = B(x_j, R_j)`, core `ρ_j` supported in
`B_j`), write `λ_j = ∇(φ_{R_j} * f)(x_j)`, `b_j = R_j |λ_j|`, `w = f + u₀` and
`ℓ_j(y) = φ_{R_j} * f(x_j) + λ_j (y - x_j) + A_j u₀`, so that
`w = ℓ_j + r_j + (u₀ - A_j u₀)` with `r_j` the affine remainder. With
`e_j = |A_j w| + |A_j r_j| + (⨍_{B_j} r_j²)^{1/2} + d_j`:

* if `b_j ≤ 64 e_j` the site is *controlled*: `b_j² ≤ 4096 e_j²`;
* otherwise `|ℓ_j| ≤ 3 b_j` on `B_j`, `|ℓ_j| ≥ b_j/2` on a disk of radius `R_j/4`, and `w` is
  `L²(B_j)`-close to `ℓ_j`, whence `b_j² ≤ 512 ⨍_{B_j} w² 1_{|w| ≤ 4 b_j}`.

The second alternative is summed by the maximal theorem (`sum_wt_trunc_le`), the first by
Hölder against the cores and (A1) at `L = 1`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

open LTFixedRank

theorem continuous_affineRem {R : ℝ} {x : Plane} {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Continuous (affineRem R x f) := by
  show Continuous fun y => f y - (smoothOp R f x + fderiv ℝ (smoothOp R f) x (y - x))
  exact hf.1.continuous.sub (continuous_const.add
    ((ContinuousLinearMap.continuous _).comp (continuous_id.sub continuous_const)))

theorem exists_abs_le_on_ball {F : Plane → ℝ} (hF : Continuous F) (x : Plane) (R : ℝ) :
    ∃ K, ∀ y ∈ ball x R, |F y| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨K, fun y hy => by simpa [Real.norm_eq_abs] using hK y (ball_subset_closedBall hy)⟩

/-- The estimate of (A3) at one site (paper lines 1330–1336):
`b² ≤ 16384 ((A w)² + d²) + 16384 (4 C₁ + 1) (⨍_B |r|^{2Q})^{1/Q} + 512 ⨍_B w² 1_{|w| ≤ 4b}`,
where `b = R |∇(φ_R * f)(x)|`, `r` is the affine remainder, `w = f + u₀`, `A` is the average
against the core `ρ` and `d` bounds the oscillation of `u₀` on `B = B(x, R)`. -/
theorem site_sq_le {g : ℝ} (hg : 0 < g) {R C₁ d : ℝ} (hR : 0 < R) (hC₁ : 0 ≤ C₁) {x : Plane}
    {ρ : Plane → ℝ} (hρ : IsProbDensity ρ (ball x R))
    (hρp : eLpNorm ρ (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * R ^ (-2 / Exps.Q g)))
    {f : Plane → ℝ} (hf : f ∈ testFunctions) {u₀ : Plane → ℝ} (hu₀ : Measurable u₀)
    (hd : ∀ y ∈ ball x R, ∀ y' ∈ ball x R, |u₀ y - u₀ y'| ≤ d) :
    (R * ‖fderiv ℝ (smoothOp R f) x‖) ^ 2 ≤
      16384 * ((∫ y, (f y + u₀ y) * ρ y) ^ 2 + d ^ 2) +
      16384 * (4 * C₁ + 1) *
        (⨍ y in ball x R, |affineRem R x f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ +
      512 * ⨍ y in ball x R, (if |f y + u₀ y| ≤ 4 * (R * ‖fderiv ℝ (smoothOp R f) x‖)
        then (f y + u₀ y) ^ 2 else 0) := by
  set lam := fderiv ℝ (smoothOp R f) x with hlam
  set b := R * ‖lam‖ with hb_def
  set r := affineRem R x f with hr_def
  set ψ : Plane → ℝ := fun y => if |f y + u₀ y| ≤ 4 * b then (f y + u₀ y) ^ 2 else 0 with hψ
  set T := (⨍ y in ball x R, |r y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ with hT
  set A := ∫ y, (f y + u₀ y) * ρ y with hA
  set Ar := ∫ y, r y * ρ y with hAr
  set Au := ∫ y, u₀ y * ρ y with hAu
  set E2 := ⨍ y in ball x R, r y ^ 2 with hE2
  have hb0 : 0 ≤ b := mul_nonneg hR.le (norm_nonneg _)
  have hxB : x ∈ ball x R := mem_ball_self hR
  have hd0 : 0 ≤ d := by simpa using hd x hxB x hxB
  have hfc : Continuous f := hf.1.continuous
  have hrc : Continuous r := continuous_affineRem hf
  have hwm : Measurable fun y => f y + u₀ y := hfc.measurable.add hu₀
  obtain ⟨Kr, hKr⟩ := exists_abs_le_on_ball hrc x R
  obtain ⟨Kf, hKf⟩ := exists_abs_le_on_ball hfc x R
  have hKr0 : 0 ≤ Kr := (abs_nonneg _).trans (hKr x hxB)
  have hu_bd : ∀ y ∈ ball x R, |u₀ y| ≤ |u₀ x| + d := fun y hy => by
    have h1 := hd y hy x hxB
    calc |u₀ y| = |(u₀ y - u₀ x) + u₀ x| := by ring_nf
      _ ≤ |u₀ y - u₀ x| + |u₀ x| := abs_add_le _ _
      _ ≤ |u₀ x| + d := by linarith
  have hrρ : Integrable fun y => r y * ρ y := hρ.integrable_mul hrc.aestronglyMeasurable hKr
  have hr2ρ : Integrable fun y => r y ^ 2 * ρ y :=
    hρ.integrable_mul (hrc.pow 2).aestronglyMeasurable (K := Kr ^ 2) fun y hy => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hKr y hy) 2
  have huρ : Integrable fun y => u₀ y * ρ y :=
    hρ.integrable_mul hu₀.aestronglyMeasurable hu_bd
  have hAr2 : Ar ^ 2 ≤ 4 * C₁ * T :=
    (hρ.sq_integral_le hrρ hr2ρ).trans (integral_sq_mul_le hg hR hC₁ hρ hρp hrc)
  have hE2T : E2 ≤ T := setAverage_sq_le hg hrc x hR
  have hE20 : 0 ≤ E2 := average_nonneg fun y => sq_nonneg _
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by simp only [hψ]; split_ifs <;> positivity
  have hψavg0 : 0 ≤ ⨍ y in ball x R, ψ y := average_nonneg hψ0
  set e := |A| + |Ar| + Real.sqrt E2 + d with he
  have hsq := Real.sq_sqrt hE20
  have hsq0 := Real.sqrt_nonneg E2
  have he2 : e ^ 2 ≤ 4 * (A ^ 2 + Ar ^ 2 + E2 + d ^ 2) := by
    have h4 : e ^ 2 ≤ 4 * (|A| ^ 2 + |Ar| ^ 2 + Real.sqrt E2 ^ 2 + d ^ 2) := by
      simp only [he]
      nlinarith [sq_nonneg (|A| - |Ar|), sq_nonneg (|A| - Real.sqrt E2), sq_nonneg (|A| - d),
        sq_nonneg (|Ar| - Real.sqrt E2), sq_nonneg (|Ar| - d), sq_nonneg (Real.sqrt E2 - d)]
    rwa [sq_abs, sq_abs, hsq] at h4
  have hmain : b ^ 2 ≤ 4096 * e ^ 2 + 512 * ⨍ y in ball x R, ψ y := by
    by_cases hc : b ≤ 64 * e
    · have h1 : b ^ 2 ≤ (64 * e) ^ 2 := pow_le_pow_left₀ hb0 hc 2
      have h2 : (64 * e) ^ 2 = 4096 * e ^ 2 := by ring
      linarith
    rw [not_le] at hc
    -- the uncontrolled alternative
    have hAu_osc : ∀ y ∈ ball x R, |u₀ y - Au| ≤ d := fun y hy =>
      hρ.abs_sub_integral_le huρ hd hy
    set c := smoothOp R f x + Au with hc_def
    set ℓ : Plane → ℝ := fun y => c + lam (y - x) with hℓ
    have hℓc : Continuous ℓ :=
      continuous_const.add ((ContinuousLinearMap.continuous _).comp
        (continuous_id.sub continuous_const))
    have hwl : ∀ y, f y + u₀ y - ℓ y = r y + (u₀ y - Au) := fun y => by
      simp only [hℓ, hc_def, hr_def, affineRem, affineApprox]; ring
    obtain ⟨Kl, hKl⟩ := exists_abs_le_on_ball hℓc x R
    have hℓρ : Integrable fun y => ℓ y * ρ y := hρ.integrable_mul hℓc.aestronglyMeasurable hKl
    have hsplit : A = (∫ y, ℓ y * ρ y) + Ar := by
      have h1 : (fun y => (f y + u₀ y) * ρ y) =
          fun y => ℓ y * ρ y + r y * ρ y + (u₀ y * ρ y - Au * ρ y) := by
        funext y
        have := hwl y
        linear_combination ρ y * this
      have i1 : Integrable fun y => ℓ y * ρ y + r y * ρ y := hℓρ.add hrρ
      have i2 : Integrable fun y => u₀ y * ρ y - Au * ρ y :=
        huρ.sub (hρ.integrable.const_mul Au)
      rw [hA, h1, integral_add i1 i2, integral_add hℓρ hrρ, integral_sub huρ (hρ.integrable.const_mul Au),
        integral_const_mul, hρ.integral_eq_one, ← hAu, ← hAr]
      ring
    have hℓosc : ∀ y ∈ ball x R, ∀ y' ∈ ball x R, |ℓ y - ℓ y'| ≤ 2 * b := by
      intro y hy y' hy'
      have h1 : ℓ y - ℓ y' = lam (y - y') := by
        simp only [hℓ, map_sub]; ring
      rw [h1, ← Real.norm_eq_abs]
      have h2 : ‖y - y'‖ ≤ 2 * R := by
        rw [← dist_eq_norm]
        have := dist_triangle_right y y' x
        rw [mem_ball] at hy hy'
        linarith
      calc ‖lam (y - y')‖ ≤ ‖lam‖ * ‖y - y'‖ := lam.le_opNorm _
        _ ≤ ‖lam‖ * (2 * R) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = 2 * b := by rw [hb_def]; ring
    have hup : ∀ y ∈ ball x R, |ℓ y| ≤ 3 * b := by
      intro y hy
      have h1 := hρ.abs_sub_integral_le hℓρ hℓosc hy
      have h2 : |∫ y', ℓ y' * ρ y'| ≤ |A| + |Ar| := by
        rw [show (∫ y', ℓ y' * ρ y') = A - Ar by linarith [hsplit]]
        exact abs_sub _ _
      have h3 : |ℓ y| ≤ |ℓ y - ∫ y', ℓ y' * ρ y'| + |∫ y', ℓ y' * ρ y'| := by
        have := abs_add_le (ℓ y - ∫ y', ℓ y' * ρ y') (∫ y', ℓ y' * ρ y')
        rwa [sub_add_cancel] at this
      have h4 : |A| + |Ar| ≤ e := by simp only [he]; linarith
      linarith
    obtain ⟨z, hz, hlow⟩ := exists_ball_le_abs_affine lam c x hR
    have hdiff_bd : ∀ y ∈ ball x R, |f y + u₀ y - ℓ y| ≤ Kr + d := fun y hy => by
      rw [hwl]
      exact (abs_add_le _ _).trans (add_le_add (hKr y hy) (hAu_osc y hy))
    have hdm : Measurable fun y => (f y + u₀ y - ℓ y) ^ 2 :=
      (hwm.sub hℓc.measurable).pow_const 2
    have hint : IntegrableOn (fun y => (f y + u₀ y - ℓ y) ^ 2) (ball x R) := by
      refine Measure.integrableOn_of_bounded (M := (Kr + d) ^ 2) (volume_ball_plane_ne_top x R)
        hdm.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall fun y hy => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_bd y hy) 2
    have hr2int : IntegrableOn (fun y => r y ^ 2) (ball x R) :=
      ((hrc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
        ball_subset_closedBall
    have hint2 : IntegrableOn (fun y => 2 * r y ^ 2 + 2 * d ^ 2) (ball x R) :=
      (hr2int.const_mul 2).add (integrableOn_const (volume_ball_plane_ne_top x R))
    have hvol := volume_ball_toReal x hR.le
    have hE2' : ∫ y in ball x R, r y ^ 2 = Real.pi * R ^ 2 * E2 := by
      rw [hE2, setAverage_ball_eq _ x hR.le, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    have hbig : 4096 * (E2 + d ^ 2) ≤ b ^ 2 := by
      have h1 : 0 ≤ Real.sqrt E2 + d := by positivity
      have h2 : Real.sqrt E2 + d ≤ e := by simp only [he]; linarith [abs_nonneg A, abs_nonneg Ar]
      have h3 : (64 * (Real.sqrt E2 + d)) ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h4 : (64 * (Real.sqrt E2 + d)) ^ 2 =
          4096 * (Real.sqrt E2 ^ 2 + d ^ 2) + 8192 * (Real.sqrt E2 * d) := by ring
      rw [h4, hsq] at h3
      linarith [mul_nonneg hsq0 hd0]
    have hclose : ∫ y in ball x R, (f y + u₀ y - ℓ y) ^ 2 ≤
        (volume (ball x R)).toReal * b ^ 2 / 2048 := by
      calc ∫ y in ball x R, (f y + u₀ y - ℓ y) ^ 2
          ≤ ∫ y in ball x R, (2 * r y ^ 2 + 2 * d ^ 2) := by
            refine setIntegral_mono_on hint hint2 measurableSet_ball fun y hy => ?_
            rw [hwl]
            have h1 := hAu_osc y hy
            have h2 : (u₀ y - Au) ^ 2 ≤ d ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            nlinarith [sq_nonneg (r y - (u₀ y - Au))]
        _ = Real.pi * R ^ 2 * (2 * E2 + 2 * d ^ 2) := by
            rw [integral_add (hr2int.const_mul 2) (integrableOn_const
              (volume_ball_plane_ne_top x R)), integral_const_mul, hE2', setIntegral_const,
              smul_eq_mul, Measure.real, hvol]
            ring
        _ ≤ (volume (ball x R)).toReal * b ^ 2 / 2048 := by
            rw [hvol]
            have h5 : 2 * E2 + 2 * d ^ 2 ≤ b ^ 2 / 2048 := by linarith
            calc Real.pi * R ^ 2 * (2 * E2 + 2 * d ^ 2) ≤ Real.pi * R ^ 2 * (b ^ 2 / 2048) :=
                  mul_le_mul_of_nonneg_left h5 (by positivity)
              _ = Real.pi * R ^ 2 * b ^ 2 / 2048 := by ring
    have hlow' : ∀ y ∈ ball z (R / 4), b / 2 ≤ |ℓ y| := fun y hy => hlow y hy
    have hkey := sq_mul_volume_le_setIntegral_trunc (w := fun y => f y + u₀ y) (ℓ := ℓ)
      (x := x) (z := z) (R := R) (b := b) hR hwm hz hlow' hup hint hclose
    rw [hvol] at hkey
    have hpos : 0 < Real.pi * R ^ 2 := by positivity
    have hψint : b ^ 2 ≤ 512 * ⨍ y in ball x R, ψ y := by
      rw [setAverage_ball_eq _ x hR.le]
      have h1 : b ^ 2 * (Real.pi * R ^ 2) ≤ 512 * ∫ y in ball x R, ψ y := hkey
      calc b ^ 2 = (Real.pi * R ^ 2)⁻¹ * (b ^ 2 * (Real.pi * R ^ 2)) := by
            field_simp
        _ ≤ (Real.pi * R ^ 2)⁻¹ * (512 * ∫ y in ball x R, ψ y) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpos.le)
        _ = 512 * ((Real.pi * R ^ 2)⁻¹ * ∫ y in ball x R, ψ y) := by ring
    linarith [sq_nonneg e]
  calc b ^ 2 ≤ 4096 * e ^ 2 + 512 * ⨍ y in ball x R, ψ y := hmain
    _ ≤ 4096 * (4 * (A ^ 2 + Ar ^ 2 + E2 + d ^ 2)) + 512 * ⨍ y in ball x R, ψ y := by
        gcongr
    _ ≤ 16384 * (A ^ 2 + d ^ 2) + 16384 * (4 * C₁ + 1) * T + 512 * ⨍ y in ball x R, ψ y := by
        have h1 : 16384 * (A ^ 2 + d ^ 2) + 16384 * (4 * C₁ + 1) * T -
            4096 * (4 * (A ^ 2 + Ar ^ 2 + E2 + d ^ 2)) =
            16384 * (4 * C₁ * T - Ar ^ 2) + 16384 * (T - E2) := by ring
        have h2 : 0 ≤ 16384 * (4 * C₁ * T - Ar ^ 2) + 16384 * (T - E2) := by
          have := sub_nonneg.2 hAr2
          have := sub_nonneg.2 hE2T
          positivity
        linarith


theorem measurableSet_siteRegion {ι : Type*} (h L : ℝ) (x : ι → Plane) (m : ι → ℤ) :
    MeasurableSet (siteRegion h L x m) :=
  (isOpen_iUnion fun _ => isOpen_ball).measurableSet

theorem ball_subset_siteRegion {ι : Type*} {h L : ℝ} (hL : 0 ≤ L) (x : ι → Plane) (m : ι → ℤ)
    (j : ι) : ball (x j) (groupRad h (m j)) ⊆ siteRegion h L x m := fun y hy =>
  mem_iUnion.2 ⟨j, ball_subset_ball (by nlinarith [groupRad_pos h (m j)]) hy⟩

/-- (A3) from the case `L = 1` of (A1) (paper lines 1323–1336). -/
theorem affine_A3_of_A1
    (hA1 : ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ h : ℝ, Real.log 2 ≤ h →
      ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ), GroupSeparated h x m →
      ∀ f ∈ testFunctions,
      ∑ j, (⨍ y in ball (x j) (groupRad h (m j)),
          |affineRem (groupRad h (m j)) (x j) f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹
        ≤ C * g ^ (-C) * ∫ y in siteRegion h 1 x m, ‖fderiv ℝ f y‖ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ h : ℝ, Real.log 2 ≤ h →
      ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
      GroupSeparated h x m → ∀ ρ : ι → Plane → ℝ,
      (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
      (∀ j, support (ρ j) ⊆ ball (x j) (groupRad h (m j))) →
      (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
        ENNReal.ofReal (C₁ * groupRad h (m j) ^ (-2 / Exps.Q g))) →
      ∀ f ∈ testFunctions, ∀ u₀ : Plane → ℝ, Measurable u₀ →
      ∀ d : ι → ℝ, (∀ j, ∀ y ∈ ball (x j) (groupRad h (m j)),
        ∀ y' ∈ ball (x j) (groupRad h (m j)), |u₀ y - u₀ y'| ≤ d j) →
      ∀ (wt : ι → ℝ) (M : ℝ), (∀ j, 0 ≤ wt j) → (∀ j, wt j ≤ M) →
      ∑ j, wt j * (groupRad h (m j) ^ 2 * ‖fderiv ℝ (smoothOp (groupRad h (m j)) f) (x j)‖ ^ 2)
        ≤ C * (1 + C₁) * g ^ (-C) * M * (∫ y in siteRegion h 1 x m, ‖fderiv ℝ f y‖ ^ 2)
          + C * ∑ j, wt j * ((∫ y, (f y + u₀ y) * ρ j y) ^ 2 + d j ^ 2) := by
  obtain ⟨CA, hCA, hA1⟩ := hA1
  set Cg : ℝ := 4 * Real.pi / bumpMass with hCg
  have hCg0 : 0 ≤ Cg := by have := bumpMass_pos; positivity
  refine ⟨16384 + 65536 * CA + 819200 * Cg ^ 2, by positivity, ?_⟩
  intro g hg hg1 h hh C₁ hC₁ ι _ x m hsep ρ hρm hρ0 hρ1 hρs hρp f hf u₀ hu₀ d hd wt M hwt0 hwtM
  set C := 16384 + 65536 * CA + 819200 * Cg ^ 2 with hC
  set Ω := siteRegion h 1 x m with hΩ
  have hΩm : MeasurableSet Ω := measurableSet_siteRegion h 1 x m
  set I := ∫ y in Ω, ‖fderiv ℝ f y‖ ^ 2 with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg hΩm fun _ _ => sq_nonneg _
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · have hΩe : Ω = ∅ := by rw [hΩ, siteRegion]; exact iUnion_of_empty _
    have hI' : I = 0 := by rw [hI, hΩe, Measure.restrict_empty, integral_zero_measure]
    simp [hI']
  have hM : 0 ≤ M := (hwt0 j₀).trans (hwtM j₀)
  -- the per-site estimates
  have hsite := fun j => site_sq_le hg (groupRad_pos h (m j)) hC₁
    ⟨hρm j, hρ0 j, hρ1 j, hρs j⟩ (hρp j) hf hu₀ (hd j)
  set T : ι → ℝ := fun j => (⨍ y in ball (x j) (groupRad h (m j)),
    |affineRem (groupRad h (m j)) (x j) f y| ^ (2 * Exps.Q g)) ^ (Exps.Q g)⁻¹ with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j =>
    Real.rpow_nonneg (average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) _
  have hTsum : ∑ j, T j ≤ CA * g ^ (-CA) * I := hA1 g hg hg1 h hh x m hsep f hf
  set b : ι → ℝ := fun j => groupRad h (m j) * ‖fderiv ℝ (smoothOp (groupRad h (m j)) f) (x j)‖
    with hb
  set Ψ : ι → ℝ := fun j => ⨍ y in ball (x j) (groupRad h (m j)),
    (if |f y + u₀ y| ≤ 4 * b j then (f y + u₀ y) ^ 2 else 0) with hΨ
  set X : ι → ℝ := fun j => (∫ y, (f y + u₀ y) * ρ j y) ^ 2 + d j ^ 2 with hX
  have hX0 : ∀ j, 0 ≤ X j := fun j => by positivity
  -- the maximal-function part
  set G : Plane → ℝ := Ω.indicator fun y => ‖fderiv ℝ f y‖ with hG
  have hfd : Continuous fun y => ‖fderiv ℝ f y‖ := (hf.1.continuous_fderiv (by simp)).norm
  have hfdc : HasCompactSupport fun y => ‖fderiv ℝ f y‖ := (hf.2.fderiv (𝕜 := ℝ)).norm
  have hGi : Integrable G := (hfd.integrable_of_hasCompactSupport hfdc).indicator hΩm
  have hGm : Measurable G := hfd.measurable.indicator hΩm
  have hG2e : (fun y => G y ^ 2) = Ω.indicator fun y => ‖fderiv ℝ f y‖ ^ 2 := by
    funext y
    by_cases hy : y ∈ Ω <;> simp [hG, hy]
  have hfd2c : Continuous fun y => ‖fderiv ℝ f y‖ ^ 2 := hfd.pow 2
  have hfd2s : HasCompactSupport fun y => ‖fderiv ℝ f y‖ ^ 2 :=
    hfdc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hG2 : Integrable fun y => G y ^ 2 := by
    rw [hG2e]
    exact (hfd2c.integrable_of_hasCompactSupport hfd2s).indicator hΩm
  have hGI : ∫ y, G y ^ 2 = I := by rw [hG2e, integral_indicator hΩm]
  have hbmax : ∀ j ∈ (Finset.univ : Finset ι), ∀ y ∈ ball (x j) (groupRad h (m j)),
      ENNReal.ofReal (b j) ≤ ENNReal.ofReal (Cg * groupRad h (m j)) * maxFun G y := by
    intro j _ y hy
    have hR := groupRad_pos h (m j)
    have h1 := ofReal_norm_fderiv_smoothOp_le_maxFun hR hf hy hGi.integrableOn
      (fun z hz => by
        rw [hG, indicator_of_mem (ball_subset_siteRegion zero_le_one x m j hz),
          abs_of_nonneg (norm_nonneg _)])
    calc ENNReal.ofReal (b j) = ENNReal.ofReal (groupRad h (m j)) *
          ENNReal.ofReal ‖fderiv ℝ (smoothOp (groupRad h (m j)) f) (x j)‖ :=
          ENNReal.ofReal_mul hR.le
      _ ≤ ENNReal.ofReal (groupRad h (m j)) * (ENNReal.ofReal Cg * maxFun G y) := by
          gcongr
      _ = ENNReal.ofReal (Cg * groupRad h (m j)) * maxFun G y := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_comm (groupRad h (m j))]
  have hΨsum : ∑ j, wt j * Ψ j ≤ 1600 * Cg ^ 2 * M * I := by
    rw [← hGI]
    exact sum_wt_trunc_le hh hsep (hf.1.continuous.measurable.add hu₀) b Finset.univ hGm hG2
      hCg0 hbmax hM hwt0 hwtM
  have hTw : ∑ j, wt j * T j ≤ M * ∑ j, T j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwtM j) (hT0 j)
  -- summing the per-site estimates
  have hsum : ∑ j, wt j * (groupRad h (m j) ^ 2 *
      ‖fderiv ℝ (smoothOp (groupRad h (m j)) f) (x j)‖ ^ 2) ≤
      16384 * ∑ j, wt j * X j + 16384 * (4 * C₁ + 1) * ∑ j, wt j * T j +
        512 * ∑ j, wt j * Ψ j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : groupRad h (m j) ^ 2 * ‖fderiv ℝ (smoothOp (groupRad h (m j)) f) (x j)‖ ^ 2 =
        b j ^ 2 := by rw [hb]; ring
    rw [h1]
    calc wt j * b j ^ 2 ≤ wt j * (16384 * X j + 16384 * (4 * C₁ + 1) * T j + 512 * Ψ j) :=
          mul_le_mul_of_nonneg_left (hsite j) (hwt0 j)
      _ = 16384 * (wt j * X j) + 16384 * (4 * C₁ + 1) * (wt j * T j) + 512 * (wt j * Ψ j) := by
          ring
  -- the constants
  have hgC : g ^ (-CA) ≤ g ^ (-C) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by rw [hC]; nlinarith [sq_nonneg Cg])
  have hg1C : 1 ≤ g ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by rw [hC]; nlinarith [sq_nonneg Cg])
  set P := (1 + C₁) * g ^ (-C) * M * I with hP
  have hMI : 0 ≤ M * I := mul_nonneg hM hI0
  have hP0 : 0 ≤ P := by rw [hP]; have := hg1C; positivity
  have hP1 : M * I ≤ P := by
    rw [hP]
    calc M * I = 1 * 1 * (M * I) := by ring
      _ ≤ (1 + C₁) * g ^ (-C) * (M * I) := by gcongr; linarith
      _ = (1 + C₁) * g ^ (-C) * M * I := by ring
  have hP2 : (4 * C₁ + 1) * (g ^ (-CA) * (M * I)) ≤ 4 * P := by
    rw [hP]
    calc (4 * C₁ + 1) * (g ^ (-CA) * (M * I)) ≤ (4 * (1 + C₁)) * (g ^ (-C) * (M * I)) := by
          gcongr; linarith
      _ = 4 * ((1 + C₁) * g ^ (-C) * M * I) := by ring
  have hXs : 0 ≤ ∑ j, wt j * X j := Finset.sum_nonneg fun j _ => mul_nonneg (hwt0 j) (hX0 j)
  have hTs : ∑ j, wt j * T j ≤ CA * (g ^ (-CA) * (M * I)) := by
    calc ∑ j, wt j * T j ≤ M * ∑ j, T j := hTw
      _ ≤ M * (CA * g ^ (-CA) * I) := mul_le_mul_of_nonneg_left hTsum hM
      _ = CA * (g ^ (-CA) * (M * I)) := by ring
  have hgoal : C * (1 + C₁) * g ^ (-C) * M * I = C * P := by rw [hP]; ring
  have hc1 : 16384 * (4 * C₁ + 1) * ∑ j, wt j * T j ≤ 65536 * CA * P := by
    calc 16384 * (4 * C₁ + 1) * ∑ j, wt j * T j
        ≤ 16384 * (4 * C₁ + 1) * (CA * (g ^ (-CA) * (M * I))) := by gcongr
      _ = 16384 * CA * ((4 * C₁ + 1) * (g ^ (-CA) * (M * I))) := by ring
      _ ≤ 16384 * CA * (4 * P) := by gcongr
      _ = 65536 * CA * P := by ring
  have hc2 : 512 * ∑ j, wt j * Ψ j ≤ 819200 * Cg ^ 2 * P := by
    calc 512 * ∑ j, wt j * Ψ j ≤ 512 * (1600 * Cg ^ 2 * M * I) := by gcongr
      _ = 819200 * Cg ^ 2 * (M * I) := by ring
      _ ≤ 819200 * Cg ^ 2 * P := by gcongr
  have hc3 : 16384 * ∑ j, wt j * X j ≤ C * ∑ j, wt j * X j := by
    gcongr; rw [hC]; nlinarith [sq_nonneg Cg]
  have hc4 : (65536 * CA + 819200 * Cg ^ 2) * P ≤ C * P := by
    gcongr; rw [hC]; linarith
  refine hsum.trans ?_
  show _ ≤ C * (1 + C₁) * g ^ (-C) * M * I + C * ∑ j, wt j * X j
  rw [hgoal]
  linarith [hc1, hc2, hc3, hc4]

end LTSmallExp.Comparison.AffineApprox
