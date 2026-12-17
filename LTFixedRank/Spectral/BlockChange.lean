import LTFixedRank.Spectral.Resolvent

/-!
# The change of a Birman–Schwinger block under a small positive addition

`norm_bsBg_add_sub_le`: by the second resolvent identity at kernel level
`Γ^{W+T} - Γ^W = Γ^W T Γ^{W+T}` (`resolventKernel_add`), the kernel bounds `|Γ| ≤ C G_u` on `Ω²`
and Cauchy–Schwarz in the middle variable against `T dz`,
`‖√Y (R^{W+T} - R^W) √Y‖ ≤ ‖·‖_HS ≤ C² ∫∫ Y(x) T(z) G_u(x - z)² dz dx`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

local notation "μ₂" => Measure.prod (volume : Measure Plane) (volume : Measure Plane)

lemma eLpNorm_two_prod {k : Plane → Plane → ℝ} (hm : AEStronglyMeasurable (Function.uncurry k) μ₂) :
    eLpNorm (Function.uncurry k) 2 μ₂ = (∫⁻ x, ∫⁻ y, ‖k x y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_two_eq hm, lintegral_prod _ (hm.enorm.pow_const 2)]
  rfl

/-- Operator norm `≤` Hilbert–Schmidt norm, in lintegral form. -/
theorem ofReal_norm_kernelOp_le {k : Plane → Plane → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry k) μ₂) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (h : ∫⁻ x, ∫⁻ y, ‖k x y‖ₑ ^ 2 ≤ S ^ 2) : ENNReal.ofReal ‖kernelOp volume k‖ ≤ S := by
  have hE : eLpNorm (Function.uncurry k) 2 μ₂ ≤ S := by
    rw [eLpNorm_two_prod hm]; exact rpow_half_le_of_sq_le h
  have hk : MemLp (Function.uncurry k) 2 μ₂ := lt_of_le_of_lt hE (lt_top_iff_ne_top.2 hS)
  have hn := norm_kernelOp_le hm (kernelBound_hilbertSchmidt hk)
  calc ENNReal.ofReal ‖kernelOp volume k‖
      ≤ ENNReal.ofReal ((eLpNorm (Function.uncurry k) 2 μ₂).toNNReal : ℝ) :=
        ENNReal.ofReal_le_ofReal hn
    _ = eLpNorm (Function.uncurry k) 2 μ₂ := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hk.eLpNorm_ne_top]
    _ ≤ S := hE

lemma freeKernel_sub_comm_bc (u : ℝ) (x y : Plane) : freeKernel u (x - y) = freeKernel u (y - x) := by
  simp only [freeKernel, norm_sub_rev]

lemma measurable_freeKernel_sub_prod (u : ℝ) :
    Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
  (measurable_freeKernel u).comp measurable_sub

/-- The change of the Birman–Schwinger block of `Y` when a small `T ≥ 0` is added to the
background, by the resolvent identity `Γ^{W+T} - Γ^W = Γ^W T Γ^{W+T}`, the kernel bounds
`|Γ| ≤ C G_u` on `Ω²` and Cauchy–Schwarz in the middle variable:
`‖√Y (R^{W+T} - R^W) √Y‖ ≤ ‖·‖_HS ≤ C² ∫∫ Y(x) T(z) G_u(x - z)² dz dx`. -/
theorem norm_bsBg_add_sub_le {γ : ℝ} (hγ : 0 < γ) {W T Y : Plane → ℝ} {Ω : Set Plane}
    {u M C : ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x)
    (hTm : Measurable T) (hT0 : ∀ x, 0 ≤ T x) (hT1 : Integrable T) (hTM : ∀ x, T x ≤ M)
    (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hΩ : MeasurableSet Ω) (hTΩ : ∀ x, x ∉ Ω → T x = 0) (hYΩ : ∀ x, x ∉ Ω → Y x = 0)
    (hu : 0 < u) (hgap : NoEigenAt W u) (hgapT : NoEigenAt (W + T) u) (hC : 0 ≤ C)
    (hK : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      |resolventKernel W u p.1 p.2| ≤ C * freeKernel u (p.1 - p.2))
    (hKT : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      |resolventKernel (W + T) u p.1 p.2| ≤ C * freeKernel u (p.1 - p.2))
    (hYY : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * freeKernel u (x - y) ^ 2) < ⊤) :
    ENNReal.ofReal ‖bsBg (W + T) Y u - bsBg W Y u‖ ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Y x * T z * freeKernel u (x - z) ^ 2) := by
  set S := ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Y x * T z * freeKernel u (x - z) ^ 2)
  by_cases hStop : ENNReal.ofReal (C ^ 2) * S = ⊤
  · rw [hStop]; exact le_top
  set Γ := resolventKernel W u
  set Γ' := resolventKernel (W + T) u
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  have hWT0 : ∀ x, 0 ≤ (W + T) x := fun x => add_nonneg (hW0 x) (hT0 x)
  have hk := kernelOp_resolventKernel hγ hW hW1 hWm hW0 hu hgap
  have hkT := kernelOp_resolventKernel hγ (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT
  have hsY : Measurable fun x => Real.sqrt (Y x) := hYm.sqrt
  -- the two blocks are Hilbert–Schmidt
  have hHS : ∀ {Γ₀ : Plane → Plane → ℝ}, IsBoundedKernel volume Γ₀ →
      (∀ᵐ p : Plane × Plane ∂μ₂, p.1 ∈ Ω → p.2 ∈ Ω → |Γ₀ p.1 p.2| ≤ C * freeKernel u (p.1 - p.2)) →
      MemLp (Function.uncurry fun x y => Real.sqrt (Y x) * Γ₀ x y * Real.sqrt (Y y)) 2 μ₂ := by
    intro Γ₀ hb hd
    have hm : AEStronglyMeasurable
        (Function.uncurry fun x y => Real.sqrt (Y x) * Γ₀ x y * Real.sqrt (Y y)) μ₂ :=
      ((hsY.comp measurable_fst).aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
        (hsY.comp measurable_snd).aestronglyMeasurable
    show eLpNorm _ 2 μ₂ < ⊤
    rw [eLpNorm_two_prod hm]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
      (b := ENNReal.ofReal (C ^ 2) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * freeKernel u (x - y) ^ 2))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYY.ne) ?_)
    have hpt : ∀ᵐ p : Plane × Plane ∂μ₂,
        ‖Real.sqrt (Y p.1) * Γ₀ p.1 p.2 * Real.sqrt (Y p.2)‖ₑ ^ 2 ≤
          ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (Y p.1 * Y p.2 * freeKernel u (p.1 - p.2) ^ 2) := by
      filter_upwards [hd] with p hp
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h : p.1 ∈ Ω ∧ p.2 ∈ Ω
      · have hb := hp h.1 h.2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hY0 _), Real.sq_sqrt (hY0 _)]
        have h0 : 0 ≤ |Γ₀ p.1 p.2| := abs_nonneg _
        have h2 : Γ₀ p.1 p.2 ^ 2 ≤ (C * freeKernel u (p.1 - p.2)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ h0 hb 2
        have hYY0 : 0 ≤ Y p.1 * Y p.2 := mul_nonneg (hY0 _) (hY0 _)
        calc Y p.1 * Γ₀ p.1 p.2 ^ 2 * Y p.2 = (Y p.1 * Y p.2) * Γ₀ p.1 p.2 ^ 2 := by ring
          _ ≤ (Y p.1 * Y p.2) * (C * freeKernel u (p.1 - p.2)) ^ 2 := by gcongr
          _ = _ := by ring
      · have hz : Y p.1 = 0 ∨ Y p.2 = 0 := by
          by_cases h1 : p.1 ∈ Ω
          · exact Or.inr (hYΩ _ fun h2 => h ⟨h1, h2⟩)
          · exact Or.inl (hYΩ _ h1)
        rcases hz with hz | hz <;> simp [hz] <;> positivity
    have hpt2 := Measure.ae_ae_of_ae_prod hpt
    calc ∫⁻ x, ∫⁻ y, ‖Real.sqrt (Y x) * Γ₀ x y * Real.sqrt (Y y)‖ₑ ^ 2
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C ^ 2) *
            ENNReal.ofReal (Y x * Y y * freeKernel u (x - y) ^ 2) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt2] with x hx
          exact lintegral_mono_ae hx
      _ = _ := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hA := hHS hk.1 hK
  have hA' := hHS hkT.1 hKT
  -- the difference kernel
  set D : Plane → Plane → ℝ := fun x y =>
    Real.sqrt (Y x) * compKernel Γ T Γ' x y * Real.sqrt (Y y)
  have hid := resolventKernel_add hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hu hgap hgapT
  have hDae : ∀ᵐ p : Plane × Plane ∂μ₂,
      (Function.uncurry fun x y => Real.sqrt (Y x) * Γ' x y * Real.sqrt (Y y)) p -
        (Function.uncurry fun x y => Real.sqrt (Y x) * Γ x y * Real.sqrt (Y y)) p = D p.1 p.2 := by
    filter_upwards [hid] with p hp
    have hp2 : Γ' p.1 p.2 = Γ p.1 p.2 + ∫ z, Γ p.1 z * T z * Γ' z p.2 := hp.2
    simp only [Function.uncurry, D, compKernel]
    rw [hp2]; ring
  have hop : bsBg (W + T) Y u - bsBg W Y u = kernelOp volume D := by
    have h1 := kernelOp_sub_of_memLp hA' hA
    refine h1.symm.trans (kernelOp_congr ?_)
    filter_upwards [hDae] with p hp
    exact hp
  -- the pointwise Cauchy–Schwarz bound
  set a : Plane → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (T z * freeKernel u (x - z) ^ 2)
  have ham : Measurable a := by
    have : Measurable fun p : Plane × Plane => ENNReal.ofReal (T p.2 * freeKernel u (p.1 - p.2) ^ 2) :=
      ((hTm.comp measurable_snd).mul ((measurable_freeKernel_sub_prod u).pow_const 2)).ennreal_ofReal
    exact this.lintegral_prod_right'
  have hKx := Measure.ae_ae_of_ae_prod hK
  have hKy := ae_ae_swap_of_ae_prod hKT
  have hDpt : ∀ᵐ p : Plane × Plane ∂μ₂, ‖D p.1 p.2‖ₑ ^ 2 ≤
      ENNReal.ofReal (C ^ 2) ^ 2 * ((ENNReal.ofReal (Y p.1) * a p.1) *
        (ENNReal.ofReal (Y p.2) * a p.2)) := by
    filter_upwards [ae_prod_of_ae_ae hKx hKy] with p hp
    obtain ⟨hx, hy⟩ := hp
    set x := p.1
    set y := p.2
    by_cases hxy : x ∈ Ω ∧ y ∈ Ω
    · -- `‖Γ T Γ'‖ ≤ ∫ F G'` with `F = C G(x - ·) √T`, `G' = C √T G(· - y)`
      set F : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (C * freeKernel u (x - z) * Real.sqrt (T z))
      set G' : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (C * Real.sqrt (T z) * freeKernel u (z - y))
      have hFm : Measurable F := (((measurable_const.mul ((measurable_freeKernel u).comp
        (measurable_const.sub measurable_id))).mul hTm.sqrt)).ennreal_ofReal
      have hGm : Measurable G' := ((measurable_const.mul hTm.sqrt).mul ((measurable_freeKernel u).comp
        (measurable_id.sub measurable_const))).ennreal_ofReal
      have h1 : ‖compKernel Γ T Γ' x y‖ₑ ≤ ∫⁻ z, F z * G' z := by
        refine (enorm_compKernel_le x y).trans (lintegral_mono_ae ?_)
        filter_upwards [hx, hy] with z hzx hzy
        by_cases hz : z ∈ Ω
        · have b1 := hzx hxy.1 hz
          have b2 := hzy hz hxy.2
          simp only [F, G']
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
            abs_of_nonneg (hT0 z), ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hT0 z))]
          have hF0 : 0 ≤ C * freeKernel u (x - z) * Real.sqrt (T z) := by
            have := freeKernel_nonneg u (x - z); positivity
          rw [← ENNReal.ofReal_mul hF0]
          refine ENNReal.ofReal_le_ofReal ?_
          have hG1 := freeKernel_nonneg u (x - z)
          have hG2 := freeKernel_nonneg u (z - y)
          calc |Γ x z| * T z * |Γ' z y| ≤ (C * freeKernel u (x - z)) * T z *
                (C * freeKernel u (z - y)) := by
                have := hT0 z
                gcongr
            _ = C * freeKernel u (x - z) * Real.sqrt (T z) *
                (C * Real.sqrt (T z) * freeKernel u (z - y)) := by
                have hs := Real.mul_self_sqrt (hT0 z)
                linear_combination (-(C * freeKernel u (x - z) * (C * freeKernel u (z - y)))) * hs
        · simp [hTΩ z hz]
      have hF2 : ∫⁻ z, F z ^ 2 = ENNReal.ofReal (C ^ 2) * a x := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        simp only [F]
        rw [← ENNReal.ofReal_pow (by have := freeKernel_nonneg u (x - z); positivity),
          ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (hT0 z)]
        congr 1; ring
      have hG2 : ∫⁻ z, G' z ^ 2 = ENNReal.ofReal (C ^ 2) * a y := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        simp only [G']
        rw [← ENNReal.ofReal_pow (by have := freeKernel_nonneg u (z - y); positivity),
          ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (hT0 z),
          freeKernel_sub_comm_bc u z y]
        congr 1; ring
      have hCS := lintegral_mul_le_two (μ := volume) hFm.aemeasurable hGm.aemeasurable
      have h2 : ‖compKernel Γ T Γ' x y‖ₑ ^ 2 ≤
          (ENNReal.ofReal (C ^ 2) * a x) * (ENNReal.ofReal (C ^ 2) * a y) := by
        rw [← hF2, ← hG2]
        calc ‖compKernel Γ T Γ' x y‖ₑ ^ 2 ≤ (∫⁻ z, F z * G' z) ^ 2 := by gcongr
          _ ≤ ((∫⁻ z, F z ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ z, G' z ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, sq_rpow_half, sq_rpow_half]
      have hD : ‖D x y‖ₑ ^ 2 = ENNReal.ofReal (Y x) * ‖compKernel Γ T Γ' x y‖ₑ ^ 2 *
          ENNReal.ofReal (Y y) := by
        simp only [D]
        rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
          Real.enorm_eq_ofReal (Real.sqrt_nonneg _), mul_pow, mul_pow,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (hY0 _), Real.sq_sqrt (hY0 _)]
      rw [hD]
      calc ENNReal.ofReal (Y x) * ‖compKernel Γ T Γ' x y‖ₑ ^ 2 * ENNReal.ofReal (Y y)
          ≤ ENNReal.ofReal (Y x) * ((ENNReal.ofReal (C ^ 2) * a x) *
              (ENNReal.ofReal (C ^ 2) * a y)) * ENNReal.ofReal (Y y) := by gcongr
        _ = _ := by ring
    · have hz : Y x = 0 ∨ Y y = 0 := by
        by_cases h1 : x ∈ Ω
        · exact Or.inr (hYΩ _ fun h2 => hxy ⟨h1, h2⟩)
        · exact Or.inl (hYΩ _ h1)
      rcases hz with hz | hz <;> simp [D, hz]
  -- integrate
  have hSa : ∫⁻ x, ENNReal.ofReal (Y x) * a x = S := by
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (hY0 x)]
    congr 1; ring
  have hDm : AEStronglyMeasurable (Function.uncurry D) μ₂ := by
    refine (hA'.aestronglyMeasurable.sub hA.aestronglyMeasurable).congr ?_
    filter_upwards [hDae] with p hp
    exact hp
  have hint : ∫⁻ x, ∫⁻ y, ‖D x y‖ₑ ^ 2 ≤ (ENNReal.ofReal (C ^ 2) * S) ^ 2 := by
    have hYa : Measurable fun x => ENNReal.ofReal (Y x) * a x := hYm.ennreal_ofReal.mul ham
    calc ∫⁻ x, ∫⁻ y, ‖D x y‖ₑ ^ 2
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C ^ 2) ^ 2 * ((ENNReal.ofReal (Y x) * a x) *
            (ENNReal.ofReal (Y y) * a y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.ae_ae_of_ae_prod hDpt] with x hx
          exact lintegral_mono_ae hx
      _ = ∫⁻ x, (ENNReal.ofReal (C ^ 2) ^ 2 * (ENNReal.ofReal (Y x) * a x)) *
            ∫⁻ y, ENNReal.ofReal (Y y) * a y := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul'' _ hYa.aemeasurable]
          refine lintegral_congr fun y => ?_
          ring
      _ = (∫⁻ x, ENNReal.ofReal (C ^ 2) ^ 2 * (ENNReal.ofReal (Y x) * a x)) *
            ∫⁻ y, ENNReal.ofReal (Y y) * a y :=
          lintegral_mul_const'' _ (hYa.aemeasurable.const_mul _)
      _ = ENNReal.ofReal (C ^ 2) ^ 2 * ((∫⁻ x, ENNReal.ofReal (Y x) * a x) *
            ∫⁻ y, ENNReal.ofReal (Y y) * a y) := by
          rw [lintegral_const_mul'' _ hYa.aemeasurable]; ring
      _ = (ENNReal.ofReal (C ^ 2) * S) ^ 2 := by rw [hSa]; ring
  rw [hop]
  exact ofReal_norm_kernelOp_le hDm hStop hint

end LTFixedRank
