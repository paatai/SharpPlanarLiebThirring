import LTSmallExp.Local.Applications.Templates
import LTSmallExp.Variation.Chord
import LTSmallExp.Variation.TotalMoment

/-!
# Restriction of a core (paper, lines 1031–1039)

Let `C` be a core of a local problem: pole `p ≤ 1` with `g |log p| ≤ ν'`, price, mass and neutral
norms within `ν'` of those of a template, supported in a disk `B(x₀, d)`, `d ≤ e^{-b/g}`. Let
`0 ≤ W ≤ C` with price deficit `𝒫(C) - 𝒫(W) ≤ l p^r`, `l ≤ g^6`.

* `neutralNorm_le_of_le`: neutrality by the contraction `θ = √(W/C)`. For `f ⊥ √W`, `θ f ⊥ √C`,
  `√W f = √C θ f` and `‖θ f‖ ≤ ‖f‖`, so the neutral norms of `W` are at most those of `C`.
* `pole_ge_of_le`: by (BS) at `p`, `‖B_W(p)‖ ≥ 1 - l^{1/p}`. By the convexity of `s ↦ ‖B_W(e^s)‖`
  between `s₀ = log p` and the far momentum `s₁ = (1 + log 4P)/g`, where `‖B_W‖ ≤ 1/2`,
  `log(p/k₁(W)) ≤ δ` with `(1 - 2l^{1/p}) δ = 2l^{1/p}(s₁ - s₀)`.
* `integral_le_of_rpow`: mass by `u ≤ δ₀ + δ₀^{1-p} u^p` on the disk.
* `isTemplateAt_restrict`: `W` is a translated dilated template of pole `k₁(W)` about `x₀`, and
  `k₁(W)^r ≥ (1 - 80 l^{1/p}) p^r`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul rescale)
open LTFixedRank.Exps (p r p_pos r_pos one_lt_p)

variable {g : ℝ}

/-! ### Neutrality under restriction -/

/-- For `0 ≤ W ≤ C` the neutral norms of `W` are at most those of `C` (paper, line 1039). -/
theorem neutralNorm_le_of_le (hg : 0 < g) {W C : Plane → ℝ} (hW : IsPot g W) (hC : IsPot g C)
    (hCi : Integrable C) (hWC : ∀ x, W x ≤ C x) {k : ℝ} (hk : 0 < k) :
    neutralNorm W k ≤ neutralNorm C k := by
  have hWi : Integrable W := hCi.mono' hW.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hW.nonneg x)]; exact hWC x)
  set θ : Plane → ℝ := fun x => Real.sqrt (W x / C x) with hθ
  have hθm : Measurable θ := (hW.measurable.div hC.measurable).sqrt
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => Real.sqrt_nonneg _
  have hθ1 : ∀ x, θ x ≤ 1 := by
    intro x
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rcases (hC.nonneg x).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).2 (hWC x)
  have hθC : ∀ x, Real.sqrt (C x) * θ x = Real.sqrt (W x) := by
    intro x
    rcases (hC.nonneg x).eq_or_lt with h | h
    · have hW0 : W x = 0 := le_antisymm (h ▸ hWC x) (hW.nonneg x)
      rw [← h, hW0, Real.sqrt_zero, zero_mul]
    · rw [hθ, ← Real.sqrt_mul (hC.nonneg x), mul_div_cancel₀ _ h.ne']
  have key : ∀ f : L2, f ∈ neutral W → ⟪bsMul W k f, f⟫ ≤ neutralNorm C k * ‖f‖ ^ 2 := by
    intro f hf
    have hθf : ∀ x, ‖θ x * f x‖ ≤ ‖f x‖ := fun x => by
      rw [norm_mul, Real.norm_of_nonneg (hθ0 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 x)
    have hFm : MemLp (fun x => θ x * f x) 2 volume :=
      (Lp.memLp f).of_le (hθm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
        (Eventually.of_forall hθf)
    set h : L2 := hFm.toLp _ with hh
    have hhae : h =ᵐ[volume] fun x => θ x * f x := hFm.coeFn_toLp
    have hnorm : ‖h‖ ≤ ‖f‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hhae] with x hx
      rw [hx]; exact hθf x)
    have hmem : h ∈ neutral C := by
      rw [mem_neutral_iff]
      rw [mem_neutral_iff] at hf
      rw [← hf, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg hCi,
        sqrtL2_ae_eq hW.measurable.aestronglyMeasurable hW.nonneg hWi, hhae] with x h1 h2 h3
      rw [h1, h2, h3, ← hθC x]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hae : ∀ᵐ x ∂volume, Real.sqrt (C x) * h x = Real.sqrt (W x) * f x := by
      filter_upwards [hhae] with x hx
      rw [hx, ← mul_assoc, hθC x]
    have heq : ⟪bsMul C k h, h⟫ = ⟪bsMul W k f, f⟫ := by
      rw [inner_bsMul_self hg hC.measurable hC.nonneg hC.memLp hk,
        inner_bsMul_self hg hW.measurable hW.nonneg hW.memLp hk]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hx, hy]
    have hPh : (neutral C).starProjection h = h := Submodule.starProjection_eq_self_iff.2 hmem
    have hnn := neutralNorm_nonneg C k
    calc ⟪bsMul W k f, f⟫ = ⟪bsMul C k h, h⟫ := heq.symm
      _ = ⟪(neutralProj C ∘L bsMul C k ∘L neutralProj C) h, h⟫ := by
          simp only [ContinuousLinearMap.comp_apply, neutralProj]
          rw [hPh, Submodule.inner_starProjection_left_eq_right, hPh]
      _ ≤ ‖(neutralProj C ∘L bsMul C k ∘L neutralProj C) h‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ neutralNorm C k * ‖h‖ * ‖h‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ neutralNorm C k * ‖f‖ ^ 2 := by
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hnn
  have hpos : (neutralProj W ∘L bsMul W k ∘L neutralProj W).IsPositive := by
    have h1 := (LTFixedRank.Cells.bsMul_isPositive' hg hW.measurable hW.nonneg hW.memLp
      hk).conj_adjoint (neutralProj W)
    rwa [show ContinuousLinearMap.adjoint (neutralProj W) = neutralProj W from
      (isSelfAdjoint_starProjection (neutral W)).adjoint_eq] at h1
  refine LTFixedRank.DropLemma.norm_le_of_inner_le hpos (neutralNorm_nonneg C k) fun φ => ?_
  have hPφ : (neutral W).starProjection φ ∈ neutral W := by
    rw [Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  have h1 := key _ hPφ
  have h2 : ‖(neutral W).starProjection φ‖ ≤ ‖φ‖ := Submodule.norm_starProjection_apply_le _ _
  calc ⟪φ, (neutralProj W ∘L bsMul W k ∘L neutralProj W) φ⟫
      = ⟪bsMul W k ((neutral W).starProjection φ), (neutral W).starProjection φ⟫ := by
        simp only [ContinuousLinearMap.comp_apply, neutralProj]
        rw [← Submodule.inner_starProjection_left_eq_right, real_inner_comm]
    _ ≤ neutralNorm C k * ‖(neutral W).starProjection φ‖ ^ 2 := h1
    _ ≤ neutralNorm C k * ‖φ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          (neutralNorm_nonneg C k)

/-! ### The pole under restriction -/

theorem isPot_sub {W C : Plane → ℝ} (hW : IsPot g W) (hC : IsPot g C) (hWC : ∀ x, W x ≤ C x) :
    IsPot g (C - W) :=
  hC.of_le (hC.measurable.sub hW.measurable) (fun x => sub_nonneg.2 (hWC x))
    (fun x => by simp only [Pi.sub_apply]; linarith [hW.nonneg x])

/-- `𝒫(C - W) ≤ 𝒫(C) - 𝒫(W)` for `0 ≤ W ≤ C` (`(C - W)^p + W^p ≤ C^p`). -/
theorem price_sub_le (hg : 0 < g) {W C : Plane → ℝ} (hW : IsPot g W) (hC : IsPot g C)
    (hWC : ∀ x, W x ≤ C x) : price g (C - W) ≤ price g C - price g W := by
  have hD := isPot_sub hW hC hWC
  have hCi := integrable_rpow_p hg hC.nonneg hC.memLp
  have hWi := integrable_rpow_p hg hW.nonneg hW.memLp
  have hDi := integrable_rpow_p hg hD.nonneg hD.memLp
  rw [price_eq, price_eq, price_eq, ← mul_sub, ← integral_sub hCi hWi]
  refine mul_le_mul_of_nonneg_left (integral_mono hDi (hCi.sub hWi) fun x => ?_) (L1_nonneg g)
  have h1 := Real.add_rpow_le_rpow_add (sub_nonneg.2 (hWC x)) (hW.nonneg x) (one_lt_p hg).le
  rw [sub_add_cancel] at h1
  simp only [Pi.sub_apply]
  linarith

/-- The pole of `W ≤ C` with price deficit `𝒫(C) - 𝒫(W) ≤ l k₁(C)^r`: by (BS) at `k₁(C)` and the
convexity of `s ↦ ‖B_W(e^s)‖` up to the far momentum, `k₁(W) ≥ k₁(C) e^{-δ}` with
`(1 - 2l^{1/p}) δ = 2l^{1/p}((1 + log 4P)/g - log k₁(C))`. -/
theorem pole_ge_of_le (hg : 0 < g) (hg1 : g ≤ 1) {W C : Plane → ℝ} (hW : Admissible g W)
    (hC : Admissible g C) (hWC : ∀ x, W x ≤ C x) (hC1 : pole C ≤ 1) {P : ℝ} (hP : 1 ≤ P)
    (hWP : price g W ≤ P) {l : ℝ} (hl0 : 0 ≤ l) (hl : price g C - price g W ≤ l * pole C ^ r g)
    (hq : 2 * l ^ (1 / p g) < 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      (1 - 2 * l ^ (1 / p g)) * δ =
        2 * l ^ (1 / p g) * ((1 + Real.log (4 * P)) / g - Real.log (pole C)) ∧
      pole C * Real.exp (-δ) ≤ pole W := by
  set q := l ^ (1 / p g) with hqdef
  set s₀ := Real.log (pole C) with hs₀def
  set s₁ := (1 + Real.log (4 * P)) / g with hs₁def
  set δ := 2 * q * (s₁ - s₀) / (1 - 2 * q) with hδ
  have hpC := pole_pos hg hC
  have hq0 : 0 ≤ q := Real.rpow_nonneg hl0 _
  have hs₀ : s₀ ≤ 0 := Real.log_nonpos hpC.le hC1
  have hs₁ : 0 < s₁ :=
    div_pos (by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * P by linarith); linarith) hg
  have hgap : 0 < s₁ - s₀ := by linarith
  have hδ0 : 0 ≤ δ := div_nonneg (by positivity) (by linarith)
  have hδeq : (1 - 2 * q) * δ = 2 * q * (s₁ - s₀) := by
    rw [hδ]; field_simp
  refine ⟨δ, hδ0, hδeq, ?_⟩
  have hWp := hW.isPot
  have hCp := hC.isPot
  have hD := isPot_sub hWp hCp hWC
  have h1 : 1 ≤ ‖bsMul C (pole C)‖ := (le_pole_iff hg hC hpC).1 le_rfl
  have h2 : ‖bsMul C (pole C)‖ ≤ ‖bsMul W (pole C)‖ + ‖bsMul (C - W) (pole C)‖ := by
    have := norm_bsMul_add_le hg hWp hD hpC
    rwa [add_sub_cancel] at this
  have h3 : ‖bsMul (C - W) (pole C)‖ ≤ q := by
    refine (norm_bsMul_le_price hg hD.measurable hD.nonneg hD.memLp hpC).trans ?_
    have hpr : 0 < pole C ^ r g := Real.rpow_pos_of_pos hpC _
    refine Real.rpow_le_rpow (div_nonneg (price_nonneg hD.nonneg) hpr.le) ?_
      (div_nonneg zero_le_one (p_pos hg).le)
    rw [div_le_iff₀ hpr]
    exact (price_sub_le hg hWp hCp hWC).trans hl
  have h4 : 1 - q ≤ ‖bsMul W (Real.exp s₀)‖ := by
    rw [hs₀def, Real.exp_log hpC]; linarith
  have h5 : ‖bsMul W (Real.exp s₁)‖ ≤ 1 / 2 := norm_bsMul_far_le hg hg1 hP hWp hWP
  have h6 : 1 ≤ ‖bsMul W (Real.exp (s₀ - δ))‖ := by
    by_contra hlt
    push Not at hlt
    have hden : 0 < s₁ - s₀ + δ := by linarith
    set μ := (s₁ - s₀) / (s₁ - s₀ + δ) with hμ
    have hμ0 : 0 < μ := div_pos hgap hden
    have hμ1 : μ ≤ 1 := (div_le_one hden).2 (by linarith)
    have hcomb : μ * (s₀ - δ) + (1 - μ) * s₁ = s₀ := by
      rw [hμ]; field_simp; ring
    have h7 := norm_bsMul_exp_le hg hWp hμ0.le hμ1 (s₁ := s₀ - δ) (s₂ := s₁)
    rw [hcomb] at h7
    have h8 := mul_lt_mul_of_pos_left hlt hμ0
    have h9 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hμ1)
    have h10 : 1 - 2 * q < μ := by linarith
    rw [hμ, lt_div_iff₀ hden] at h10
    have h11 : (1 - 2 * q) * (s₁ - s₀ + δ) = s₁ - s₀ := by
      rw [mul_add, hδeq]; ring
    linarith
  calc pole C * Real.exp (-δ) = Real.exp (s₀ - δ) := by
        rw [Real.exp_sub, hs₀def, Real.exp_log hpC, div_eq_mul_inv, ← Real.exp_neg]
    _ ≤ pole W := (le_pole_iff hg hW (Real.exp_pos _)).2 h6

/-- `k₁(W) ≤ k₁(C)` for `W ≤ C`. -/
theorem pole_le_pole (hg : 0 < g) {W C : Plane → ℝ} (hW : Admissible g W) (hC : Admissible g C)
    (hWC : ∀ x, W x ≤ C x) : pole W ≤ pole C := by
  have hpW := pole_pos hg hW
  have h1 : 1 ≤ ‖bsMul W (pole W)‖ := (le_pole_iff hg hW hpW).1 le_rfl
  exact (le_pole_iff hg hC hpW).2
    (h1.trans (norm_bsMul_mono hg hW.isPot hC.isPot hWC hpW))

/-! ### Mass under restriction -/

/-- `∫ u ≤ δ₀ |S| + δ₀^{1-p} ∫ u^p` for `u ≥ 0` vanishing off `S`. -/
theorem integral_le_of_rpow (hg : 0 < g) {u : Plane → ℝ} {S : Set Plane} (hS : MeasurableSet S)
    (hSv : volume S ≠ ⊤) (hum : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (huS : ∀ x, x ∉ S → u x = 0) (hup : Integrable fun x => u x ^ p g) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∫ x, u x ≤ δ₀ * (volume S).toReal + δ₀ ^ (1 - p g) * ∫ x, u x ^ p g := by
  have hp1 : 1 ≤ p g := (one_lt_p hg).le
  have hpt : ∀ x, u x ≤ S.indicator (fun _ => δ₀) x + δ₀ ^ (1 - p g) * u x ^ p g := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      rcases le_or_gt (u x) δ₀ with h | h
      · have : 0 ≤ δ₀ ^ (1 - p g) * u x ^ p g := by
          have := Real.rpow_nonneg (hu0 x) (p g)
          positivity
        linarith
      · have hu : 0 < u x := hδ₀.trans h
        have e1 : δ₀ ^ (p g - 1) ≤ u x ^ (p g - 1) :=
          Real.rpow_le_rpow hδ₀.le h.le (by linarith)
        have e2 : u x ^ p g = u x * u x ^ (p g - 1) := by
          have := Real.rpow_add hu 1 (p g - 1)
          rw [Real.rpow_one, add_sub_cancel] at this
          exact this
        have e3 : δ₀ ^ (1 - p g) * δ₀ ^ (p g - 1) = 1 := by
          rw [← Real.rpow_add hδ₀]; simp
        have e4 : 0 ≤ δ₀ ^ (1 - p g) := by positivity
        calc u x = u x * (δ₀ ^ (1 - p g) * δ₀ ^ (p g - 1)) := by rw [e3, mul_one]
          _ ≤ u x * (δ₀ ^ (1 - p g) * u x ^ (p g - 1)) := by gcongr
          _ = δ₀ ^ (1 - p g) * u x ^ p g := by rw [e2]; ring
          _ ≤ δ₀ + δ₀ ^ (1 - p g) * u x ^ p g := by linarith
    · rw [Set.indicator_of_notMem hx, huS x hx, zero_add]
      have := Real.rpow_nonneg (le_refl (0 : ℝ)) (p g)
      rw [Real.zero_rpow (by linarith), mul_zero]
  have hind : Integrable (S.indicator fun _ => δ₀) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSv)
  have hI : Integrable fun x => S.indicator (fun _ => δ₀) x + δ₀ ^ (1 - p g) * u x ^ p g :=
    hind.add (hup.const_mul _)
  have hui : Integrable u := hI.mono' hum.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hu0 x)]; exact hpt x)
  calc ∫ x, u x ≤ ∫ x, (S.indicator (fun _ => δ₀) x + δ₀ ^ (1 - p g) * u x ^ p g) :=
        integral_mono hui hI hpt
    _ = δ₀ * (volume S).toReal + δ₀ ^ (1 - p g) * ∫ x, u x ^ p g := by
        rw [integral_add hind (hup.const_mul _), integral_indicator_const _ hS,
          integral_const_mul, smul_eq_mul, mul_comm]
        rfl

theorem volume_ball_toReal_le (a : Plane) {R : ℝ} (hR : 0 ≤ R) :
    (volume (ball a R)).toReal ≤ 4 * R ^ 2 := by
  have h : volume (closedBall a R) ≤ ENNReal.ofReal (4 * R ^ 2) := by
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin]
    rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, div_one,
      Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.pi_le_four, sq_nonneg R]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono ball_subset_closedBall).trans h)

/-- Mass under restriction: `∫ (C - W) ≤ 4g² + 2g⁷/c₁` for `0 ≤ W ≤ C` supported in a disk of
radius `≤ 1`, with price deficit at most `g^6` (`u ≤ g² + g^{-2g} u^p`, `L₁ ≥ c₁/g`). -/
theorem abs_mass_sub_le_of_le (hg : 0 < g) {ν ν' d c₁ : ℝ} (hν'0 : 0 ≤ ν') (hν : 2 * ν' ≤ ν)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hc₁ : 0 < c₁) (hL1 : c₁ / g ≤ L1 g)
    (hgg : g ^ (-(2 * g)) ≤ 2) (hsmall : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g)
    {C W : Plane → ℝ} {x₀ : Plane} (hC : IsPot g C) (hCi : Integrable C) (hW : IsPot g W)
    (hWC : ∀ y, W y ≤ C y) (hCs : ∀ y, C y ≠ 0 → dist y x₀ < d)
    (hCm : |mass C - 4 * Real.pi * g| ≤ ν' * (4 * Real.pi * g))
    (hPW : price g C - price g W ≤ g ^ 6) :
    |mass W - 4 * Real.pi * g| ≤ ν * (4 * Real.pi * g) := by
  have hWi : Integrable W := hCi.mono' hW.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hW.nonneg x)]; exact hWC x)
  have hD := isPot_sub hW hC hWC
  have hS : ∀ y, y ∉ ball x₀ d → (C - W) y = 0 := by
    intro y hy
    have hCy : C y = 0 := by
      by_contra hne
      exact hy (mem_ball.2 (hCs y hne))
    have hWy : W y = 0 := le_antisymm (hCy ▸ hWC y) (hW.nonneg y)
    simp only [Pi.sub_apply, hCy, hWy, sub_zero]
  have hDi := integrable_rpow_p hg hD.nonneg hD.memLp
  have hint := integral_le_of_rpow hg measurableSet_ball measure_ball_lt_top.ne hD.measurable
    hD.nonneg hS hDi (pow_pos hg 2)
  have hvol : (volume (ball x₀ d)).toReal ≤ 4 := by
    have h1 := volume_ball_toReal_le x₀ hd0.le
    have h2 : d ^ 2 ≤ 1 := pow_le_one₀ hd0.le hd1
    linarith
  have hgg' : (g ^ 2) ^ (1 - p g) ≤ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    convert hgg using 2
    simp only [LTFixedRank.Exps.p]
    push_cast; ring
  have e4 : 0 ≤ ∫ x, (C - W) x ^ p g :=
    integral_nonneg fun x => Real.rpow_nonneg (hD.nonneg x) _
  have hDp : ∫ x, (C - W) x ^ p g ≤ g ^ 7 / c₁ := by
    have e3 : L1 g * ∫ x, (C - W) x ^ p g ≤ g ^ 6 := by
      rw [← price_eq]; exact (price_sub_le hg hW hC hWC).trans hPW
    rw [div_le_iff₀ hg] at hL1
    rw [le_div_iff₀ hc₁]
    calc (∫ x, (C - W) x ^ p g) * c₁ ≤ (∫ x, (C - W) x ^ p g) * (L1 g * g) :=
          mul_le_mul_of_nonneg_left hL1 e4
      _ = (L1 g * ∫ x, (C - W) x ^ p g) * g := by ring
      _ ≤ g ^ 6 * g := mul_le_mul_of_nonneg_right e3 hg.le
      _ = g ^ 7 := by ring
  have hmassCW : mass C - mass W = ∫ x, (C - W) x := by
    rw [mass, mass, ← integral_sub hCi hWi]; rfl
  have hint2 : ∫ x, (C - W) x ≤ 2 * Real.pi * ν * g := by
    have e2 : g ^ 2 * (volume (ball x₀ d)).toReal ≤ g ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    have e3 : (g ^ 2) ^ (1 - p g) * ∫ x, (C - W) x ^ p g ≤ 2 * (g ^ 7 / c₁) :=
      mul_le_mul hgg' hDp e4 (by norm_num)
    calc ∫ x, (C - W) x ≤ g ^ 2 * (volume (ball x₀ d)).toReal +
          (g ^ 2) ^ (1 - p g) * ∫ x, (C - W) x ^ p g := hint
      _ ≤ g ^ 2 * 4 + 2 * (g ^ 7 / c₁) := add_le_add e2 e3
      _ = 4 * g ^ 2 + 2 * g ^ 7 / c₁ := by ring
      _ ≤ 2 * Real.pi * ν * g := hsmall
  have hCW0 : 0 ≤ ∫ x, (C - W) x := integral_nonneg hD.nonneg
  have hX : 0 ≤ 4 * Real.pi * g := by positivity
  have h1 : ν' * (4 * Real.pi * g) ≤ ν * (4 * Real.pi * g) / 2 := by
    have := mul_le_mul_of_nonneg_right hν hX
    linarith
  have h2 : 2 * Real.pi * ν * g = ν * (4 * Real.pi * g) / 2 := by ring
  have h3 : 0 ≤ ν' * (4 * Real.pi * g) := mul_nonneg hν'0 hX
  rw [abs_le] at hCm ⊢
  constructor <;> linarith [hCm.1, hCm.2]

/-! ### The restriction lemma -/

/-- The pole of a restriction `W ≤ C` of a core of relative price loss `l ≤ g^6`. -/
theorem restrict_pole (hg : 0 < g) (hg1 : g ≤ 1 / 10) {ν' : ℝ} (hν'1 : ν' ≤ 1 / 10) {C : Plane → ℝ} (hC : IsPot g C) (hCp0 : 0 < pole C)
    (hCp1 : pole C ≤ 1) (hClog : g * |Real.log (pole C)| ≤ ν') (hCP : |price g C - 1| ≤ ν')
    {W : Plane → ℝ} (hW : IsPot g W) (hWC : ∀ y, W y ≤ C y)
    {l : ℝ} (hl0 : 0 ≤ l) (hl : price g C - price g W ≤ l * pole C ^ r g) (hlg : l ≤ g ^ 6) :
    0 < pole W ∧ pole W ≤ pole C ∧ (1 - 80 * l ^ (1 / p g)) * pole C ^ r g ≤ pole W ^ r g ∧
      pole C / 2 ≤ pole W ∧ price g W ≤ 2 * pole W ^ r g ∧ Admissible g W := by
  have hg1' : g ≤ 1 := by linarith
  have hrg : r g = 2 * g := rfl
  have hpg : p g = 1 + g := rfl
  -- prices
  have hPW : price g W ≤ price g C :=
    price_mono hg hW.nonneg hC.memLp hC.nonneg hWC hW.measurable.aestronglyMeasurable
  have hPC1 : price g C ≤ 1 + ν' := by linarith [(abs_le.1 hCP).2]
  have hPC2 : 1 - ν' ≤ price g C := by linarith [(abs_le.1 hCP).1]
  have hlog0 : Real.log (pole C) ≤ 0 := Real.log_nonpos hCp0.le hCp1
  have hlogν : -(g * Real.log (pole C)) ≤ ν' := by
    rw [abs_of_nonpos hlog0] at hClog; linarith
  have hpr1 : 1 - 2 * ν' ≤ pole C ^ r g := by
    rw [Real.rpow_def_of_pos hCp0]
    have := Real.add_one_le_exp (Real.log (pole C) * r g)
    rw [hrg] at this ⊢
    nlinarith
  have hpr2 : pole C ^ r g ≤ 1 := Real.rpow_le_one hCp0.le hCp1 (r_pos hg).le
  have hg6 : g ^ 6 ≤ 1 / 10 := by
    calc g ^ 6 ≤ g := pow_le_of_le_one hg.le hg1' (by norm_num)
      _ ≤ 1 / 10 := hg1
  have hlp : l * pole C ^ r g ≤ g ^ 6 := by
    calc l * pole C ^ r g ≤ l * 1 := mul_le_mul_of_nonneg_left hpr2 hl0
      _ ≤ g ^ 6 := by rw [mul_one]; exact hlg
  have hPWpos : 0 < price g W := by linarith
  have hCa : Admissible g C := hC.admissible (fun h0 => by
    have := price_eq_zero_of_ae hg h0; linarith)
  have hWa : Admissible g W := hW.admissible (fun h0 => by
    have := price_eq_zero_of_ae hg h0; linarith)
  -- `q = l^{1/p} ≤ g^3`
  set q := l ^ (1 / p g) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hl0 _
  have hqg : q ≤ g ^ 3 := by
    have hl1 : l ≤ 1 := hlg.trans (pow_le_one₀ hg.le hg1')
    have hexp : (1 / 2 : ℝ) ≤ 1 / p g := by
      rw [hpg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc q ≤ l ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hl0 hl1 (by norm_num) hexp
      _ ≤ (g ^ 6) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hl0 hlg (by norm_num)
      _ = g ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_natCast]; norm_num
  have hg3 : g ^ 3 ≤ 1 / 1000 := by
    calc g ^ 3 ≤ (1 / 10) ^ 3 := pow_le_pow_left₀ hg.le hg1 3
      _ = 1 / 1000 := by norm_num
  -- the pole
  obtain ⟨δ, hδ0, hδeq, hpole⟩ := pole_ge_of_le hg hg1' hWa hCa hWC hCp1 (P := 2) (by norm_num)
    (by linarith) hl0 hl (by linarith)
  have hpW0 : 0 < pole W := pole_pos hg hWa
  have hpWC : pole W ≤ pole C := pole_le_pole hg hWa hCa hWC
  have hlog8 : Real.log (4 * 2) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * 2 by norm_num); linarith
  have hgδ : g * δ ≤ 36 * q := by
    have e1 : g * ((1 + Real.log (4 * 2)) / g - Real.log (pole C)) ≤ 9 := by
      rw [mul_sub, mul_div_cancel₀ _ hg.ne']; linarith
    have e2 : (1 - 2 * q) * (g * δ) ≤ 18 * q := by
      calc (1 - 2 * q) * (g * δ) = g * ((1 - 2 * q) * δ) := by ring
        _ = 2 * q * (g * ((1 + Real.log (4 * 2)) / g - Real.log (pole C))) := by
            rw [hδeq]; ring
        _ ≤ 2 * q * 9 := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = 18 * q := by ring
    have e3 : 0 ≤ g * δ := mul_nonneg hg.le hδ0
    nlinarith
  have hpoleR : (1 - 80 * q) * pole C ^ r g ≤ pole W ^ r g := by
    have e1 : (pole C * Real.exp (-δ)) ^ r g ≤ pole W ^ r g :=
      Real.rpow_le_rpow (by positivity) hpole (r_pos hg).le
    rw [Real.mul_rpow hCp0.le (Real.exp_pos _).le, ← Real.exp_mul] at e1
    have e2 : 1 - 72 * q ≤ Real.exp (-δ * r g) := by
      have h1 := Real.add_one_le_exp (-δ * r g)
      have h2 : -δ * r g = -2 * (g * δ) := by rw [hrg]; ring
      rw [h2] at h1 ⊢
      linarith
    have e3 : 0 ≤ pole C ^ r g := (Real.rpow_pos_of_pos hCp0 _).le
    nlinarith
  have hhalf : pole C / 2 ≤ pole W := by
    have hδ1 : δ ≤ 1 / 2 := by
      have hg2 : 36 * g ^ 2 ≤ 1 / 2 := by
        have : g ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hg.le hg1 2
        linarith
      have e1 : g * δ ≤ g * (1 / 2) :=
        calc g * δ ≤ 36 * q := hgδ
          _ ≤ 36 * g ^ 3 := by linarith
          _ = g * (36 * g ^ 2) := by ring
          _ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hg2 hg.le
      exact le_of_mul_le_mul_left e1 hg
    have e1 := Real.add_one_le_exp (-δ)
    have e2 : pole C * (1 / 2) ≤ pole C * Real.exp (-δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hCp0.le
    linarith
  have hprice : price g W ≤ 2 * pole W ^ r g := by
    have e1 : (92 / 100 : ℝ) * (8 / 10) ≤ (1 - 80 * q) * pole C ^ r g :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  exact ⟨hpW0, hpWC, hpoleR, hhalf, hprice, hWa⟩

/-- **Restriction to a core** (paper, lines 1031–1039). -/
theorem isTemplateAt_restrict (hg : 0 < g) (hg1 : g ≤ 1 / 10) {ν ν' b d c₁ : ℝ}
    (hν'0 : 0 ≤ ν') (hν'1 : ν' ≤ 1 / 10) (hν : 2 * ν' ≤ ν) (hd0 : 0 < d)
    (hd : d ≤ Real.exp (-b / g)) (hd1 : d ≤ 1) (hc₁ : 0 < c₁) (hL1 : c₁ / g ≤ L1 g)
    (hgg : g ^ (-(2 * g)) ≤ 2) (hsmall : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g)
    {C : Plane → ℝ} {x₀ : Plane} (hC : IsPot g C) (hCi : Integrable C)
    (hCs : ∀ y, C y ≠ 0 → dist y x₀ < d) (hCp0 : 0 < pole C) (hCp1 : pole C ≤ 1)
    (hClog : g * |Real.log (pole C)| ≤ ν') (hCP : |price g C - 1| ≤ ν')
    (hCm : |mass C - 4 * Real.pi * g| ≤ ν' * (4 * Real.pi * g))
    (hCn : ∀ k : ℝ, 0 < k → neutralNorm C k ≤ ν')
    {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (hWC : ∀ y, W y ≤ C y)
    {l : ℝ} (hl0 : 0 ≤ l) (hl : price g C - price g W ≤ l * pole C ^ r g) (hlg : l ≤ g ^ 6) :
    0 < pole W ∧ pole W ≤ pole C ∧ IsTemplateAt g ν b 2 (pole W) x₀ W ∧
      (1 - 80 * l ^ (1 / p g)) * pole C ^ r g ≤ pole W ^ r g ∧ pole C / 2 ≤ pole W := by
  have hW : IsPot g W := hC.of_le hWm hW0 hWC
  obtain ⟨hpW0, hpWC, hpoleR, hhalf, hprice, hWa⟩ :=
    restrict_pole hg hg1 hν'1 hC hCp0 hCp1 hClog hCP hW hWC hl0 hl hlg
  have hpr2 : pole C ^ r g ≤ 1 := Real.rpow_le_one hCp0.le hCp1 (r_pos hg).le
  have hlp : price g C - price g W ≤ g ^ 6 :=
    hl.trans (by
      calc l * pole C ^ r g ≤ l * 1 := mul_le_mul_of_nonneg_left hpr2 hl0
        _ ≤ g ^ 6 := by rw [mul_one]; exact hlg)
  refine ⟨hpW0, hpWC, ?_, hpoleR, hhalf⟩
  -- the template bounds in native units
  set t := pole W with ht
  refine
    { admissible := admissible_rescale hg hpW0 x₀ hWa
      price_le := ?_
      abs_mass_sub_le := ?_
      support_subset := ?_
      neutralNorm_le := ?_
      pole_eq := ?_ }
  · rw [price_rescale hpW0 x₀ hW0, Real.rpow_neg hpW0.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpW0 _), mul_comm]
    exact hprice
  · rw [mass_rescale hpW0 x₀]
    exact abs_mass_sub_le_of_le hg hν'0 hν hd0 hd1 hc₁ hL1 hgg hsmall hC hCi hW hWC hCs hCm hlp
  · intro z hz
    rw [Function.mem_support] at hz
    simp only [LTFixedRank.rescale] at hz
    have hWz : W (x₀ + t⁻¹ • z) ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
    have hCz : C (x₀ + t⁻¹ • z) ≠ 0 := fun h0 =>
      hWz (le_antisymm (h0 ▸ hWC _) (hW0 _))
    have h1 := hCs _ hCz
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpW0).le,
      inv_mul_lt_iff₀ hpW0] at h1
    rw [mem_closedBall, dist_zero_right]
    have ht1 : t ≤ 1 := hpWC.trans hCp1
    calc ‖z‖ ≤ t * d := h1.le
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right ht1 hd0.le
      _ = d := one_mul d
      _ ≤ Real.exp (-b / g) := hd
  · intro k hk
    rw [neutralNorm_rescale hg hW hpW0 x₀ hk]
    exact (neutralNorm_le_of_le hg hW hC hCi hWC (mul_pos hpW0 hk)).trans
      ((hCn _ (mul_pos hpW0 hk)).trans (by linarith))
  · rw [pole_rescale hpW0, inv_mul_cancel₀ hpW0.ne']

end LTSmallExp.Local
