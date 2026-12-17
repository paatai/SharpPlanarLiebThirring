import LTFixedRank.Screen.Joining.Wells

/-!
# Integrability of the source terms and the scattering decomposition

With `ψ_y = 2π Γ(·, y)` the true field of a point source at `y`:

* `ae_src_integrable`: for a.e. `y`, `W ψ_y` is integrable (hence so is every `W_l ψ_y`);
* `ae_left_integrable`: for every `j`, for a.e. `x`, `z ↦ Γ_j(x,z) W_j(z)` is integrable;
* `ae_scatter_decomp`: for a.e. `x`, every integrable `f` whose sources are separated from the
  disc of `W_j` satisfies `∫ Γ_j(x,w) f(w) dw = (G * f)(x) + T_j(G * f)(x)` (Fubini).
-/

open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology

noncomputable section

namespace LTFixedRank

/-- If `g ≥ c > 0` wherever `v ≠ 0` and `g v` is integrable, then `v` is integrable. -/
theorem integrable_of_mul_ge {g v : Plane → ℝ} (hgm : Measurable g) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z, v z ≠ 0 → c ≤ g z) (hint : Integrable (fun z => g z * v z)) : Integrable v := by
  have hq : Integrable (fun z => g z * v z / g z) := by
    refine Integrable.mono (hint.div_const c)
      (hint.aemeasurable.div hgm.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    by_cases h : v z = 0
    · simp [h]
    · have hg := hpos z h
      have hg0 : 0 < g z := lt_of_lt_of_le hc hg
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hg0, abs_of_pos hc]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc hg
  refine hq.congr (Eventually.of_forall fun z => ?_)
  by_cases h : v z = 0
  · simp [h]
  · have : g z ≠ 0 := (lt_of_lt_of_le hc (hpos z h)).ne'
    field_simp

/-- A property holding a.e. holds at some point of every ball. -/
theorem exists_mem_ball_of_ae {P : Plane → Prop} (h : ∀ᵐ x, P x) (c : Plane) {r : ℝ}
    (hr : 0 < r) : ∃ x ∈ ball c r, P x := by
  by_contra hne
  push Not at hne
  have hsub : ball c r ⊆ {x | ¬P x} := fun x hx => hne x hx
  have h0 : volume {x | ¬P x} = 0 := ae_iff.1 h
  exact (measure_ball_pos volume c hr).ne' (measure_mono_null hsub h0)

/-- A point at distance `s` from `c`. -/
def offPoint (c : Plane) (s : ℝ) : Plane := c + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

lemma norm_offPoint (c : Plane) {s : ℝ} (hs : 0 ≤ s) : ‖offPoint c s - c‖ = s := by
  simp [offPoint, norm_smul, abs_of_nonneg hs]

/-- The field `x ↦ ∫ G₁(x - z) f(z) dz` of a source `f`. -/
def fieldOf (f : Plane → ℝ) (x : Plane) : ℝ := ∫ z, freeKernel 1 (x - z) * f z

/-- The true field of a point source at `y`: `ψ_y = 2π Γ(·, y)`. -/
def psiField {m : ℕ} (W : Fin m → Plane → ℝ) (y z : Plane) : ℝ :=
  2 * π * resolventKernel (∑ i, W i) 1 z y

/-- The source `(Σ_{l ∈ s} W_l) ψ_y`. -/
def srcPart {m : ℕ} (W : Fin m → Plane → ℝ) (s : Finset (Fin m)) (y z : Plane) : ℝ :=
  (∑ l ∈ s, W l) z * psiField W y z

variable {m : ℕ}

namespace WellHyp

variable {γ : ℝ} {W : Fin m → Plane → ℝ} {x₀ : Fin m → Plane} {A : Fin m → ℝ}
  (H : WellHyp γ W x₀ A)
include H

lemma le_sum (l : Fin m) (z : Plane) : W l z ≤ (∑ i, W i) z := by
  have := H.sum_le_total {l} z
  simpa using this

/-- The ratio `W_l / W` is measurable and lies in `[0, 1]`. -/
lemma ratio_bounds (l : Fin m) (z : Plane) :
    0 ≤ W l z / (∑ i, W i) z ∧ W l z / (∑ i, W i) z ≤ 1 := by
  have h0 := H.nonneg l z
  have h1 := H.le_sum l z
  refine ⟨div_nonneg h0 (le_trans h0 h1), ?_⟩
  rcases (le_trans h0 h1).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).2 h1

lemma ratio_mul (l : Fin m) (z : Plane) (t : ℝ) :
    W l z * t = W l z / (∑ i, W i) z * ((∑ i, W i) z * t) := by
  rcases (le_trans (H.nonneg l z) (H.le_sum l z)).eq_or_lt with h | h
  · have : W l z = 0 := le_antisymm (h ▸ H.le_sum l z) (H.nonneg l z)
    rw [this]; simp
  · field_simp

/-- A part `W_l t` of an integrable `W t` is integrable. -/
lemma integrable_part {t : Plane → ℝ} (ht : Integrable (fun z => (∑ i, W i) z * t z))
    (s : Finset (Fin m)) : Integrable (fun z => (∑ l ∈ s, W l) z * t z) := by
  have hrat : ∀ z, (∑ l ∈ s, W l) z * t z =
      (∑ l ∈ s, W l) z / (∑ i, W i) z * ((∑ i, W i) z * t z) := by
    intro z
    have h0 := H.sum_nonneg s z
    have h1 := H.sum_le_total s z
    rcases (le_trans h0 h1).eq_or_lt with h | h
    · have : (∑ l ∈ s, W l) z = 0 := le_antisymm (h ▸ h1) h0
      rw [this]; simp
    · field_simp
  simp_rw [hrat]
  refine ht.bdd_mul (c := 1) ?_ (Eventually.of_forall fun z => ?_)
  · exact ((H.sum_meas s).div (H.sum_meas Finset.univ)).aestronglyMeasurable
  · have h0 := H.sum_nonneg s z
    have h1 := H.sum_le_total s z
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (le_trans h0 h1))]
    rcases (le_trans h0 h1).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).2 h1

/-- For a.e. `y`, `W Γ(·, y)` is integrable. -/
theorem ae_src_integrable :
    ∀ᵐ y, Integrable (fun z => (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y) := by
  -- a point far from all discs
  set R₀ : ℝ := ∑ i, (‖x₀ i‖ + A i) with hR₀
  have hR₀i : ∀ i, ‖x₀ i‖ + A i ≤ R₀ := fun i =>
    Finset.single_le_sum (f := fun i => ‖x₀ i‖ + A i)
      (fun i _ => add_nonneg (norm_nonneg _) (H.A_pos i).le) (Finset.mem_univ i)
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (H.A_pos i).le
  set p₀ : Plane := offPoint 0 (R₀ + 2)
  have hball : ∀ x ∈ ball p₀ 1, ∀ z, (∑ i, W i) z ≠ 0 → 1 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 2 * R₀ + 3 := by
    intro x hx z hz
    rw [Finset.sum_apply] at hz
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hzi := H.supp i z hi
    have hz0 : ‖z‖ ≤ R₀ := by
      calc ‖z‖ = ‖(z - x₀ i) + x₀ i‖ := by congr 1; abel
        _ ≤ ‖z - x₀ i‖ + ‖x₀ i‖ := norm_add_le _ _
        _ ≤ R₀ := by linarith [hR₀i i]
    have hp : ‖p₀‖ = R₀ + 2 := by
      have := norm_offPoint (0 : Plane) (s := R₀ + 2) (by linarith)
      simpa [p₀] using this
    rw [mem_ball, dist_eq_norm] at hx
    constructor
    · have : ‖p₀‖ ≤ ‖x - z‖ + ‖z‖ + ‖x - p₀‖ := by
        calc ‖p₀‖ = ‖(x - z) + z - (x - p₀)‖ := by congr 1; abel
          _ ≤ ‖(x - z) + z‖ + ‖x - p₀‖ := norm_sub_le _ _
          _ ≤ ‖x - z‖ + ‖z‖ + ‖x - p₀‖ := by gcongr; exact norm_add_le _ _
      linarith
    · calc ‖x - z‖ = ‖(x - p₀) + p₀ - z‖ := by congr 1; abel
        _ ≤ ‖(x - p₀) + p₀‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ ‖x - p₀‖ + ‖p₀‖ + ‖z‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 2 * R₀ + 3 := by linarith
  filter_upwards [H.ae_free_identity] with y hy
  obtain ⟨x, hx, hxi⟩ := exists_mem_ball_of_ae hy p₀ one_pos
  have hc : 0 < (2 * π)⁻¹ * besselK0 (2 * R₀ + 3) := by
    have := besselK0_pos (show (0 : ℝ) < 2 * R₀ + 3 by positivity)
    positivity
  refine integrable_of_mul_ge (g := fun z => freeKernel 1 (x - z))
    (measurable_freeKernel_one.comp (measurable_const.sub measurable_id)) hc ?_ ?_
  · intro z hz
    have hWz : (∑ i, W i) z ≠ 0 := fun h => hz (by rw [h, zero_mul])
    obtain ⟨h1, h2⟩ := hball x hx z hWz
    unfold freeKernel
    rw [one_mul]
    gcongr
    exact besselK0_antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by positivity)) h2
  · convert hxi.1 using 2 with z; ring

/-- For every `j`, for a.e. `x`, `z ↦ Γ_j(x,z) W_j(z)` is integrable. -/
theorem ae_left_integrable (j : Fin m) :
    ∀ᵐ x, Integrable (fun z => resolventKernel (W j) 1 x z * W j z) := by
  set p₁ : Plane := offPoint (x₀ j) (A j + 3 / 2)
  have hA := H.A_pos j
  have hball : ∀ w ∈ ball p₁ (1 / 2), ∀ z, W j z ≠ 0 → 1 ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ 2 * A j + 2 := by
    intro w hw z hz
    have hzj := H.supp j z hz
    have hp : ‖p₁ - x₀ j‖ = A j + 3 / 2 := norm_offPoint (x₀ j) (by linarith)
    rw [mem_ball, dist_eq_norm] at hw
    constructor
    · have : ‖p₁ - x₀ j‖ ≤ ‖z - w‖ + ‖z - x₀ j‖ + ‖w - p₁‖ := by
        calc ‖p₁ - x₀ j‖ = ‖(z - x₀ j) - (z - w) - (w - p₁)‖ := by congr 1; abel
          _ ≤ ‖(z - x₀ j) - (z - w)‖ + ‖w - p₁‖ := norm_sub_le _ _
          _ ≤ ‖z - x₀ j‖ + ‖z - w‖ + ‖w - p₁‖ := by gcongr; exact norm_sub_le _ _
          _ = _ := by ring
      linarith
    · calc ‖z - w‖ = ‖(z - x₀ j) - (p₁ - x₀ j) - (w - p₁)‖ := by congr 1; abel
        _ ≤ ‖(z - x₀ j) - (p₁ - x₀ j)‖ + ‖w - p₁‖ := norm_sub_le _ _
        _ ≤ ‖z - x₀ j‖ + ‖p₁ - x₀ j‖ + ‖w - p₁‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ 2 * A j + 2 := by linarith
  filter_upwards [H.ae_single_identity j] with x hx
  obtain ⟨w, hw, hwi⟩ := exists_mem_ball_of_ae hx p₁ (by norm_num : (0 : ℝ) < 1 / 2)
  have hc : 0 < (2 * π)⁻¹ * besselK0 (2 * A j + 2) := by
    have := besselK0_pos (show (0 : ℝ) < 2 * A j + 2 by positivity)
    positivity
  refine integrable_of_mul_ge (g := fun z => freeKernel 1 (z - w))
    (measurable_freeKernel_one.comp (measurable_id.sub measurable_const)) hc ?_ ?_
  · intro z hz
    have hWz : W j z ≠ 0 := fun h => hz (by rw [h, mul_zero])
    obtain ⟨h1, h2⟩ := hball w hw z hWz
    unfold freeKernel
    rw [one_mul]
    gcongr
    exact besselK0_antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by positivity)) h2
  · convert hwi.1 using 2 with z; ring

/-- For a.e. `x`, the section `Γ_j(x, ·)` is a.e. strongly measurable. -/
theorem ae_section_left (j : Fin m) :
    ∀ᵐ x, AEStronglyMeasurable (fun z => resolventKernel (W j) 1 x z) volume := by
  obtain ⟨k, hk, hΓk, -⟩ := exists_measurable_resolventKernel (γ := γ) (u := 1) H.γ_pos
    (H.memLp j) (H.integrable j) (H.meas j) (H.nonneg j) one_pos (H.gapi j)
  filter_upwards [Measure.ae_ae_of_ae_prod hΓk] with x hx
  exact (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
    (hx.mono fun z hz => hz.symm)

/-- For a.e. `y`, the section `Γ(·, y)` is a.e. strongly measurable. -/
theorem ae_section_right :
    ∀ᵐ y, AEStronglyMeasurable (fun z => resolventKernel (∑ i, W i) 1 z y) volume := by
  obtain ⟨k, hk, hΓk, -⟩ := exists_measurable_resolventKernel (γ := γ) (u := 1) H.γ_pos
    (H.sum_memLp Finset.univ) (H.sum_integrable Finset.univ) (H.sum_meas Finset.univ)
    (H.sum_nonneg Finset.univ) one_pos H.gap
  filter_upwards [ae_ae_swap_prod' hΓk] with y hy
  exact (hk.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
    (hy.mono fun z hz => hz.symm)

/-- **Scattering decomposition** (Fubini over two separated discs): for a.e. `x`, for every
integrable `f` whose sources are at distance `≥ g` from the support of `W_j`,
`∫ Γ_j(x,w) f(w) dw = (G * f)(x) + T_j (G * f)(x)`. -/
theorem ae_scatter_decomp (j : Fin m) :
    ∀ᵐ x, ∀ (f : Plane → ℝ) (g : ℝ), 0 < g → Integrable f →
      (∀ z w, W j z ≠ 0 → f w ≠ 0 → g ≤ ‖z - w‖) →
      Integrable (fun w => freeKernel 1 (x - w) * f w) →
      ∫ w, resolventKernel (W j) 1 x w * f w =
        (∫ w, freeKernel 1 (x - w) * f w) +
          scattered (W j) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x := by
  filter_upwards [H.ae_single_identity j, H.ae_left_integrable j, H.ae_section_left j]
    with x hx hleft hsec
  intro f g hg hf hsep hGf
  set a : Plane → ℝ := fun z => resolventKernel (W j) 1 x z * W j z
  set F : Plane × Plane → ℝ := fun p => a p.1 * freeKernel 1 (p.1 - p.2) * f p.2
  have haesm : AEStronglyMeasurable a volume :=
    hsec.mul (H.meas j).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (haesm.comp_fst.mul ((measurable_freeKernel_one.comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable)).mul hf.aestronglyMeasurable.comp_snd
  have hFi : Integrable F (volume.prod volume) := by
    refine Integrable.mono' ((hleft.norm.mul_prod (hf.norm.const_mul ((2 * π)⁻¹ * besselK0 g))))
      hFm (Eventually.of_forall fun p => ?_)
    simp only [F, a]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h1 : W j p.1 = 0
    · simp [h1]
    by_cases h2 : f p.2 = 0
    · simp [h2]
    have hd := hsep p.1 p.2 h1 h2
    have hpos : 0 < ‖p.1 - p.2‖ := lt_of_lt_of_le hg hd
    have hK : freeKernel 1 (p.1 - p.2) ≤ (2 * π)⁻¹ * besselK0 g := by
      unfold freeKernel; rw [one_mul]; gcongr; exact besselK0_antitoneOn hg hpos hd
    rw [abs_of_nonneg (freeKernel_nonneg _ _)]
    have := abs_nonneg (resolventKernel (W j) 1 x p.1 * W j p.1)
    have := abs_nonneg (f p.2)
    calc |resolventKernel (W j) 1 x p.1 * W j p.1| * freeKernel 1 (p.1 - p.2) * |f p.2|
        ≤ |resolventKernel (W j) 1 x p.1 * W j p.1| * ((2 * π)⁻¹ * besselK0 g) * |f p.2| := by
          gcongr
      _ = _ := by ring
  have hswap := integral_integral_swap (f := fun z w => F (z, w)) hFi
  -- inner integrals
  have hin1 : ∀ z, ∫ w, F (z, w) = a z * ∫ w, freeKernel 1 (z - w) * f w := by
    intro z
    simp only [F]
    rw [← integral_const_mul]; congr 1; funext w; ring
  have hin2 : ∀ w, ∫ z, F (z, w) =
      (∫ z, resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w)) * f w := by
    intro w
    simp only [F, a]
    rw [← integral_mul_const]
  have hscat : scattered (W j) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x =
      ∫ w, (∫ z, resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w)) * f w := by
    unfold scattered
    have e1 : (fun z => resolventKernel (W j) 1 x z * W j z * ∫ w, freeKernel 1 (z - w) * f w) =
        fun z => ∫ w, F (z, w) := by funext z; rw [hin1]
    rw [e1, hswap]
    congr 1; funext w; exact hin2 w
  have hIf : Integrable (fun w =>
      (∫ z, resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w)) * f w) := by
    have := hFi.integral_prod_right
    exact this.congr (Eventually.of_forall fun w => hin2 w)
  have hcongr : (fun w => resolventKernel (W j) 1 x w * f w) =ᵐ[volume]
      fun w => freeKernel 1 (x - w) * f w +
        (∫ z, resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w)) * f w := by
    filter_upwards [hx] with w hw
    rw [hw.2]; ring
  rw [integral_congr_ae hcongr, integral_add hGf hIf, hscat]

lemma src_integrable_of {y : Plane}
    (hy : Integrable (fun z => (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y))
    (s : Finset (Fin m)) : Integrable (srcPart W s y) := by
  have h2 : Integrable (fun z => (∑ i, W i) z * psiField W y z) := by
    have := hy.const_mul (2 * π)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [psiField]; ring
  exact H.integrable_part h2 s

lemma conv_integrable_of {x y : Plane}
    (hx : Integrable (fun z => freeKernel 1 (x - z) * (∑ i, W i) z *
      resolventKernel (∑ i, W i) 1 z y)) (s : Finset (Fin m)) :
    Integrable (fun z => freeKernel 1 (x - z) * srcPart W s y z) := by
  have h2 : Integrable (fun z => (∑ i, W i) z * (2 * π * freeKernel 1 (x - z) *
      resolventKernel (∑ i, W i) 1 z y)) := by
    have := hx.const_mul (2 * π)
    refine this.congr (Eventually.of_forall fun z => ?_)
    ring
  have := H.integrable_part h2 s
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [srcPart, psiField]; ring

/-- `fieldOf (srcPart s)` splits into the single-well fields. -/
lemma fieldOf_srcPart_eq_sum {x y : Plane}
    (hx : Integrable (fun z => freeKernel 1 (x - z) * (∑ i, W i) z *
      resolventKernel (∑ i, W i) 1 z y)) (s : Finset (Fin m)) :
    fieldOf (srcPart W s y) x = ∑ l ∈ s, fieldOf (srcPart W {l} y) x := by
  unfold fieldOf
  rw [← integral_finsetSum s fun l _ => H.conv_integrable_of hx {l}]
  congr 1; funext z
  simp only [srcPart, Finset.sum_apply, Finset.sum_singleton]
  rw [Finset.sum_mul, Finset.mul_sum]

/-- **Field relation.** For a.e. `y`, every `j` and a.e. `x`:
`f_j(x) = 2πΓ_j(x,y) - K(|x-y|) + T_j h_j(x)`, with `f_l = G * (W_l ψ_y)`, `h_j = G * (T_j ψ_y)`,
and `ψ_y(x) = K(|x-y|) + Σ_l f_l(x)`. -/
theorem ae_field_relation {g : Fin m → ℝ} (hg : ∀ j, 0 < g j)
    (hsepD : ∀ j l, j ≠ l → ∀ z w, W j z ≠ 0 → W l w ≠ 0 → g j ≤ ‖z - w‖) :
    ∀ᵐ y, Integrable (fun z => (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y) ∧
      ∀ j, ∀ᵐ x,
        Integrable (fun z => freeKernel 1 (x - z) * (∑ i, W i) z *
          resolventKernel (∑ i, W i) 1 z y) ∧
        psiField W y x = besselK0 ‖x - y‖ + ∑ l, fieldOf (srcPart W {l} y) x ∧
        fieldOf (srcPart W {j} y) x = 2 * π * resolventKernel (W j) 1 x y - besselK0 ‖x - y‖ +
          scattered (W j) 1 (fieldOf (srcPart W (Finset.univ.erase j) y)) x := by
  have hwell : ∀ᵐ y, ∀ j, ∀ᵐ x, Integrable (fun w => resolventKernel (W j) 1 x w *
        (∑ l ∈ Finset.univ.erase j, W l) w * resolventKernel (∑ i, W i) 1 w y) ∧
      resolventKernel (∑ i, W i) 1 x y = resolventKernel (W j) 1 x y +
        ∫ w, resolventKernel (W j) 1 x w * (∑ l ∈ Finset.univ.erase j, W l) w *
          resolventKernel (∑ i, W i) 1 w y := ae_all_iff.2 fun j => H.ae_well_identity j
  filter_upwards [H.ae_src_integrable, H.ae_free_identity, hwell] with y hy1 hy2 hy3
  refine ⟨hy1, fun j => ?_⟩
  filter_upwards [hy2, hy3 j, H.ae_scatter_decomp j] with x hx2 hx3 hx4
  have hK : 2 * π * freeKernel 1 (x - y) = besselK0 ‖x - y‖ := by
    unfold freeKernel; rw [one_mul]; field_simp
  -- `ψ(x) = K + Σ_l f_l(x)`
  have hpsi : psiField W y x = besselK0 ‖x - y‖ + fieldOf (srcPart W Finset.univ y) x := by
    simp only [psiField]
    rw [hx2.2, mul_add, hK]
    congr 1
    unfold fieldOf
    rw [← integral_const_mul]; congr 1; funext z
    simp only [srcPart, psiField]; ring
  have hsplit := H.fieldOf_srcPart_eq_sum hx2.1 Finset.univ
  have hsplitj := H.fieldOf_srcPart_eq_sum hx2.1 (Finset.univ.erase j)
  -- the well identity, times `2π`
  have hwellx : psiField W y x = 2 * π * resolventKernel (W j) 1 x y +
      ∫ w, resolventKernel (W j) 1 x w * srcPart W (Finset.univ.erase j) y w := by
    simp only [psiField]
    rw [hx3.2, mul_add]
    congr 1
    rw [← integral_const_mul]; congr 1; funext w
    simp only [srcPart, psiField]; ring
  have hdec := hx4 (srcPart W (Finset.univ.erase j) y) (g j) (hg j) (H.src_integrable_of hy1 _)
    (fun z w hz hw => by
      simp only [srcPart] at hw
      have hT : (∑ l ∈ Finset.univ.erase j, W l) w ≠ 0 := fun h => hw (by rw [h, zero_mul])
      rw [Finset.sum_apply] at hT
      obtain ⟨l, hl, hl0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
      exact hsepD j l (Finset.ne_of_mem_erase hl).symm z w hz hl0)
    (H.conv_integrable_of hx2.1 _)
  refine ⟨hx2.1, by rw [hpsi, hsplit], ?_⟩
  have hsum : ∑ l, fieldOf (srcPart W {l} y) x =
      fieldOf (srcPart W {j} y) x + fieldOf (srcPart W (Finset.univ.erase j) y) x := by
    rw [hsplitj]
    exact (Finset.add_sum_erase (s := Finset.univ) (f := fun l => fieldOf (srcPart W {l} y) x)
      (Finset.mem_univ j)).symm
  have e1 := hpsi
  rw [hsplit, hsum] at e1
  rw [hwellx, hdec] at e1
  unfold fieldOf at e1 ⊢
  linarith

/-- **The point-source field**: for a.e. `y`, for a.e. `x`,
`ψ_y(x) = K(|x - y|) + Σ_l f_l(x)`. -/
theorem ae_psi_identity :
    ∀ᵐ y, ∀ᵐ x, psiField W y x = besselK0 ‖x - y‖ + ∑ l, fieldOf (srcPart W {l} y) x := by
  filter_upwards [H.ae_free_identity] with y hy2
  filter_upwards [hy2] with x hx2
  have hK : 2 * π * freeKernel 1 (x - y) = besselK0 ‖x - y‖ := by
    unfold freeKernel; rw [one_mul]; field_simp
  have hpsi : psiField W y x = besselK0 ‖x - y‖ + fieldOf (srcPart W Finset.univ y) x := by
    simp only [psiField]
    rw [hx2.2, mul_add, hK]
    congr 1
    unfold fieldOf
    rw [← integral_const_mul]; congr 1; funext z
    simp only [srcPart, psiField]; ring
  rw [hpsi, H.fieldOf_srcPart_eq_sum hx2.1 Finset.univ]

end WellHyp

end LTFixedRank
