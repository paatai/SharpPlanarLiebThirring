import LTSmallExp.Selection.Mass
import LTSmallExp.Selection.Structure
import LTSmallExp.Variation.BSOperator
import LTSmallExp.Local.Outputs

/-!
# Strengthened templates in `(extract)` (blueprint `selection.md`, §2.2 (E3), (E4))

For a translated dilated template `Y` of pole `t` (price at most two in native units) and
`0 < q < 1/2`, the potential `Y/(1 - q)`:

* has pole `p' ∈ [t, t e^{2q/(cg)}]`, `c` the constant of the chord bound (`pole_smul_bounds`);
* in units of `p'` about any point `x` of the support of `Y` it has the template bounds with
  tolerance `2ν`, price up to three and radius exponent `b/2`, provided `p' ≤ e t`
  (`templateBounds_smul`).

The packing condition (pack) of the `Y_i` passes to the `Y_i/(1 - q)` with `A/2` and `2J/g`
(`pack_smul`).
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Selection.Extract

open LTFixedRank (bsMul rescale)
open LTFixedRank.Exps (p r)

variable {g : ℝ}

theorem admissible_smul {X : Plane → ℝ} (hX : Admissible g X) {a : ℝ} (ha : 0 < a) :
    Admissible g (a • X) := by
  refine (hX.isPot.const_mul ha.le).admissible fun h0 => hX.2.2.2 ?_
  filter_upwards [h0] with y hy
  have h : a * X y = 0 := hy
  simpa [ha.ne'] using h

theorem price_smul {X : Plane → ℝ} (hX0 : ∀ x, 0 ≤ X x) {a : ℝ} (ha : 0 ≤ a) :
    price g (a • X) = a ^ p g * price g X := by
  rw [price_eq, price_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (fun x => (a * X x) ^ p g) = fun x => a ^ p g * X x ^ p g from
    funext fun x => Real.mul_rpow ha (hX0 x), integral_const_mul]
  ring

theorem mass_smul (a : ℝ) (X : Plane → ℝ) : mass (a • X) = a * mass X := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- **(E3)** The pole of `Y/(1 - q)` lies in `[t, t e^{2q/(cg)}]`. -/
theorem pole_smul_bounds {cc : ℝ} (hcc : 0 < cc)
    (hch : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ X : Plane → ℝ, Admissible γ X → price γ X ≤ 2 →
      pole X = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ‖bsMul X (Real.exp s)‖ ≤ 1 - cc * γ * s ∧ 1 + cc * γ * s ≤ ‖bsMul X (Real.exp (-s))‖)
    {q ν b t : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hq : 0 < q) (hq2 : q < 1 / 2)
    (hs : 2 * q / (cc * g) ≤ 1) {c : Plane} {Y : Plane → ℝ} (ht : 0 < t)
    (hY : IsTemplateAt g ν b 2 t c Y) :
    t ≤ pole ((1 - q)⁻¹ • Y) ∧ pole ((1 - q)⁻¹ • Y) ≤ t * Real.exp (2 * q / (cc * g)) := by
  have hYa := admissible_of_isTemplateAt hg ht hY
  have hX : IsTemplate g ν b 2 (rescale t c Y) := hY
  have hpole := hY.pole_eq ht
  have hq1 : 0 < 1 - q := by linarith
  have ha0 : 0 < (1 - q)⁻¹ := inv_pos.2 hq1
  have ha1 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ hq1).2 (by linarith)
  have hY'a := admissible_smul hYa ha0
  constructor
  · have h1 : 1 ≤ ‖bsMul Y t‖ := (le_pole_iff hg hYa ht).1 hpole.ge
    refine (le_pole_iff hg hY'a ht).2 ?_
    rw [norm_bsMul_smul hg hYa.isPot ha0.le ht]
    nlinarith
  · set s := 2 * q / (cc * g) with hs_def
    have hs0 : 0 ≤ s := by positivity
    obtain ⟨hup, -⟩ := hch g hg hg1 _ hX.admissible hX.price_le hX.pole_eq s hs0 hs
    rw [norm_bsMul_rescale hg ht c hYa.1 hYa.2.1 hYa.2.2.1 (Real.exp_pos _)] at hup
    have hcs : cc * g * s = 2 * q := by rw [hs_def]; field_simp
    rw [hcs] at hup
    have hk : 0 < t * Real.exp s := mul_pos ht (Real.exp_pos _)
    have h2 : ‖bsMul ((1 - q)⁻¹ • Y) (t * Real.exp s)‖ < 1 := by
      rw [norm_bsMul_smul hg hYa.isPot ha0.le hk, inv_mul_lt_iff₀ hq1]
      linarith
    exact (lt_of_not_ge fun h => absurd ((le_pole_iff hg hY'a hk).1 h) (not_le.2 h2)).le

/-- **(E4)** In units of its pole `t' ∈ [t, e t]` about a point `x` of the support, `Y/(1 - q)` has
the template bounds with tolerance `2ν`, price up to three and radius exponent `b/2`. -/
theorem templateBounds_smul {q ν b t t' : ℝ} (hg : 0 < g) (hν : 0 < ν) (hq : 0 < q)
    (hq2 : q < 1 / 2) (hqp : ((1 - q)⁻¹) ^ p g ≤ 3 / 2) (hqν : q * (1 + 2 * ν) ≤ ν)
    (hrad : 2 * Real.exp 1 * Real.exp (-b / g) ≤ Real.exp (-(b / 2) / g))
    {c x : Plane} {Y : Plane → ℝ} (ht : 0 < t) (hY : IsTemplateAt g ν b 2 t c Y) (hx : Y x ≠ 0)
    (htt' : t ≤ t') (ht'e : t' ≤ t * Real.exp 1) :
    TemplateBounds g (2 * ν) (b / 2) 3 (rescale t' x ((1 - q)⁻¹ • Y)) := by
  have hYa := admissible_of_isTemplateAt hg ht hY
  have hX : IsTemplate g ν b 2 (rescale t c Y) := hY
  have hq1 : 0 < 1 - q := by linarith
  set a := (1 - q)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 hq1
  have ha1 : 1 ≤ a := (one_le_inv₀ hq1).2 (by linarith)
  have ha2 : a ≤ 2 := by
    rw [ha, inv_le_comm₀ hq1 (by norm_num)]
    linarith
  have hY'a := admissible_smul hYa ha0
  have ht' : 0 < t' := ht.trans_le htt'
  refine ⟨admissible_rescale hg ht' x hY'a, ?_, ?_, ?_, ?_⟩
  · rw [price_rescale ht' x hY'a.2.1, price_smul hYa.2.1 ha0.le]
    have hpY := hY.price_le ht hYa.2.1
    have htr : t ^ r g ≤ t' ^ r g :=
      Real.rpow_le_rpow ht.le htt' (LTFixedRank.Exps.r_pos hg).le
    have ht'r : 0 < t' ^ r g := Real.rpow_pos_of_pos ht' _
    rw [Real.rpow_neg ht'.le, inv_mul_le_iff₀ ht'r]
    calc a ^ p g * price g Y ≤ 3 / 2 * (2 * t ^ r g) :=
          mul_le_mul hqp hpY (price_nonneg hYa.2.1) (by norm_num)
      _ ≤ t' ^ r g * 3 := by linarith
  · rw [mass_rescale ht' x _, mass_smul]
    have hm := hX.abs_mass_sub_le
    rw [mass_rescale ht c Y] at hm
    have hm0 : 0 ≤ mass Y := mass_nonneg hYa.2.1
    have hpi : 0 < 4 * Real.pi * g := by positivity
    rw [abs_le] at hm ⊢
    obtain ⟨hm1, hm2⟩ := hm
    have hb1 : a * (1 + ν) ≤ 1 + 2 * ν := by
      rw [ha, inv_mul_le_iff₀ hq1]
      nlinarith
    have hM1 : mass Y ≤ a * mass Y := le_mul_of_one_le_left hm0 ha1
    have hM2 : a * mass Y ≤ a * ((1 + ν) * (4 * Real.pi * g)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have hM3 : a * ((1 + ν) * (4 * Real.pi * g)) ≤ (1 + 2 * ν) * (4 * Real.pi * g) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb1 hpi.le
    constructor <;> nlinarith
  · intro y hy
    rw [Function.mem_support] at hy
    have hy' : Y (x + t'⁻¹ • y) ≠ 0 := by
      intro h0
      apply hy
      simp only [rescale, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
    have h1 := dist_le_of_isTemplateAt ht hY hy'
    have h2 := dist_le_of_isTemplateAt ht hY hx
    have h3 : ‖t'⁻¹ • y‖ ≤ 2 * Real.exp (-b / g) / t := by
      calc ‖t'⁻¹ • y‖ = dist (x + t'⁻¹ • y) x := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ dist (x + t'⁻¹ • y) c + dist x c := dist_triangle_right _ _ _
        _ ≤ Real.exp (-b / g) / t + Real.exp (-b / g) / t := add_le_add h1 h2
        _ = 2 * Real.exp (-b / g) / t := by ring
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht'.le), inv_mul_le_iff₀ ht'] at h3
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ ≤ t' * (2 * Real.exp (-b / g) / t) := h3
      _ ≤ t * Real.exp 1 * (2 * Real.exp (-b / g) / t) := by gcongr
      _ = 2 * Real.exp 1 * Real.exp (-b / g) := by field_simp
      _ ≤ Real.exp (-(b / 2) / g) := hrad
  · intro k hk
    have hk' : 0 < t' * k := mul_pos ht' hk
    rw [neutralNorm_rescale hg hY'a.isPot ht' x hk, neutralNorm_smul hg hYa.isPot ha0.le hk']
    have hk'' : 0 < t' * k / t := by positivity
    have h1 := hX.neutralNorm_le _ hk''
    rw [neutralNorm_rescale hg hYa.isPot ht c hk'', show t * (t' * k / t) = t' * k by
      field_simp] at h1
    have h0 : 0 ≤ neutralNorm Y (t' * k) := norm_nonneg _
    calc a * neutralNorm Y (t' * k) ≤ 2 * ν := by nlinarith

/-- The packing condition passes to the strengthened templates, with `A/2` and `2J/g`. -/
theorem pack_smul {ι : Type*} {t t' : ι → ℝ} {Y : ι → Plane → ℝ} {a s : ℝ}
    (hP : LTSmallExp.Local.Packed g t Y) (ht : ∀ i, 0 < t i) (htt' : ∀ i, t i ≤ t' i)
    (ht's : ∀ i, t' i ≤ t i * Real.exp s) (hJ : 2 * s ≤ Scales.J g / g)
    (hA : 0 ≤ Scales.A g) :
    ∀ i j, i ≠ j → ∀ y y', (a • Y i) y ≠ 0 → (a • Y j) y' ≠ 0 →
      Scales.A g / 2 ≤ max (t' i) (t' j) * dist y y' ∧
        (2 * Scales.J g / g ≤ |Real.log (t' i / t' j)| →
          Scales.A g / 2 ≤ min (t' i) (t' j) * dist y y') := by
  intro i j hij y y' hy hy'
  have hYy : Y i y ≠ 0 := fun h => hy (by simp [h])
  have hYy' : Y j y' ≠ 0 := fun h => hy' (by simp [h])
  obtain ⟨h1, h2⟩ := hP i j hij y y' hYy hYy'
  have hd : 0 ≤ dist y y' := dist_nonneg
  have hlog : ∀ k, 0 ≤ Real.log (t' k / t k) ∧ Real.log (t' k / t k) ≤ s := by
    intro k
    have hk := ht k
    constructor
    · exact Real.log_nonneg ((one_le_div hk).2 (htt' k))
    · have : t' k / t k ≤ Real.exp s := by rw [div_le_iff₀ hk]; linarith [ht's k]
      calc Real.log (t' k / t k) ≤ Real.log (Real.exp s) :=
            Real.log_le_log (div_pos (hk.trans_le (htt' k)) hk) this
        _ = s := Real.log_exp s
  constructor
  · calc Scales.A g / 2 ≤ Scales.A g := by linarith
      _ ≤ max (t i) (t j) * dist y y' := h1
      _ ≤ max (t' i) (t' j) * dist y y' :=
          mul_le_mul_of_nonneg_right (max_le_max (htt' i) (htt' j)) hd
  · intro hs
    have hti := ht i
    have htj := ht j
    have ht'i : 0 < t' i := hti.trans_le (htt' i)
    have ht'j : 0 < t' j := htj.trans_le (htt' j)
    have e : Real.log (t' i / t' j) =
        Real.log (t' i / t i) + Real.log (t i / t j) - Real.log (t' j / t j) := by
      rw [Real.log_div ht'i.ne' ht'j.ne', Real.log_div ht'i.ne' hti.ne',
        Real.log_div hti.ne' htj.ne', Real.log_div ht'j.ne' htj.ne']
      ring
    have hge : Scales.J g / g ≤ |Real.log (t i / t j)| := by
      rw [e] at hs
      obtain ⟨hi0, his⟩ := hlog i
      obtain ⟨hj0, hjs⟩ := hlog j
      have := abs_sub (Real.log (t' i / t i) + Real.log (t i / t j)) (Real.log (t' j / t j))
      have := abs_add_le (Real.log (t' i / t i)) (Real.log (t i / t j))
      rw [abs_of_nonneg hi0] at this
      have : |Real.log (t' j / t j)| ≤ s := by rw [abs_of_nonneg hj0]; exact hjs
      have e2 : 2 * Scales.J g / g = 2 * (Scales.J g / g) := by ring
      linarith
    calc Scales.A g / 2 ≤ Scales.A g := by linarith
      _ ≤ min (t i) (t j) * dist y y' := h2 hge
      _ ≤ min (t' i) (t' j) * dist y y' :=
          mul_le_mul_of_nonneg_right (min_le_min (htt' i) (htt' j)) hd

end LTSmallExp.Selection.Extract
