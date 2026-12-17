import LTFixedRank.Bessel.K0
import LTFixedRank.Analysis.Young

/-!
# The truncated-weight bootstrap for screened fields

Abstract form of the last step of `(retainF)` (paper, Section 4.2). Let `F` satisfy the screened
inequality `|F(x)| ≤ ∫_Ω G_u(x - y) V(y) |F(y)| dy` on `Ω`, be bounded by `B₀` there, and let
`V = Σ_l Y_l + Z` on `Ω` with source pieces `Y_l` supported in `B(X_l, r_l)`, `u r_l ≤ 1`, whose
weighted rows `∫ e^{u|x-y|/4} G_u(x - y) Y_l(y) dy` are at most `B₁`, and a remainder `Z` with
weighted row at most `1/2`. Then `|F(x)| ≤ 4 #l B₀ B₁ Σ_l e^{-u|x - X_l|/4}` on `Ω`.

Proof: with `Σ(x) = Σ_l e^{-u|x - X_l|/4}` and the weight `w_M = min(M, Σ⁻¹)`,
`w_M(x) ≤ e^{u|x-y|/4} w_M(y)`, `w_M ≤ 2` on the sources, and the supremum `s_M` of `w_M |F|` over
the good points of `Ω` satisfies `s_M ≤ 2 #l B₀ B₁ + s_M/2`.
-/

open MeasureTheory Filter Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Bootstrap

variable {ι : Type*} [Fintype ι]

/-- `Σ(x) = Σ_l e^{-u|x - X_l|/4}`. -/
def expSum (u : ℝ) (X : ι → Plane) (x : Plane) : ℝ := ∑ l, Real.exp (-(u * ‖x - X l‖ / 4))

theorem expSum_pos [Nonempty ι] (u : ℝ) (X : ι → Plane) (x : Plane) : 0 < expSum u X x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem expSum_ge {u : ℝ} (hu : 0 ≤ u) (X : ι → Plane) (x y : Plane) :
    Real.exp (-(u * ‖x - y‖ / 4)) * expSum u X y ≤ expSum u X x := by
  rw [expSum, expSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := norm_sub_le_norm_sub_add_norm_sub x y (X l)
  nlinarith

/-- The truncated weight `min(M, Σ⁻¹)`. -/
def weight (M u : ℝ) (X : ι → Plane) (x : Plane) : ℝ := min M (expSum u X x)⁻¹

theorem weight_le_mul [Nonempty ι] {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (X : ι → Plane)
    (x y : Plane) : weight M u X x ≤ Real.exp (u * ‖x - y‖ / 4) * weight M u X y := by
  have he : 1 ≤ Real.exp (u * ‖x - y‖ / 4) := Real.one_le_exp (by positivity)
  have hx := expSum_pos u X x
  have hy := expSum_pos u X y
  have h1 : (expSum u X x)⁻¹ ≤ Real.exp (u * ‖x - y‖ / 4) * (expSum u X y)⁻¹ := by
    have := expSum_ge hu X x y
    rw [Real.exp_neg] at this
    rw [← div_eq_mul_inv, inv_le_comm₀ hx (by positivity), inv_div]
    calc expSum u X y / Real.exp (u * ‖x - y‖ / 4) =
          (Real.exp (u * ‖x - y‖ / 4))⁻¹ * expSum u X y := by ring
      _ ≤ _ := this
  unfold weight
  rcases le_total M (expSum u X y)⁻¹ with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left hM he)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans h1

theorem weight_le_two [Nonempty ι] {M u : ℝ} (X : ι → Plane) {y : Plane} {l : ι} {r : ℝ}
    (hr : u * r ≤ 1) (hy : ‖y - X l‖ ≤ r) (hu : 0 ≤ u) : weight M u X y ≤ 2 := by
  have hpos := expSum_pos u X y
  have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ expSum u X y := by
    calc Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-(u * ‖y - X l‖ / 4)) := by
          apply Real.exp_le_exp.2
          have : u * ‖y - X l‖ ≤ u * r := mul_le_mul_of_nonneg_left hy hu
          linarith
      _ ≤ expSum u X y := Finset.single_le_sum (f := fun l => Real.exp (-(u * ‖y - X l‖ / 4)))
          (fun l _ => (Real.exp_pos _).le) (Finset.mem_univ l)
  have h2 : (expSum u X y)⁻¹ ≤ Real.exp (1 / 4) := by
    rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]; exact h1
  have h3 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  exact (min_le_right _ _).trans (h2.trans h3)

/-- The weighted row integrand `e^{u|x-y|/4} G_u(x - y) Y(y)`. -/
def rowInt (u : ℝ) (Y : Plane → ℝ) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Y y)

theorem measurable_rowInt {u : ℝ} {Y : Plane → ℝ} (hY : Measurable Y) (x : Plane) :
    Measurable (rowInt u Y x) := by
  unfold rowInt
  have h1 : Measurable fun y : Plane => freeKernel u (x - y) :=
    (measurable_freeKernel u).comp (measurable_const.sub measurable_id)
  refine Measurable.ennreal_ofReal ?_
  fun_prop

/-- **Truncated-weight bootstrap**, remaining rows at most `β < 1`. -/
theorem bootstrap_lt [Nonempty ι] {Ω : Set Plane} (hΩ : MeasurableSet Ω) {F V Z : Plane → ℝ} {Y : ι → Plane → ℝ}
    {u B₀ B₁ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (X : ι → Plane) (r : ι → ℝ) (hu : 0 < u) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hZm : Measurable Z) (hYm : ∀ l, Measurable (Y l))
    (hY0 : ∀ l y, 0 ≤ Y l y) (hZ0 : ∀ y, 0 ≤ Z y) (hV0 : ∀ y, 0 ≤ V y)
    (hdec : ∀ y ∈ Ω, V y ≤ ∑ l, Y l y + Z y)
    (hYsupp : ∀ l y, Y l y ≠ 0 → ‖y - X l‖ ≤ r l) (hr : ∀ l, u * r l ≤ 1)
    (hrowY : ∀ l x, ∫⁻ y, rowInt u (Y l) x y ≤ ENNReal.ofReal B₁)
    (hrowZ : ∀ x, ∫⁻ y in Ω, rowInt u Z x y ≤ ENNReal.ofReal β)
    (hgood : ∀ᵐ x, x ∈ Ω → |F x| ≤ B₀ ∧
      ENNReal.ofReal |F x| ≤ ∫⁻ y in Ω, ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|)) :
    ∀ᵐ x, x ∈ Ω → |F x| ≤ 2 / (1 - β) * Fintype.card ι * B₀ * B₁ * expSum u X x := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set P : Plane → Prop := fun x => x ∈ Ω ∧ |F x| ≤ B₀ ∧
    ENNReal.ofReal |F x| ≤ ∫⁻ y in Ω, ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|)
  have hP : ∀ᵐ x, x ∈ Ω → P x := by
    filter_upwards [hgood] with x hx hxΩ using ⟨hxΩ, hx hxΩ⟩
  by_cases hne : ∃ x, P x
  swap
  · filter_upwards [hP] with x hx hxΩ
    exact absurd ⟨x, hx hxΩ⟩ hne
  obtain ⟨x₀, hx₀⟩ := hne
  have hPΩ : ∀ᵐ y ∂(volume.restrict Ω), P y := by
    rw [ae_restrict_iff' hΩ]; exact hP
  set S : ℝ → Set ℝ := fun M => {t | ∃ x, P x ∧ t = weight M u X x * |F x|}
  have hw0 : ∀ M, 0 ≤ M → ∀ x, 0 ≤ weight M u X x := fun M hM x =>
    le_min hM (inv_nonneg.2 (expSum_pos u X x).le)
  have hSbdd : ∀ M, 0 ≤ M → BddAbove (S M) := fun M hM => ⟨M * B₀, by
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul (min_le_left _ _) hx.2.1 (abs_nonneg _) hM⟩
  have hle_s : ∀ M, 0 ≤ M → ∀ x, P x → weight M u X x * |F x| ≤ sSup (S M) :=
    fun M hM x hx => le_csSup (hSbdd M hM) ⟨x, hx, rfl⟩
  have hs0 : ∀ M, 0 ≤ M → 0 ≤ sSup (S M) := fun M hM =>
    (mul_nonneg (hw0 M hM x₀) (abs_nonneg _)).trans (hle_s M hM x₀ hx₀)
  -- the key estimate
  have hkey : ∀ M, 0 ≤ M → ∀ x, P x →
      weight M u X x * |F x| ≤ n * (2 * B₀ * B₁) + β * sSup (S M) := by
    intro M hM x hx
    set s := sSup (S M)
    have hpt : ∀ᵐ y ∂(volume.restrict Ω),
        ENNReal.ofReal (weight M u X x) * ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|) ≤
          (∑ l, ENNReal.ofReal (2 * B₀) * rowInt u (Y l) x y) +
            ENNReal.ofReal s * rowInt u Z x y := by
      filter_upwards [hPΩ] with y hy
      have hG := freeKernel_nonneg u (x - y)
      have hwy := weight_le_mul (hM) hu.le X x y (M := M)
      have hE := Real.exp_pos (u * ‖x - y‖ / 4)
      have hwy0 := hw0 M hM y
      -- real inequality
      have hreal : weight M u X x * (freeKernel u (x - y) * V y * |F y|) ≤
          (∑ l, 2 * B₀ * (Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Y l y)) +
            s * (Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Z y) := by
        have h1 : weight M u X x * (freeKernel u (x - y) * V y * |F y|) ≤
            Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) *
              (∑ l, Y l y + Z y) * (weight M u X y * |F y|) := by
          have hV := hdec y hy.1
          calc weight M u X x * (freeKernel u (x - y) * V y * |F y|)
              ≤ (Real.exp (u * ‖x - y‖ / 4) * weight M u X y) *
                  (freeKernel u (x - y) * V y * |F y|) :=
                mul_le_mul_of_nonneg_right hwy (by have := hV0 y; positivity)
            _ = Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * V y *
                  (weight M u X y * |F y|) := by ring
            _ ≤ _ := by gcongr
        refine h1.trans ?_
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        have hZt : Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Z y *
            (weight M u X y * |F y|) ≤ s * (Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Z y) := by
          rw [mul_comm s]
          exact mul_le_mul_of_nonneg_left (hle_s M hM y hy) (by have := hZ0 y; positivity)
        refine add_le_add (Finset.sum_le_sum fun l _ => ?_) hZt
        by_cases hYl : Y l y = 0
        · simp [hYl]
        · have hw2 := weight_le_two (M := M) X (hr l) (hYsupp l y hYl) hu.le
          have hwF : weight M u X y * |F y| ≤ 2 * B₀ :=
            mul_le_mul hw2 hy.2.1 (abs_nonneg _) zero_le_two
          calc Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Y l y *
                (weight M u X y * |F y|)
              ≤ Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) * Y l y * (2 * B₀) :=
                mul_le_mul_of_nonneg_left hwF (by have := hY0 l y; positivity)
            _ = _ := by ring
      rw [← ENNReal.ofReal_mul (hw0 M hM x)]
      refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun l _ => by have := hY0 l y; positivity)
        (by have := hZ0 y; have := hs0 M hM; positivity), ENNReal.ofReal_sum_of_nonneg
        (fun l _ => by have := hY0 l y; positivity)]
      simp only [rowInt]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
      · rw [ENNReal.ofReal_mul (hs0 M hM)]
    have hint : ENNReal.ofReal (weight M u X x * |F x|) ≤
        ENNReal.ofReal (n * (2 * B₀ * B₁) + β * s) := by
      rw [ENNReal.ofReal_mul (hw0 M hM x)]
      calc ENNReal.ofReal (weight M u X x) * ENNReal.ofReal |F x|
          ≤ ENNReal.ofReal (weight M u X x) *
              ∫⁻ y in Ω, ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|) := by
            gcongr; exact hx.2.2
        _ = ∫⁻ y in Ω, ENNReal.ofReal (weight M u X x) *
              ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ y in Ω, ((∑ l, ENNReal.ofReal (2 * B₀) * rowInt u (Y l) x y) +
              ENNReal.ofReal s * rowInt u Z x y) := lintegral_mono_ae hpt
        _ = (∑ l, ENNReal.ofReal (2 * B₀) * ∫⁻ y in Ω, rowInt u (Y l) x y) +
              ENNReal.ofReal s * ∫⁻ y in Ω, rowInt u Z x y := by
            rw [lintegral_add_left (Finset.measurable_sum _ fun l _ =>
              (measurable_rowInt (hYm l) x).const_mul _), lintegral_finsetSum _ fun l _ =>
              (measurable_rowInt (hYm l) x).const_mul _, lintegral_const_mul' _ _
              ENNReal.ofReal_ne_top]
            congr 1
            exact Finset.sum_congr rfl fun l _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ (∑ _l : ι, ENNReal.ofReal (2 * B₀) * ENNReal.ofReal B₁) +
              ENNReal.ofReal s * ENNReal.ofReal β := by
            gcongr with l
            · exact (setLIntegral_le_lintegral _ _).trans (hrowY l x)
            · exact hrowZ x
        _ = ENNReal.ofReal (n * (2 * B₀ * B₁) + β * s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (hs0 M hM), ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_add (by positivity) (by
                have := hs0 M hM; positivity)]
            congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by have := hs0 M hM; positivity)).1 hint
  have hsup : ∀ M, 0 ≤ M → sSup (S M) ≤ 2 / (1 - β) * n * B₀ * B₁ := by
    intro M hM
    have : sSup (S M) ≤ n * (2 * B₀ * B₁) + β * sSup (S M) :=
      csSup_le ⟨_, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hkey M hM x hx)
    have h1 : 0 < 1 - β := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1]
    nlinarith
  filter_upwards [hP] with x hx hxΩ
  have hPx := hx hxΩ
  have hpos := expSum_pos u X x
  set M := (expSum u X x)⁻¹
  have hM : 0 ≤ M := inv_nonneg.2 hpos.le
  have hwx : weight M u X x = M := min_self _
  have h := (hle_s M hM x hPx).trans (hsup M hM)
  rw [hwx] at h
  calc |F x| = expSum u X x * (M * |F x|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ expSum u X x * (2 / (1 - β) * n * B₀ * B₁) := mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := by ring

/-- **Truncated-weight bootstrap.** -/
theorem bootstrap [Nonempty ι] {Ω : Set Plane} (hΩ : MeasurableSet Ω) {F V Z : Plane → ℝ} {Y : ι → Plane → ℝ}
    {u B₀ B₁ : ℝ} (X : ι → Plane) (r : ι → ℝ) (hu : 0 < u) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hZm : Measurable Z) (hYm : ∀ l, Measurable (Y l))
    (hY0 : ∀ l y, 0 ≤ Y l y) (hZ0 : ∀ y, 0 ≤ Z y) (hV0 : ∀ y, 0 ≤ V y)
    (hdec : ∀ y ∈ Ω, V y ≤ ∑ l, Y l y + Z y)
    (hYsupp : ∀ l y, Y l y ≠ 0 → ‖y - X l‖ ≤ r l) (hr : ∀ l, u * r l ≤ 1)
    (hrowY : ∀ l x, ∫⁻ y, rowInt u (Y l) x y ≤ ENNReal.ofReal B₁)
    (hrowZ : ∀ x, ∫⁻ y in Ω, rowInt u Z x y ≤ ENNReal.ofReal (1 / 2))
    (hgood : ∀ᵐ x, x ∈ Ω → |F x| ≤ B₀ ∧
      ENNReal.ofReal |F x| ≤ ∫⁻ y in Ω, ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|)) :
    ∀ᵐ x, x ∈ Ω → |F x| ≤ 4 * Fintype.card ι * B₀ * B₁ * expSum u X x := by
  have h := bootstrap_lt hΩ (by norm_num) (by norm_num) X r hu hB₀ hB₁ hZm hYm hY0 hZ0 hV0 hdec
    hYsupp hr hrowY hrowZ hgood
  norm_num at h
  exact h

end Bootstrap

end LTFixedRank
