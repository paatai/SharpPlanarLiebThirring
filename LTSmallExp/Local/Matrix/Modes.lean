import LTSmallExp.Local.Matrix.Sector
import LTSmallExp.Local.Matrix.Modes.Decay
import LTSmallExp.Local.Matrix.Modes.Circle
import LTSmallExp.Local.Matrix.Modes.Gram
import LTSmallExp.Foundations.Schatten

/-!
# Angular modes and the coupling across an empty annulus (paper, Section 4, lines 683–694)

* `modeCoeff u c l ρ`: the `l`-th angular Fourier coefficient of `u` on the circle of radius `ρ`
  about `c`.
* `norm_modeCoeff_le` (**mode decay**, lines 690–692): if `Δu = k²u` on a disc about `c` with
  `Re k² ≥ 0`, then `|u_l(ρ)| ≤ (ρ/ρ₀)^{|l|} |u_l(ρ₀)|` for `ρ ≤ ρ₀` inside the disc. Proof: the
  coefficient solves `(ρu_l')' = (l²/ρ + k²ρ) u_l`, so
  `F = ρ(|u_l|²)' - 2|l| |u_l|²` has `F' = 2ρ |u_l' - |l| u_l/ρ|² + 2ρ Re(k²) |u_l|² ≥ 0` and
  `F(0+) = 0` (`u_l(0) = 0` for `l ≠ 0`); hence `|u_l|²/ρ^{2|l|}` is nondecreasing.
* `singularValue_coupling_le` (**(sv)**, lines 683–694): for points `x_i` in the disc of radius
  `R₁` about `c` and points `y_j` outside the disc of radius `R₂ > R₁` (each family
  `csep`-separated), `k` in the sector `|Im k| ≤ Re k` with `|k| ≤ 4`, the coupling matrix
  `K = (K₀(k|x_i - y_j|))` has
  `s_{2m+1}(K) ≤ C (1 + R₂)/((Re k)³ (R₂ - R₁)) e^{-m(R₂ - R₁)/(3R₂)}`.
  Proof: for coefficients `v`, the field `u = Σ_j v_j K₀(k|· - y_j|)` has
  `‖u‖₂² ≤ C (Re k)^{-4} ‖v‖²` (`Modes.integral_norm_extField_sq_le`: domination by
  `K₀(Re k |·|)`, the convolution identity for the Gram entries, and Schur's test with packing).
  On the subspace of `v` for which the modes `|l| ≤ m` of `u` vanish on the circle of radius `R₁`
  (codimension `≤ 2m + 1`) they vanish at every inner point, by mode decay (radial uniqueness).
  The modes `|l| > m` at an inner point are bounded by Cauchy–Schwarz and mode decay from any
  circle of radius `ρ ∈ ((R₁ + R₂)/2, (R₁ + 3R₂)/4]` (`norm_sq_le_of_modeCoeff_eq_zero`);
  averaging over `ρ` in polar coordinates (`Modes.lintegral_annulus_le`) and summing over the
  inner points (packing) bounds `‖Kv‖`, and the min–max principle (`singularValue_le`) concludes.
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate Laplacian Real

noncomputable section

namespace LTSmallExp.Local

universe u

open LTFixedRank (besselK0 besselK0C)
open LTSmallExp.Trace (circlePt)

/-- The `l`-th angular Fourier coefficient of `u` on the circle of radius `ρ` about `c`:
`(2π)⁻¹ ∫₀^{2π} u(c + ρe(θ)) e^{-ilθ} dθ`. -/
def modeCoeff (u : Plane → ℂ) (c : Plane) (l : ℤ) (ρ : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * π), u (c + ρ • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))

/-- **Mode decay** (paper, lines 690–692): if `Δu = k²u` on the disc `B(c, R)` with
`Re k² ≥ 0`, then `|u_l(ρ)| ρ₀^{|l|} ≤ ρ^{|l|} |u_l(ρ₀)|` for `0 ≤ ρ ≤ ρ₀ < R`. -/
theorem norm_modeCoeff_le {u : Plane → ℂ} {c : Plane} {R : ℝ} {k : ℂ} (hk : 0 ≤ (k ^ 2).re)
    (hu : ContDiffOn ℝ 2 u (Metric.ball c R))
    (hΔ : ∀ p ∈ Metric.ball c R, Δ u p = k ^ 2 * u p) (l : ℤ) {ρ ρ₀ : ℝ} (hρ : 0 ≤ ρ)
    (hρρ₀ : ρ ≤ ρ₀) (hρ₀ : ρ₀ < R) :
    ‖modeCoeff u c l ρ‖ * ρ₀ ^ l.natAbs ≤ ρ ^ l.natAbs * ‖modeCoeff u c l ρ₀‖ := by
  have hR' : (ρ₀ + R) / 2 < R := by linarith
  have hρ₀R' : ρ₀ < (ρ₀ + R) / 2 := by linarith
  have hD := fun r (hr : r ∈ Ioo (-((ρ₀ + R) / 2)) ((ρ₀ + R) / 2)) =>
    Modes.hasDerivAt_mode_integrals (l := l) hu hR' hr
  refine Modes.norm_mul_pow_le_of_radial_ode (f := modeCoeff u c l) (R := (ρ₀ + R) / 2)
    (n := l.natAbs) (κ := k ^ 2)
    (f₁ := fun r => ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      fderiv ℝ u (c + r • circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)))
    (f₂ := fun r => ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      fderiv ℝ (fderiv ℝ u) (c + r • circlePt θ) (circlePt θ) (circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * I)))
    hk (fun r hr => (hD r hr).1.const_mul _) (fun r hr => (hD r hr).2.const_mul _) ?_ ?_
    hρ hρρ₀ hρ₀R'
  · intro r hr
    have hmem : ∀ θ, c + r • circlePt θ ∈ Metric.ball c R := by
      intro θ
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        LTSmallExp.Trace.norm_circlePt, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
      linarith [hr.2]
    have h := Modes.mode_radial_identity Metric.isOpen_ball hu hΔ hmem l
    have hn : ((l.natAbs : ℕ) : ℂ) ^ 2 = (l : ℂ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    simp only [modeCoeff]
    rw [hn]
    linear_combination ((2 * π : ℝ) : ℂ)⁻¹ * h
  · rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have h0 : modeCoeff u c l 0 = 0 := by
        simp only [modeCoeff, zero_smul, add_zero]
        rw [intervalIntegral.integral_const_mul, Modes.integral_modeWeight_eq_zero hl, mul_zero,
          mul_zero]
      rw [h0, mul_zero]

/-- `modeCoeff` is linear over finite sums with constant coefficients. -/
theorem modeCoeff_sum {κ : Type*} [Fintype κ] (f : κ → Plane → ℂ) (v : κ → ℂ) (c : Plane)
    {ρ : ℝ} (hf : ∀ j, Continuous fun θ => f j (c + ρ • circlePt θ)) (l : ℤ) :
    modeCoeff (fun p => ∑ j, f j p * v j) c l ρ = ∑ j, modeCoeff (f j) c l ρ * v j := by
  have hE : Continuous fun θ : ℝ => Complex.exp (-((l : ℂ) * θ * I)) := by fun_prop
  have hint : ∀ j ∈ (Finset.univ : Finset κ), IntervalIntegrable
      (fun θ => f j (c + ρ • circlePt θ) * v j * Complex.exp (-((l : ℂ) * θ * I))) volume 0
        (2 * π) :=
    fun j _ => (((hf j).mul continuous_const).mul hE).intervalIntegrable _ _
  simp only [modeCoeff, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∫ θ in (0 : ℝ)..(2 * π),
      f j (c + ρ • circlePt θ) * v j * Complex.exp (-((l : ℂ) * θ * I)) =
      (∫ θ in (0 : ℝ)..(2 * π), f j (c + ρ • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) *
        v j := by
    rw [← intervalIntegral.integral_mul_const]
    congr 1
    funext θ
    ring
  rw [h]
  ring

/-- The Laplacian of a finite sum `Σ_j f_j v_j` of functions `C²` at `p`. -/
theorem laplacian_sum_mul {κ : Type*} [Fintype κ] {f : κ → Plane → ℂ} (v : κ → ℂ) {p : Plane}
    (hf : ∀ j, ContDiffAt ℝ 2 (f j) p) :
    Δ (fun q => ∑ j, f j q * v j) p = ∑ j, Δ (f j) p * v j := by
  classical
  have key : ∀ s : Finset κ,
      Δ (fun q => ∑ j ∈ s, f j q * v j) p = ∑ j ∈ s, Δ (f j) p * v j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : ContDiffAt ℝ 2 (fun q => f a q * v a) p := (hf a).mul contDiffAt_const
      have h2 : ContDiffAt ℝ 2 (fun q => ∑ j ∈ s, f j q * v j) p :=
        ContDiffAt.sum fun j _ => (hf j).mul contDiffAt_const
      simp only [Finset.sum_insert ha]
      rw [show (fun q => f a q * v a + ∑ j ∈ s, f j q * v j) =
          (fun q => f a q * v a) + fun q => ∑ j ∈ s, f j q * v j from rfl,
        h1.laplacian_add h2, ih]
      congr 1
      rw [show (fun q => f a q * v a) = v a • f a from funext fun q => by
          simp [mul_comm], InnerProductSpace.laplacian_smul _ (hf a), smul_eq_mul, mul_comm]
  exact key Finset.univ

/-- **The high modes at inner points**: if `Δu = k²u` on `B(c, R)` with `Re k² ≥ 0` and the modes
`|l| < m` of `u` vanish on the circle of radius `R₁`, then for `|x - c| ≤ R₁ < ρ < R`,
`|u(x)|² ≤ 2 q^{2m}/(1 - q²) · (2π)⁻¹ ∫₀^{2π} |u(c + ρe(θ))|² dθ` with `q = R₁/ρ`.
Proof: Fourier inversion on the circle through `x`, mode decay for each coefficient, Cauchy–Schwarz
and Parseval on the circle of radius `ρ`. -/
theorem norm_sq_le_of_modeCoeff_eq_zero {u : Plane → ℂ} {c : Plane} {R R₁ ρ : ℝ} {k : ℂ}
    (hk : 0 ≤ (k ^ 2).re) (hu : ContDiffOn ℝ 2 u (Metric.ball c R))
    (hΔ : ∀ p ∈ Metric.ball c R, Δ u p = k ^ 2 * u p) {m : ℕ}
    (hm : ∀ l : ℤ, l.natAbs < m → modeCoeff u c l R₁ = 0) (hR₁ : 0 < R₁) (hR₁ρ : R₁ < ρ)
    (hρR : ρ < R) {x : Plane} (hx : ‖x - c‖ ≤ R₁) :
    ‖u x‖ ^ 2 ≤ 2 * ((R₁ / ρ) ^ 2) ^ m / (1 - (R₁ / ρ) ^ 2) *
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2) := by
  obtain ⟨θ₀, hθ₀⟩ := Modes.exists_eq_smul_circlePt (x - c)
  set ρx := ‖x - c‖ with hρx
  have hρx0 : 0 ≤ ρx := norm_nonneg _
  have hxeq : x = c + ρx • circlePt θ₀ := by
    rw [← hθ₀]
    abel
  have hρ0 : 0 < ρ := hR₁.trans hR₁ρ
  set q := R₁ / ρ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hρ0).2 hR₁ρ
  have hcirc : ∀ r, |r| < R → Continuous fun θ => u (c + r • circlePt θ) := by
    intro r hr
    refine hu.continuousOn.comp_continuous
      (continuous_const.add (LTSmallExp.Trace.continuous_circlePt.const_smul r)) fun θ => ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      LTSmallExp.Trace.norm_circlePt, mul_one, Real.norm_eq_abs]
    exact hr
  have hper : ∀ r : ℝ, Function.Periodic (fun θ => u (c + r • circlePt θ)) (2 * π) :=
    fun r θ => by simp only [Trace.DiscMean.circlePt_add_two_pi]
  have hρxR : |ρx| < R := by
    rw [abs_of_nonneg hρx0]
    linarith
  have hρR' : |ρ| < R := by
    rw [abs_of_pos hρ0]
    exact hρR
  set b : ℤ → ℝ := fun l => ‖modeCoeff u c l ρ‖ with hb
  set f : ℤ → ℝ := fun l => if m ≤ l.natAbs then q ^ l.natAbs else 0 with hf
  have hf0 : ∀ l, 0 ≤ f l := fun l => by
    simp only [hf]
    split_ifs <;> positivity
  have hab : ∀ l, ‖modeCoeff u c l ρx‖ ≤ f l * b l := by
    intro l
    by_cases hl : m ≤ l.natAbs
    · have h := norm_modeCoeff_le hk hu hΔ l hρx0 (hx.trans hR₁ρ.le) hρR
      have hρn : 0 < ρ ^ l.natAbs := pow_pos hρ0 _
      simp only [hf, hl, ↓reduceIte]
      calc ‖modeCoeff u c l ρx‖ ≤ ρx ^ l.natAbs * b l / ρ ^ l.natAbs := (le_div_iff₀ hρn).2 h
        _ = (ρx / ρ) ^ l.natAbs * b l := by
          rw [div_pow]
          ring
        _ ≤ q ^ l.natAbs * b l := by
          gcongr
          exact div_le_div_of_nonneg_right hx hρ0.le
    · have h := norm_modeCoeff_le hk hu hΔ l hρx0 hx (hR₁ρ.trans hρR)
      rw [hm l (by omega), norm_zero, mul_zero] at h
      have hpos : 0 < R₁ ^ l.natAbs := pow_pos hR₁ _
      have h0 : ‖modeCoeff u c l ρx‖ = 0 :=
        le_antisymm (by nlinarith [norm_nonneg (modeCoeff u c l ρx)]) (norm_nonneg _)
      rw [h0]
      exact mul_nonneg (hf0 l) (norm_nonneg _)
  have hb2 : HasSum (fun l => b l ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2) :=
    Modes.hasSum_sq_circleCoeff (hcirc ρ hρR')
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0 hq1 two_ne_zero
  obtain ⟨hts, htle⟩ := Modes.tsum_tail_le (r := q ^ 2) (by positivity) hq2 m
  have hf2eq : (fun l => f l ^ 2) =
      fun l : ℤ => if m ≤ l.natAbs then (q ^ 2) ^ l.natAbs else 0 := by
    funext l
    simp only [hf]
    split_ifs <;> ring
  have hf2 : Summable fun l => f l ^ 2 := by
    rw [hf2eq]
    exact hts
  have hf2le : ∑' l, f l ^ 2 ≤ 2 * ((q ^ 2) ^ m / (1 - q ^ 2)) := by
    rw [hf2eq]
    exact htle
  obtain ⟨hfb, hcs⟩ := Modes.tsum_mul_sq_le hf0 (fun l => norm_nonneg _) hf2 hb2.summable
  have hsum_a : Summable fun l => ‖modeCoeff u c l ρx‖ :=
    hfb.of_nonneg_of_le (fun l => norm_nonneg _) hab
  have hinv := Modes.hasSum_circleCoeff (hcirc ρx hρxR) (hper ρx) hsum_a.of_norm θ₀
  have hexp : ∀ l : ℤ, ‖Complex.exp ((l : ℂ) * θ₀ * I)‖ = 1 := fun l => by
    rw [show (l : ℂ) * θ₀ * I = ((l * θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hs' : Summable fun l : ℤ => ‖modeCoeff u c l ρx * Complex.exp ((l : ℂ) * θ₀ * I)‖ :=
    hsum_a.congr fun l => by rw [norm_mul, hexp, mul_one]
  have hnorm : ‖u x‖ ≤ ∑' l, f l * b l := by
    have hux : u x = ∑' l : ℤ, modeCoeff u c l ρx * Complex.exp ((l : ℂ) * θ₀ * I) := by
      have h := hinv.tsum_eq
      rw [← hxeq] at h
      exact h.symm
    rw [hux]
    refine (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum (fun l => ?_) hfb)
    rw [norm_mul, hexp, mul_one]
    exact hab l
  have hM0 : 0 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _)
  calc ‖u x‖ ^ 2 ≤ (∑' l, f l * b l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑' l, f l ^ 2) * ∑' l, b l ^ 2 := hcs
    _ ≤ 2 * ((q ^ 2) ^ m / (1 - q ^ 2)) *
          ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2) := by
        rw [hb2.tsum_eq]
        exact mul_le_mul_of_nonneg_right hf2le hM0
    _ = _ := by ring

/-- **The field of exterior charges at the inner points** (the core of (sv)): for
`csep`-separated points `x_i` in the disc of radius `R₁` about `c` and `y_j` outside the disc of
radius `R₂ > R₁`, `|Im k| ≤ Re k`, `|k| ≤ 4`, if the modes `|l| < m` of
`u = Σ_j v_j K₀(k|· - y_j|)` vanish on the circle of radius `R₁`, then
`Σ_i |u(x_i)|² ≤ C ((1 + R₂)/((Re k)³ (R₂ - R₁)))² e^{-m(R₂ - R₁)/R₂} Σ_j |v_j|²`.
Proof: average the high-mode bound `norm_sq_le_of_modeCoeff_eq_zero` over the circles of radius
`ρ ∈ ((R₁ + R₂)/2, (R₁ + 3R₂)/4]` (polar coordinates), bound `‖u‖₂²` by
`Modes.integral_norm_extField_sq_le`, and count the inner points by packing. -/
theorem sum_norm_sq_coupling_le {csep : ℝ} (hcsep : 0 < csep) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι κ : Type u} [Fintype ι] [Fintype κ]
      (x : ι → Plane) (y : κ → Plane) (c : Plane) (R₁ R₂ : ℝ) (k : ℂ),
      0 < R₁ → R₁ < R₂ → (∀ i, ‖x i - c‖ ≤ R₁) → (∀ j, R₂ ≤ ‖y j - c‖) →
      (∀ i i', i ≠ i' → csep ≤ ‖x i - x i'‖) → (∀ j j', j ≠ j' → csep ≤ ‖y j - y j'‖) →
      0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 4 → ∀ (m : ℕ) (v : κ → ℂ),
      (∀ l : ℤ, l.natAbs < m →
        modeCoeff (fun p => ∑ j, besselK0C (k * ‖p - y j‖) * v j) c l R₁ = 0) →
      ∑ i, ‖∑ j, besselK0C (k * ‖x i - y j‖) * v j‖ ^ 2 ≤
        C * ((1 + R₂) / (k.re ^ 3 * (R₂ - R₁))) ^ 2 *
          Real.exp (-((m : ℝ) * (R₂ - R₁) / R₂)) * ∑ j, ‖v j‖ ^ 2 := by
  obtain ⟨CΨ, hCΨ, hΨ⟩ := Modes.integral_norm_extField_sq_le hcsep
  refine ⟨256 * (2 / csep + 1) ^ 2 * CΨ, by positivity, ?_⟩
  intro ι κ _ _ x y c R₁ R₂ k hR₁ hR₁₂ hx hy hxsep hysep hk hkim hk4 m v hm
  set a := k.re with ha_def
  have ha4 : a ≤ 4 := (Complex.re_le_norm k).trans hk4
  have hk2 : 0 ≤ (k ^ 2).re := by
    have e : (k ^ 2).re = k.re ^ 2 - k.im ^ 2 := by simp [sq, Complex.mul_re]
    rw [e, ← sq_abs k.im]
    have := abs_nonneg k.im
    nlinarith
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  set δ := R₂ - R₁ with hδ
  have hδ0 : 0 < δ := by linarith
  set A := (R₁ + R₂) / 2 with hA
  set B := (R₁ + 3 * R₂) / 4 with hB
  have hA0 : 0 < A := by positivity
  have hR₁A : R₁ < A := by linarith
  have hBR₂ : B < R₂ := by linarith
  set q₀ := R₁ / A with hq₀
  have hq₀0 : 0 ≤ q₀ := by positivity
  have hq₀1 : q₀ < 1 := (div_lt_one hA0).2 hR₁A
  have hq₀2 : q₀ ^ 2 < 1 := pow_lt_one₀ hq₀0 hq₀1 two_ne_zero
  set W := 2 * (q₀ ^ 2) ^ m / (1 - q₀ ^ 2) with hW
  have hW0 : 0 ≤ W := div_nonneg (by positivity) (by linarith)
  set E := Real.exp (-((m : ℝ) * δ / R₂)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the kernels `K₀(k|· - y_j|)`, smooth on the disc `B(c, R₂)`
  set f : κ → Plane → ℂ := fun j p => besselK0C (k * ‖p - y j‖) with hf
  have hball : ∀ j, Metric.ball c R₂ ⊆ {y j}ᶜ := fun j p hp => by
    rw [Set.mem_compl_singleton_iff]
    rintro rfl
    rw [Metric.mem_ball, dist_eq_norm] at hp
    linarith [hy j]
  have hfcd : ∀ j, ContDiffOn ℝ 2 (f j) {y j}ᶜ := fun j => contDiffOn_besselK0C_dist hk (y j)
  -- the field `u = Σ_j K₀(k|· - y_j|) v_j`
  set u : Plane → ℂ := fun p => ∑ j, f j p * v j with hu
  have hu_cd : ContDiffOn ℝ 2 u (Metric.ball c R₂) :=
    ContDiffOn.sum fun j _ => ((hfcd j).mono (hball j)).mul contDiffOn_const
  have hu_Δ : ∀ p ∈ Metric.ball c R₂, Δ u p = k ^ 2 * u p := by
    intro p hp
    have hcd : ∀ j, ContDiffAt ℝ 2 (f j) p := fun j =>
      (hfcd j).contDiffAt (isOpen_compl_singleton.mem_nhds (hball j hp))
    rw [show u = fun q => ∑ j, f j q * v j from rfl, laplacian_sum_mul v hcd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show f j = fun q => besselK0C (k * ‖q - y j‖) from rfl,
      laplacian_besselK0C_dist hk (y j) (Set.mem_compl_singleton_iff.1 (hball j hp))]
    ring
  -- the `L²` norm of `u`
  obtain ⟨hFi, hFle⟩ := hΨ y k v hysep hk ha4
  set S := ∑ j, ‖v j‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hFm : Measurable fun z => ‖u z‖ ^ 2 := (Modes.measurable_extField k y v).norm.pow_const 2
  set I := ∫ z, ‖u z‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have hIle : I ≤ CΨ / a ^ 4 * S := hFle
  -- each inner point: average the high-mode bound over the circles of radius `ρ ∈ (A, B]`
  have hpt : ∀ i, ‖u (x i)‖ ^ 2 * (A * (B - A)) ≤ W * ((2 * π)⁻¹ * I) := by
    intro i
    have hρ : ∀ ρ ∈ Set.Ioc A B, ‖u (x i)‖ ^ 2 * A ≤
        W * (2 * π)⁻¹ * (ρ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hA0.trans hρ.1
      have ht := norm_sq_le_of_modeCoeff_eq_zero hk2 hu_cd hu_Δ hm hR₁ (hR₁A.trans hρ.1)
        (hρ.2.trans_lt hBR₂) (hx i)
      have hr : (R₁ / ρ) ^ 2 ≤ q₀ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hR₁.le hA0 hρ.1.le) 2
      have hWρ : 2 * ((R₁ / ρ) ^ 2) ^ m / (1 - (R₁ / ρ) ^ 2) ≤ W :=
        div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith)
      have hM0 : 0 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2 :=
        mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _)
      calc ‖u (x i)‖ ^ 2 * A ≤ ‖u (x i)‖ ^ 2 * ρ := by
            gcongr
            exact hρ.1.le
        _ ≤ (W * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2)) * ρ := by
            gcongr
            exact ht.trans (mul_le_mul_of_nonneg_right hWρ hM0)
        _ = W * (2 * π)⁻¹ * (ρ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2) := by
            ring
    have hc0 : 0 ≤ W * (2 * π)⁻¹ := mul_nonneg hW0 (by positivity)
    have hlin := Modes.lintegral_annulus_le (F := fun z => ‖u z‖ ^ 2) hFm (fun z => sq_nonneg _)
      hFi c hA0.le (B := B)
    have h1 : ∫⁻ _ in Set.Ioc A B, ENNReal.ofReal (‖u (x i)‖ ^ 2 * A) ≤
        ENNReal.ofReal (W * (2 * π)⁻¹) * ∫⁻ ρ in Set.Ioc A B,
          ENNReal.ofReal (ρ * ∫ θ in (0 : ℝ)..(2 * π), ‖u (c + ρ • circlePt θ)‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun ρ hρ' => ?_
      rw [← ENNReal.ofReal_mul hc0]
      exact ENNReal.ofReal_le_ofReal (hρ ρ hρ')
    rw [setLIntegral_const, Real.volume_Ioc] at h1
    have h2 : ENNReal.ofReal (‖u (x i)‖ ^ 2 * A) * ENNReal.ofReal (B - A) ≤
        ENNReal.ofReal (W * (2 * π)⁻¹) * ENNReal.ofReal I :=
      h1.trans (by gcongr)
    rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hA0.le), ← ENNReal.ofReal_mul hc0] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 hI0)).1 h2
    calc ‖u (x i)‖ ^ 2 * (A * (B - A)) = ‖u (x i)‖ ^ 2 * A * (B - A) := by ring
      _ ≤ W * (2 * π)⁻¹ * I := h3
      _ = W * ((2 * π)⁻¹ * I) := by ring
  -- summing over the inner points
  have hsum : (∑ i, ‖u (x i)‖ ^ 2) * (A * (B - A)) ≤
      Fintype.card ι * (W * ((2 * π)⁻¹ * I)) := by
    rw [Finset.sum_mul]
    calc ∑ i, ‖u (x i)‖ ^ 2 * (A * (B - A)) ≤ ∑ _i : ι, W * ((2 * π)⁻¹ * I) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = Fintype.card ι * (W * ((2 * π)⁻¹ * I)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the constants
  have hcard : (Fintype.card ι : ℝ) ≤ ((2 / csep + 1) * (1 + R₂)) ^ 2 := by
    have h := Selection.card_le_of_separated Finset.univ x c hcsep
      (fun i _ => by rw [dist_eq_norm]; exact hx i)
      (fun i _ i' _ hii' => by rw [dist_eq_norm]; exact hxsep i i' hii')
    rw [Finset.card_univ] at h
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h2 : 2 * R₁ / csep ≤ 2 * R₂ / csep := div_le_div_of_nonneg_right (by linarith) hcsep.le
    have e : (2 / csep + 1) * (1 + R₂) = 2 / csep + 2 * R₂ / csep + 1 + R₂ := by ring
    have : 0 ≤ 2 / csep := by positivity
    rw [e]
    linarith
  have hq₀eq : q₀ = 1 - δ / (R₁ + R₂) := by
    rw [hq₀, hA, hδ]
    field_simp
    ring
  have hδq : δ / (2 * R₂) ≤ δ / (R₁ + R₂) :=
    div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have hq₀E : (q₀ ^ 2) ^ m ≤ E := by
    have h1 : q₀ ≤ Real.exp (-(δ / (2 * R₂))) := by
      have := Real.add_one_le_exp (-(δ / (R₁ + R₂)))
      calc q₀ = 1 - δ / (R₁ + R₂) := hq₀eq
        _ ≤ Real.exp (-(δ / (R₁ + R₂))) := by linarith
        _ ≤ Real.exp (-(δ / (2 * R₂))) := Real.exp_le_exp.2 (by linarith)
    calc (q₀ ^ 2) ^ m ≤ (Real.exp (-(δ / (2 * R₂))) ^ 2) ^ m :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hq₀0 h1 2) m
      _ = E := by
          rw [← pow_mul, ← Real.exp_nat_mul, hE]
          congr 1
          push_cast
          field_simp
  have h1q : δ / (2 * R₂) ≤ 1 - q₀ ^ 2 := by
    have : q₀ ^ 2 ≤ q₀ := by
      rw [sq]
      exact mul_le_of_le_one_left hq₀0 hq₀1.le
    linarith
  have hWb : W ≤ 4 * R₂ * E / δ := by
    calc W = 2 * (q₀ ^ 2) ^ m / (1 - q₀ ^ 2) := rfl
      _ ≤ 2 * E / (δ / (2 * R₂)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) h1q
      _ = 4 * R₂ * E / δ := by
          field_simp
          ring
  have hBA : B - A = δ / 4 := by
    rw [hA, hB, hδ]
    ring
  have hABl : R₂ * δ / 8 ≤ A * (B - A) := by
    have e : A * (B - A) = R₂ * δ / 8 + R₁ * δ / 8 := by
      rw [hBA, hA]
      ring
    rw [e]
    linarith [mul_pos hR₁ hδ0]
  have hAB0 : 0 < R₂ * δ / 8 := by positivity
  have hpi : (2 * π)⁻¹ ≤ 1 / 6 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have ha6 : CΨ / a ^ 4 ≤ 16 * CΨ / a ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h16 : a ^ 2 ≤ 16 := by
      calc a ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ hk.le ha4 2
        _ = 16 := by norm_num
    have h4 : 0 ≤ CΨ * a ^ 4 := by positivity
    calc CΨ * a ^ 6 = CΨ * a ^ 4 * a ^ 2 := by ring
      _ ≤ CΨ * a ^ 4 * 16 := mul_le_mul_of_nonneg_left h16 h4
      _ = 16 * CΨ * a ^ 4 := by ring
  have hIle' : I ≤ 16 * CΨ / a ^ 6 * S := hIle.trans (mul_le_mul_of_nonneg_right ha6 hS0)
  have hX0 : 0 ≤ (2 / csep + 1) ^ 2 * CΨ * ((1 + R₂) / (a ^ 3 * δ)) ^ 2 * E * S :=
    mul_nonneg (mul_nonneg (by positivity) hE0.le) hS0
  have h1 : ∑ i, ‖u (x i)‖ ^ 2 ≤ Fintype.card ι * (W * ((2 * π)⁻¹ * I)) / (A * (B - A)) :=
    (le_div_iff₀ (hAB0.trans_le hABl)).2 hsum
  calc ∑ i, ‖u (x i)‖ ^ 2
      ≤ Fintype.card ι * (W * ((2 * π)⁻¹ * I)) / (A * (B - A)) := h1
    _ ≤ ((2 / csep + 1) * (1 + R₂)) ^ 2 * (4 * R₂ * E / δ * (1 / 6 *
          (16 * CΨ / a ^ 6 * S))) / (R₂ * δ / 8) := by
        gcongr
    _ = 256 / 3 * ((2 / csep + 1) ^ 2 * CΨ * ((1 + R₂) / (a ^ 3 * δ)) ^ 2 * E * S) := by
        field_simp
        ring
    _ ≤ 256 * (2 / csep + 1) ^ 2 * CΨ * ((1 + R₂) / (a ^ 3 * δ)) ^ 2 * E * S := by
        linarith

/-- All singular values of the coupling across an empty annulus: in the setting of (sv),
`s_j(K) ≤ C (1 + R₂)/((Re k)³ (R₂ - R₁)) e^{-j (R₂ - R₁)/(4 R₂)}` for every `j ≥ 0`. Proof: by the
min–max principle on the subspace where the modes `|l| ≤ (j - 1)/2` of the field vanish on the
circle of radius `R₁` (codimension `≤ j`), and on the whole space for `j = 0`. -/
theorem singularValue_coupling_le_exp {csep : ℝ} (hcsep : 0 < csep) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq κ]
      (x : ι → Plane) (y : κ → Plane) (c : Plane) (R₁ R₂ : ℝ) (k : ℂ),
      0 < R₁ → R₁ < R₂ → (∀ i, ‖x i - c‖ ≤ R₁) → (∀ j, R₂ ≤ ‖y j - c‖) →
      (∀ i i', i ≠ i' → csep ≤ ‖x i - x i'‖) → (∀ j j', j ≠ j' → csep ≤ ‖y j - y j'‖) →
      0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 4 → ∀ j : ℕ,
        singularValue (Matrix.of fun i j => besselK0C (k * ‖x i - y j‖)) j ≤
          C * (1 + R₂) / (k.re ^ 3 * (R₂ - R₁)) *
            Real.exp (-((j : ℝ) * (R₂ - R₁) / (4 * R₂))) := by
  obtain ⟨C₀, hC₀, h₀⟩ := sum_norm_sq_coupling_le hcsep
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.2 hC₀, ?_⟩
  intro ι κ _ _ _ x y c R₁ R₂ k hR₁ hR₁₂ hx hy hxsep hysep hk hkim hk4 j
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  set δ := R₂ - R₁ with hδ
  have hδ0 : 0 < δ := by linarith
  set K : Matrix ι κ ℂ := Matrix.of fun i j => besselK0C (k * ‖x i - y j‖) with hK
  set E := Real.exp (-((j : ℝ) * δ / (4 * R₂))) with hE
  have hpre : 0 ≤ Real.sqrt C₀ * (1 + R₂) / (k.re ^ 3 * δ) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by positivity)
  have key : ∀ (m : ℕ) (R : Submodule ℂ (EuclideanSpace ℂ κ)),
      Fintype.card κ ≤ Module.finrank ℂ R + j →
      (∀ v ∈ R, ∀ l : ℤ, l.natAbs < m →
        modeCoeff (fun p => ∑ j', besselK0C (k * ‖p - y j'‖) * v j') c l R₁ = 0) →
      (j : ℝ) ≤ 2 * m → singularValue K j ≤ Real.sqrt C₀ * (1 + R₂) / (k.re ^ 3 * δ) * E := by
    intro m R hR hmR hjm
    refine singularValue_le _ R hR (mul_nonneg hpre (Real.exp_pos _).le) fun v hv => ?_
    have h := h₀ x y c R₁ R₂ k hR₁ hR₁₂ hx hy hxsep hysep hk hkim hk4 m (fun j' => v j')
      (hmR v hv)
    have hKv2 : ‖Matrix.toEuclideanLin K v‖ ^ 2 =
        ∑ i, ‖∑ j', besselK0C (k * ‖x i - y j'‖) * v j'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hK, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
    have hv2 : ‖v‖ ^ 2 = ∑ j', ‖v j'‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    have hexp : Real.exp (-((m : ℝ) * δ / R₂)) ≤ E ^ 2 := by
      rw [hE, sq, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e : (m : ℝ) * δ / R₂ - 2 * ((j : ℝ) * δ / (4 * R₂)) =
          (2 * m - j) * δ / (2 * R₂) := by
        field_simp
        ring
      have : 0 ≤ (2 * (m : ℝ) - j) * δ / (2 * R₂) :=
        div_nonneg (mul_nonneg (by linarith) hδ0.le) (by positivity)
      linarith
    have hfin : ‖Matrix.toEuclideanLin K v‖ ^ 2 ≤
        (Real.sqrt C₀ * (1 + R₂) / (k.re ^ 3 * δ) * E * ‖v‖) ^ 2 := by
      rw [hKv2]
      refine h.trans ?_
      have e : (Real.sqrt C₀ * (1 + R₂) / (k.re ^ 3 * δ) * E * ‖v‖) ^ 2 =
          C₀ * ((1 + R₂) / (k.re ^ 3 * δ)) ^ 2 * E ^ 2 * ‖v‖ ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hC₀.le]
        ring_nf
      rw [e, hv2]
      gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg hpre (Real.exp_pos _).le) (norm_nonneg _)) two_ne_zero).1 hfin
  rcases Nat.eq_zero_or_pos j with hj0 | hj
  · refine key 0 ⊤ (by simp [finrank_euclideanSpace]) (fun v _ l hl => absurd hl (by omega)) ?_
    simp [hj0]
  -- the modes `|l| ≤ m` on the circle of radius `R₁`: a map of rank `≤ 2m + 1 ≤ j`
  set m := (j - 1) / 2 with hm
  have hball : ∀ j', Metric.ball c R₂ ⊆ {y j'}ᶜ := fun j' p hp => by
    rw [Set.mem_compl_singleton_iff]
    rintro rfl
    rw [Metric.mem_ball, dist_eq_norm] at hp
    linarith [hy j']
  have hfcirc : ∀ j', Continuous fun θ => besselK0C (k * ‖c + R₁ • circlePt θ - y j'‖) := by
    intro j'
    refine (contDiffOn_besselK0C_dist hk (y j')).continuousOn.comp_continuous
      (continuous_const.add (LTSmallExp.Trace.continuous_circlePt.const_smul R₁))
      fun θ => hball j' ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      LTSmallExp.Trace.norm_circlePt, mul_one, Real.norm_eq_abs, abs_of_pos hR₁]
    exact hR₁₂
  let L := {l : ℤ // l ∈ Finset.Icc (-(m : ℤ)) m}
  let β : Matrix L κ ℂ :=
    Matrix.of fun l j' => modeCoeff (fun p => besselK0C (k * ‖p - y j'‖)) c l.1 R₁
  let Φ := Matrix.toEuclideanLin β
  have hcardL : Fintype.card L = 2 * m + 1 := by
    rw [Fintype.card_coe, Int.card_Icc,
      show (m : ℤ) + 1 - -(m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hR : Fintype.card κ ≤ Module.finrank ℂ (LinearMap.ker Φ) + j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Submodule.finrank_le (LinearMap.range Φ)
    rw [finrank_euclideanSpace] at h1 h2
    omega
  refine key (m + 1) (LinearMap.ker Φ) hR (fun v hv l hl => ?_) ?_
  · have hlmem : l ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h0 : (Φ v) ⟨l, hlmem⟩ = 0 := by
      rw [LinearMap.mem_ker.1 hv]
      rfl
    rw [modeCoeff_sum (fun j' p => besselK0C (k * ‖p - y j'‖)) (fun j' => v j') c hfcirc l]
    simpa only [Φ, β, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.of_apply] using h0
  · have : j ≤ 2 * (m + 1) := by omega
    exact_mod_cast this

/-- **(sv)** (paper, lines 683–694): singular values of the coupling between `csep`-separated
points inside the disc of radius `R₁` about `c` and `csep`-separated points outside the disc of
radius `R₂ > R₁`, for `|Im k| ≤ Re k`, `|k| ≤ 4`:
`s_{2m+1}(K) ≤ C (1 + R₂)/((Re k)³ (R₂ - R₁)) e^{-m (R₂ - R₁)/(3 R₂)}`. -/
theorem singularValue_coupling_le {csep : ℝ} (hcsep : 0 < csep) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq κ]
      (x : ι → Plane) (y : κ → Plane) (c : Plane) (R₁ R₂ : ℝ) (k : ℂ),
      0 < R₁ → R₁ < R₂ → (∀ i, ‖x i - c‖ ≤ R₁) → (∀ j, R₂ ≤ ‖y j - c‖) →
      (∀ i i', i ≠ i' → csep ≤ ‖x i - x i'‖) → (∀ j j', j ≠ j' → csep ≤ ‖y j - y j'‖) →
      0 < k.re → |k.im| ≤ k.re → ‖k‖ ≤ 4 → ∀ m : ℕ,
        singularValue (Matrix.of fun i j => besselK0C (k * ‖x i - y j‖)) (2 * m + 1) ≤
          C * (1 + R₂) / (k.re ^ 3 * (R₂ - R₁)) *
            Real.exp (-((m : ℝ) * (R₂ - R₁) / (3 * R₂))) := by
  obtain ⟨C, hC, h⟩ := singularValue_coupling_le_exp hcsep
  refine ⟨C, hC, ?_⟩
  intro ι κ _ _ _ x y c R₁ R₂ k hR₁ hR₁₂ hx hy hxsep hysep hk hkim hk4 m
  refine (h x y c R₁ R₂ k hR₁ hR₁₂ hx hy hxsep hysep hk hkim hk4 (2 * m + 1)).trans ?_
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hδ0 : 0 < R₂ - R₁ := by linarith
  have hpre : 0 ≤ C * (1 + R₂) / (k.re ^ 3 * (R₂ - R₁)) :=
    div_nonneg (mul_nonneg hC.le (by linarith)) (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hpre
  have e : ((2 * m + 1 : ℕ) : ℝ) * (R₂ - R₁) / (4 * R₂) - (m : ℝ) * (R₂ - R₁) / (3 * R₂) =
      (2 * m + 3) * (R₂ - R₁) / (12 * R₂) := by
    push_cast
    field_simp
    ring
  have : 0 ≤ (2 * (m : ℝ) + 3) * (R₂ - R₁) / (12 * R₂) := by positivity
  linarith

end LTSmallExp.Local
