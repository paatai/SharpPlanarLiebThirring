import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTSmallExp.Local.Separation.Basic
import LTSmallExp.Comparison.Analytic.Sobolev
import LTSmallExp.Comparison.Reduction.NonfastPack

/-!
# Section 10: the decay bound of the embedding

(paper, lines 1622–1631.) For a cutoff `ψ` with values in `[0, 1]` vanishing within `K/8` of the
active centers, real `x` with `|x| ≤ 11d/20`, `S ⊆ Fin N` and `c ∈ ℝ^N`,
`∫ Z_κ (Σ_{i∈S} c_i ψ Re u_i(x))² ≤ Σ_{i∈S} c_i² C₁' e^{−K/16} m_i`, `m_i = ∫ Z_κ e^{−|y−x_i|/4}`.

* At real momentum `ρ = e^x ∈ [7/16, 3]`, and `x` lies in the band rectangle.
* Decay: if `|y − x_i| > K/8 ≥ 7`, the unit square of `y` is at distance `≥ |y − x_i| − 2 ≥ 5` from
  `x_i`, so `|u_i(y)| ≤ C_u L(ρ(|y − x_i| − 2)) ≤ C_u e^{−ρ(|y − x_i| − 2)}` for a.e. `y`.
* Cauchy–Schwarz with the weights `e^{±|y − x_i|/8}`:
  `(Σ_i a_i)² ≤ (Σ_i a_i² e^{|y−x_i|/8}) (Σ_i e^{−|y−x_i|/8})`, and the second factor is at most
  `200 (16 + 1)²` since the centers are `1/2`-separated.
* `(ψ Re u_i)² e^{r/8} ≤ C_u² e^{12} e^{−K/16} e^{−r/4}` for `r = |y − x_i|`, as `2ρ − 3/8 ≥ 1/2`
  and `r > K/8` on the support of `ψ`.
* Integration against `Z_κ ≥ 0`, which is bounded with compact support.
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Comparison.ElimZw

open LTSmallExp.Comparison

/-! ### Real momentum -/

theorem bandRho_ofReal (x : ℝ) : bandRho (x : ℂ) = Real.exp x := by
  have h : (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) := by norm_cast
  rw [bandRho, h, Complex.exp_ofReal_re, show 2 * x = x + x by ring, Real.exp_add]
  exact Real.sqrt_mul_self (Real.exp_pos x).le

theorem ofReal_mem_bandRect {d x : ℝ} (hd : 0 < d)
    (hx : x ∈ Icc (-(11 / 20 * d)) (11 / 20 * d)) : (x : ℂ) ∈ bandRect d := by
  simp only [bandRect, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by positivity⟩

theorem exp_mem_of_mem_Icc {d x : ℝ} (hd : d ≤ 1) (hx : x ∈ Icc (-(11 / 20 * d)) (11 / 20 * d)) :
    7 / 16 ≤ Real.exp x ∧ Real.exp x ≤ 3 := by
  refine ⟨by linarith [Real.add_one_le_exp x, hx.1], ?_⟩
  have h1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hx.2])
  have h2 : (2.7182818286 : ℝ) < 3 := by norm_num
  linarith [Real.exp_one_lt_d9]

/-! ### Decay of the fields -/

theorem Lfun_le_exp {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ Real.exp (-v) := by
  unfold Lfun
  exact div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))

/-- The unit square of `y` is at distance at least `|y − p| − 2` from `p`. -/
theorem sub_two_le_infDist {n : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n) (p : Plane) :
    dist y p - 2 ≤ Metric.infDist p (unitSquare n) := by
  refine (Metric.le_infDist ⟨y, hy⟩).2 fun y' hy' => ?_
  have h2 := Nonfast.dist_le_two_of_mem_unitSquare hy hy'
  have htri := dist_triangle y y' p
  rw [dist_comm y' p] at htri
  linarith

section Decay

variable {N : ℕ} {D : RealFormData N} {Cu : ℝ}

/-- For a.e. `y` and every `i` with `|y − x_i| > K/8`: `|u_i(x)(y)| ≤ C_u e^{−e^x(|y − x_i| − 2)}`. -/
theorem ae_norm_field_le (hD : D.Hyp Cu) (hK : 56 ≤ D.K) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) :
    ∀ᵐ y, ∀ i, D.K / 8 < dist y (D.x i) →
      ‖(D.field i (x : ℂ) : Plane → ℂ) y‖ ≤
        Cu * Real.exp (-(Real.exp x * (dist y (D.x i) - 2))) := by
  have hz := ofReal_mem_bandRect hD.d_pos hx
  have h : ∀ᵐ y, ∀ i, ∀ n : Fin 2 → ℤ, 5 ≤ Metric.infDist (D.x i) (unitSquare n) →
      y ∈ unitSquare n → ‖(D.field i (x : ℂ) : Plane → ℂ) y‖ ≤
        Cu * Lfun (bandRho (x : ℂ) * Metric.infDist (D.x i) (unitSquare n)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    by_cases hn : 5 ≤ Metric.infDist (D.x i) (unitSquare n)
    · filter_upwards [(hD.decay i _ hz n hn).1] with y hy using fun _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h hn
  filter_upwards [h] with y hy i hr
  obtain ⟨n, hn⟩ : ∃ n, y ∈ unitSquare n := ⟨_, mem_unitSquare_iff.2 rfl⟩
  have hdist := sub_two_le_infDist hn (D.x i)
  have hb := hy i n (by linarith) hn
  rw [bandRho_ofReal] at hb
  have hρ := Real.exp_pos x
  calc ‖(D.field i (x : ℂ) : Plane → ℂ) y‖
      ≤ Cu * Lfun (Real.exp x * Metric.infDist (D.x i) (unitSquare n)) := hb
    _ ≤ Cu * Real.exp (-(Real.exp x * Metric.infDist (D.x i) (unitSquare n))) :=
        mul_le_mul_of_nonneg_left (Lfun_le_exp (mul_nonneg hρ.le Metric.infDist_nonneg))
          hD.Cu_pos.le
    _ ≤ Cu * Real.exp (-(Real.exp x * (dist y (D.x i) - 2))) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hdist hρ.le)))
          hD.Cu_pos.le

end Decay

/-! ### Pointwise bounds -/

/-- One term: `(s w)² e^{r/8} ≤ C_u² e^{12} e^{−K/16} e^{−r/4}` if `s ∈ [0, 1]` vanishes for
`r ≤ K/8` and `|w| ≤ C_u e^{−ρ(r − 2)}` for `r > K/8`, `ρ ∈ [7/16, 3]`. -/
theorem sq_mul_exp_le {Cu K ρ r s w : ℝ} (hCu : 0 < Cu) (hK : 0 < K) (hρ1 : 7 / 16 ≤ ρ)
    (hρ2 : ρ ≤ 3) (hs : s ∈ Icc (0 : ℝ) 1) (hs0 : r ≤ K / 8 → s = 0)
    (hw : K / 8 < r → |w| ≤ Cu * Real.exp (-(ρ * (r - 2)))) :
    (s * w) ^ 2 * Real.exp (1 / 8 * r) ≤
      Cu ^ 2 * Real.exp 12 * Real.exp (-(K / 16)) * Real.exp (-(r / 4)) := by
  rcases le_or_gt r (K / 8) with hr | hr
  · rw [hs0 hr, zero_mul, zero_pow two_ne_zero, zero_mul]
    positivity
  have hsw : |s * w| ≤ Cu * Real.exp (-(ρ * (r - 2))) := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg w) hs.2).trans (hw hr)
  have h1 : (s * w) ^ 2 ≤ (Cu * Real.exp (-(ρ * (r - 2)))) ^ 2 :=
    sq_le_sq' (abs_le.1 hsw).1 (abs_le.1 hsw).2
  have h2 : (Cu * Real.exp (-(ρ * (r - 2)))) ^ 2 * Real.exp (1 / 8 * r) =
      Cu ^ 2 * Real.exp (-(2 * ρ * (r - 2)) + 1 / 8 * r) := by
    have e : Real.exp (-(2 * ρ * (r - 2)) + 1 / 8 * r) =
        Real.exp (-(ρ * (r - 2))) * Real.exp (-(ρ * (r - 2))) * Real.exp (1 / 8 * r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have h3 : -(2 * ρ * (r - 2)) + 1 / 8 * r ≤ 12 + -(K / 16) + -(r / 4) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ρ - 7 / 8) (by linarith : (0 : ℝ) ≤ r)]
  calc (s * w) ^ 2 * Real.exp (1 / 8 * r)
      ≤ (Cu * Real.exp (-(ρ * (r - 2)))) ^ 2 * Real.exp (1 / 8 * r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Cu ^ 2 * Real.exp (-(2 * ρ * (r - 2)) + 1 / 8 * r) := h2
    _ ≤ Cu ^ 2 * Real.exp (12 + -(K / 16) + -(r / 4)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (sq_nonneg _)
    _ = Cu ^ 2 * Real.exp 12 * Real.exp (-(K / 16)) * Real.exp (-(r / 4)) := by
        rw [Real.exp_add, Real.exp_add]
        ring

/-- Cauchy–Schwarz with the weights `e^{±t_i}`:
`(Σ_i a_i)² ≤ (Σ_i a_i² e^{t_i}) (Σ_i e^{−t_i})`. -/
theorem sq_sum_le_weighted {ι : Type*} (S : Finset ι) (a t : ι → ℝ) :
    (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, a i ^ 2 * Real.exp (t i)) * ∑ i ∈ S, Real.exp (-t i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => a i * Real.exp (t i / 2))
    (fun i => Real.exp (-(t i / 2)))
  have e1 : ∀ i, a i * Real.exp (t i / 2) * Real.exp (-(t i / 2)) = a i := fun i => by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have e2 : ∀ i, (a i * Real.exp (t i / 2)) ^ 2 = a i ^ 2 * Real.exp (t i) := fun i => by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
  have e3 : ∀ i, Real.exp (-(t i / 2)) ^ 2 = Real.exp (-t i) := fun i => by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simpa only [e1, e2, e3] using h

/-- The weighted Cauchy–Schwarz inequality with bounds on the terms and on the weights. -/
theorem sq_sum_le_of_bounds {ι : Type*} (S : Finset ι) (a t b : ι → ℝ) {P : ℝ}
    (hP : ∑ i ∈ S, Real.exp (-t i) ≤ P) (hab : ∀ i ∈ S, a i ^ 2 * Real.exp (t i) ≤ b i) :
    (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, b i) * P := by
  refine (sq_sum_le_weighted S a t).trans (mul_le_mul (Finset.sum_le_sum hab) hP
    (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le) ?_)
  exact (Finset.sum_nonneg fun i _ => by positivity).trans (Finset.sum_le_sum hab)

section Integrand

variable {N : ℕ} {D : RealFormData N} {Cu : ℝ}

/-- The integrand of the decay bound is dominated a.e. by `Z_κ` times a sum of exponentials. -/
theorem ae_integrand_le (hD : D.Hyp Cu) (hK : 56 ≤ D.K) {ψ : Plane → ℝ}
    (hψ : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (hψ0 : ∀ i y, dist y (D.x i) ≤ D.K / 8 → ψ y = 0) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (S : Finset (Fin N)) (c : Fin N → ℝ) :
    ∀ᵐ y, D.Z y * (∑ i ∈ S, c i * ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 ≤
      ∑ i ∈ S, c i ^ 2 * (Cu ^ 2 * Real.exp 12 * 57800 * Real.exp (-(D.K / 16)) *
        (D.Z y * Real.exp (-(dist y (D.x i) / 4)))) := by
  obtain ⟨hρ1, hρ2⟩ := exp_mem_of_mem_Icc hD.d_le hx
  have hre : ∀ᵐ y, ∀ i, (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y =
      ((D.field i (x : ℂ) : Plane → ℂ) y).re := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.reCLM (D.field i (x : ℂ))]
      with y hy
    rw [Complex.reCLM_apply] at hy
    exact hy
  filter_upwards [hre, ae_norm_field_le hD hK hx] with y hre hdec
  have hpack : ∑ i ∈ S, Real.exp (-(1 / 8 * dist (D.x i) y)) ≤ 57800 :=
    (LTSmallExp.Local.sum_exp_neg_dist_le S D.x y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 8) fun i _ j _ hij =>
        (by linarith [hD.K_ge] : (1 : ℝ) / 2 ≤ D.K / 2).trans (hD.sep hij)).trans
      (by norm_num)
  have hC : ∀ i ∈ S, (c i * ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 *
      Real.exp (1 / 8 * dist (D.x i) y) ≤
      c i ^ 2 * (Cu ^ 2 * Real.exp 12 * Real.exp (-(D.K / 16)) *
        Real.exp (-(dist y (D.x i) / 4))) := by
    intro i _
    have h := sq_mul_exp_le (w := ((D.field i (x : ℂ) : Plane → ℂ) y).re) hD.Cu_pos
      (by linarith) hρ1 hρ2 (hψ y) (hψ0 i y)
      (fun hr => (Complex.abs_re_le_norm _).trans (hdec i hr))
    rw [hre i, dist_comm (D.x i) y]
    calc (c i * ψ y * ((D.field i (x : ℂ) : Plane → ℂ) y).re) ^ 2 *
          Real.exp (1 / 8 * dist y (D.x i))
        = c i ^ 2 * ((ψ y * ((D.field i (x : ℂ) : Plane → ℂ) y).re) ^ 2 *
            Real.exp (1 / 8 * dist y (D.x i))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hsum := sq_sum_le_of_bounds S
    (fun i => c i * ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y)
    (fun i => 1 / 8 * dist (D.x i) y)
    (fun i => c i ^ 2 * (Cu ^ 2 * Real.exp 12 * Real.exp (-(D.K / 16)) *
      Real.exp (-(dist y (D.x i) / 4)))) hpack hC
  calc D.Z y * (∑ i ∈ S, c i * ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2
      ≤ D.Z y * ((∑ i ∈ S, c i ^ 2 * (Cu ^ 2 * Real.exp 12 * Real.exp (-(D.K / 16)) *
          Real.exp (-(dist y (D.x i) / 4)))) * 57800) :=
        mul_le_mul_of_nonneg_left hsum (hD.Z_nonneg y)
    _ = ∑ i ∈ S, c i ^ 2 * (Cu ^ 2 * Real.exp 12 * 57800 * Real.exp (-(D.K / 16)) *
          (D.Z y * Real.exp (-(dist y (D.x i) / 4)))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

theorem integrable_Z (hD : D.Hyp Cu) : Integrable D.Z := by
  obtain ⟨M, hM⟩ := hD.Z_bdd
  have hon : IntegrableOn D.Z (tsupport D.Z) :=
    Measure.integrableOn_of_bounded (M := M) (IsCompact.measure_lt_top hD.Z_compact).ne
      hD.Z_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD.Z_nonneg y)]
        exact hM ⟨y, rfl⟩)
  exact hon.integrable_of_forall_notMem_eq_zero fun y hy => image_eq_zero_of_notMem_tsupport hy

theorem integrable_Z_mul_exp (hD : D.Hyp Cu) (i : Fin N) :
    Integrable fun y => D.Z y * Real.exp (-(dist y (D.x i) / 4)) := by
  refine (integrable_Z hD).mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (Real.continuous_exp.comp
      ((continuous_id.dist continuous_const).div_const 4).neg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    positivity

end Integrand

/-- The decay bound of the embedding (lines 1622–1631): for a cutoff vanishing within `K/8` of
the centers, `∫ Z_κ (Σ_{i∈S} c_i ψ Re u_i)² ≤ Σ_{i∈S} c_i² C₁' e^{−K/16} m_i`. -/
theorem elim_Zw_bound_aux (Cu : ℝ) : ∃ C₁' K₀ : ℝ, 0 < C₁' ∧
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → K₀ ≤ D.K →
    ∀ ψ : Plane → ℝ, Measurable ψ → (∀ y, ψ y ∈ Icc (0 : ℝ) 1) →
      (∀ i y, dist y (D.x i) ≤ D.K / 8 → ψ y = 0) →
    ∀ x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d), ∀ (S : Finset (Fin N)) (c : Fin N → ℝ),
      ∫ y, D.Z y * (∑ i ∈ S, c i * ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 ≤
        ∑ i ∈ S, c i ^ 2 * (C₁' * Real.exp (-(D.K / 16)) * D.siteMass i) := by
  by_cases hCu : 0 < Cu
  swap
  · exact ⟨1, 0, one_pos, fun N D hD => absurd hD.Cu_pos hCu⟩
  refine ⟨Cu ^ 2 * Real.exp 12 * 57800, 56,
    mul_pos (mul_pos (pow_pos hCu 2) (Real.exp_pos 12)) (by norm_num), ?_⟩
  intro N D hD hK ψ _ hψ hψ0 x hx S c
  have hint : ∀ i ∈ S, Integrable fun y => c i ^ 2 * (Cu ^ 2 * Real.exp 12 * 57800 *
      Real.exp (-(D.K / 16)) * (D.Z y * Real.exp (-(dist y (D.x i) / 4)))) :=
    fun i _ => ((integrable_Z_mul_exp hD i).const_mul _).const_mul _
  calc _ ≤ ∫ y, ∑ i ∈ S, c i ^ 2 * (Cu ^ 2 * Real.exp 12 * 57800 * Real.exp (-(D.K / 16)) *
          (D.Z y * Real.exp (-(dist y (D.x i) / 4)))) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          mul_nonneg (hD.Z_nonneg y) (sq_nonneg _)) (integrable_finsetSum S hint)
          (ae_integrand_le hD hK hψ hψ0 hx S c)
    _ = ∑ i ∈ S, ∫ y, c i ^ 2 * (Cu ^ 2 * Real.exp 12 * 57800 * Real.exp (-(D.K / 16)) *
          (D.Z y * Real.exp (-(dist y (D.x i) / 4)))) := integral_finsetSum S hint
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_const_mul]
        rfl

end LTSmallExp.Comparison.ElimZw
