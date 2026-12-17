import LTSmallExp.Comparison.Fields.Affine.Assembly
import LTSmallExp.Comparison.Fields.Affine.BlockFourier
import LTSmallExp.Comparison.Fields.Affine.SharpGN
import LTSmallExp.Comparison.Fields.Affine.Variance

/-!
# Frequency blocks of width `h`

For `h = N log 2` the operators `φ_{R e^{-(k+1)h}} - φ_{R e^{-kh}}` (`k ≥ 0`) group `N`
consecutive dyadic scales. At a site `(x, R)` with `F = ∇f` near `x`, the block
`B_k = φ_{R e^{-(k+1)h}} * f - φ_{R e^{-kh}} * f` satisfies on `U = B(x, 3R/2)`:
* `R⁻² ∫_U B_k² ≤ e^{-2kh} · 2β_k` with `β_k = Σ_{l<N} 2^{-l} Z_{kN+l}` (`blockB_sq_le`), from the
  dyadic identity `φ_{s/2} * f - φ_s * f = s W_s` of `RoughPart.lean`;
* `∫_U |∇B_k|² = e_k = Σ_b ∫_U |(φ_{R e^{-(k+1)h}} - φ_{R e^{-kh}}) * F_b|²`.
Summed over the sites, `β_k` and `e_k` are bounded by `‖F‖₂²` uniformly in `k` and `h`
(`sum_blockBeta_le`, `sum_blockE_le`).
-/

open MeasureTheory Metric Set Function

namespace LTSmallExp.Comparison.AffineApprox

theorem smoothOp_congr_ball {a : ℝ} (ha : 0 < a) {G G' : Plane → ℝ} {y : Plane}
    (hG : ∀ z ∈ ball y (a / 16), G z = G' z) : smoothOp a G y = smoothOp a G' y := by
  unfold smoothOp
  refine conv_congr_ball (support_dil_bump ha) fun w hw => ?_
  refine conv_congr_ball (support_dil_bump ha) fun z hz => hG z ?_
  rw [mem_ball] at hw hz ⊢
  calc dist z y ≤ dist z w + dist w y := dist_triangle _ _ _
    _ < a / 32 + a / 32 := add_lt_add hz hw
    _ = a / 16 := by ring

/-- Near the site, `∂_b (φ_{a'} * f - φ_a * f) = φ_{a'} * F_b - φ_a * F_b` for `a, a' ≤ R`. -/
theorem fderiv_smoothOp_sub_apply {a' a R : ℝ} (ha' : 0 < a') (ha : 0 < a) (ha'R : a' ≤ R)
    (haR : a ≤ R) {f : Plane → ℝ} (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b))
    {y : Plane} (hy : y ∈ ball x ((1 + 1 / 2) * R)) (b : Fin 2) :
    fderiv ℝ (fun z => smoothOp a' f z - smoothOp a f z) y (ev b) =
      smoothOp a' (F b) y - smoothOp a (F b) y := by
  have hd : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ (smoothOp s f) y := fun s hs =>
    ((smoothOp_mem hs hf).1.differentiable (by simp)) y
  have hloc : ∀ s : ℝ, 0 < s → s ≤ R →
      smoothOp s (fun z => fderiv ℝ f z (ev b)) y = smoothOp s (F b) y := fun s hs hsR =>
    smoothOp_congr_ball hs fun z hz => by
      refine (hFf b z ?_).symm
      rw [mem_ball] at hz hy
      rw [mem_closedBall]
      calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ ≤ s / 16 + (1 + 1 / 2) * R := by linarith
        _ ≤ (1 + 3 / 4) * R := by linarith
  rw [fderiv_fun_sub (hd a' ha') (hd a ha), sub_apply,
    fderiv_smoothOp_apply ha' hf, fderiv_smoothOp_apply ha hf, hloc a' ha' ha'R, hloc a ha haR]

/-! ### The blocks -/

/-- The block `B_k = φ_{R e^{-(k+1)h}} * f - φ_{R e^{-kh}} * f`. -/
noncomputable def blockB (h R : ℝ) (f : Plane → ℝ) (k : ℕ) (y : Plane) : ℝ :=
  smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) f y -
    smoothOp (R * Real.exp (-((k : ℝ) * h))) f y

/-- `β_k = Σ_{l<N} 2^{-l} Z_{kN+l}`, with `Z` the level quantity of (A1) for `L = 1`. -/
noncomputable def blockBeta (M : ℝ) (N : ℕ) (R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ * levelZ M 1 R x F (k * N + l)

/-- `e_k = Σ_b ∫_{B(x,3R/2)} |φ_{R e^{-(k+1)h}} * F_b - φ_{R e^{-kh}} * F_b|²`. -/
noncomputable def blockE (h R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (k : ℕ) : ℝ :=
  ∑ b, ∫ y in ball x ((1 + 1 / 2) * R),
    (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
      smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2

/-- `γ_k = (1 + 72M²) 2β_k + 2e_k`. -/
noncomputable def blockGamma (M : ℝ) (N : ℕ) (h R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (k : ℕ) : ℝ :=
  (1 + 72 * M ^ 2) * (2 * blockBeta M N R x F k) + 2 * blockE h R x F k

theorem blockB_mem {h R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : f ∈ testFunctions) (k : ℕ) :
    blockB h R f k ∈ testFunctions :=
  smoothOp_sub_mem (by positivity) (by positivity) hf

theorem levelZ_nonneg (M : ℝ) (L R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (i : ℕ) :
    0 ≤ levelZ M L R x F i := by
  unfold levelZ
  have h1 : 0 ≤ ∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have h2 : 0 ≤ ∑ b, ∫ y in ball x ((L + 1 / 2) * R), roughE (R / 2 ^ i) F b y ^ 2 :=
    Finset.sum_nonneg fun b _ => setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  positivity

theorem integral_sq_roughW_le_levelZ (M : ℝ) (L R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ)
    (i : ℕ) : ∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2 ≤ levelZ M L R x F i := by
  unfold levelZ
  have h1 : 0 ≤ ∫ y in ball x ((L + 1 / 2) * R), roughW (R / 2 ^ i) F y ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have h2 : 0 ≤ ∑ b, ∫ y in ball x ((L + 1 / 2) * R), roughE (R / 2 ^ i) F b y ^ 2 :=
    Finset.sum_nonneg fun b _ => setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  nlinarith [sq_nonneg M]

theorem blockBeta_nonneg (M : ℝ) (N : ℕ) (R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (k : ℕ) :
    0 ≤ blockBeta M N R x F k :=
  Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (levelZ_nonneg _ _ _ _ _ _)

theorem blockE_nonneg (h R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ) (k : ℕ) :
    0 ≤ blockE h R x F k :=
  Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _

theorem blockGamma_nonneg (M : ℝ) (N : ℕ) (h R : ℝ) (x : Plane) (F : Fin 2 → Plane → ℝ)
    (k : ℕ) : 0 ≤ blockGamma M N h R x F k := by
  have := blockBeta_nonneg M N R x F k
  have := blockE_nonneg h R x F k
  unfold blockGamma
  positivity

theorem exp_neg_nat_mul_log_two (n : ℕ) :
    Real.exp (-((n : ℝ) * Real.log 2)) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]

/-- On `U = B(x, 3R/2)`, `B_k = Σ_{l<N} s_l W_{s_l}` with `s_l = R 2^{-(kN+l)}`. -/
theorem blockB_eq_sum {N : ℕ} {h R : ℝ} (hhN : h = N * Real.log 2) (hR : 0 < R)
    {f : Plane → ℝ} (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b)) (k : ℕ)
    {y : Plane} (hy : y ∈ ball x ((1 + 1 / 2) * R)) :
    blockB h R f k y = ∑ l ∈ Finset.range N,
      R / 2 ^ (k * N + l) * roughW (R / 2 ^ (k * N + l)) F y := by
  have e1 : R * Real.exp (-((k : ℝ) * h)) = R / 2 ^ (k * N + 0) := by
    rw [hhN, div_eq_mul_inv, ← exp_neg_nat_mul_log_two]
    congr 2; push_cast; ring
  have e2 : R * Real.exp (-(((k : ℝ) + 1) * h)) = R / 2 ^ (k * N + N) := by
    rw [hhN, div_eq_mul_inv, ← exp_neg_nat_mul_log_two]
    congr 2; push_cast; ring
  have hterm : ∀ l ∈ Finset.range N, R / 2 ^ (k * N + l) * roughW (R / 2 ^ (k * N + l)) F y =
      smoothOp (R / 2 ^ (k * N + (l + 1))) f y - smoothOp (R / 2 ^ (k * N + l)) f y := by
    intro l _
    have hs : 0 < R / 2 ^ (k * N + l) := by positivity
    have hsR : R / 2 ^ (k * N + l) ≤ R := div_le_self hR.le (one_le_pow₀ one_le_two)
    have e3 : R / 2 ^ (k * N + (l + 1)) = R / 2 ^ (k * N + l) / 2 := by
      rw [← add_assoc, pow_succ, ← div_div]
    rw [e3, smoothOp_half_sub_eq hs hsR hf hFf hy]
  rw [blockB, e1, e2, Finset.sum_congr rfl hterm,
    Finset.sum_range_sub (fun l => smoothOp (R / 2 ^ (k * N + l)) f y)]

theorem sq_sum_mul_le {s : Finset ℕ} {c w : ℕ → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i * w i) ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * w i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * w i)
  have e1 : ∀ i ∈ s, Real.sqrt (c i) * (Real.sqrt (c i) * w i) = c i * w i := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hc i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (c i) ^ 2 = c i := fun i hi => Real.sq_sqrt (hc i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (c i) * w i) ^ 2 = c i * w i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hc i hi)]
  rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h

theorem sum_inv_two_pow_le (N : ℕ) : ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ ≤ 2 := by
  have := sum_geometric_two_le N
  simpa [one_div, inv_pow] using this

/-- `R⁻² ∫_U B_k² ≤ e^{-2kh} · 2β_k` on `U = B(x, 3R/2)`. -/
theorem blockB_sq_le (M : ℝ) {N : ℕ} {h R : ℝ} (hhN : h = N * Real.log 2) (hR : 0 < R)
    {f : Plane → ℝ} (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b)) (k : ℕ) :
    (R ^ 2)⁻¹ * ∫ y in ball x ((1 + 1 / 2) * R), blockB h R f k y ^ 2 ≤
      Real.exp (-(2 * ((k : ℝ) * h))) * (2 * blockBeta M N R x F k) := by
  set q : ℝ := ((2 : ℝ) ^ (k * N))⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hexp : Real.exp (-(2 * ((k : ℝ) * h))) = q ^ 2 := by
    rw [hq, hhN, ← exp_neg_nat_mul_log_two, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  set U := ball x ((1 + 1 / 2) * R) with hU
  have hWc : ∀ l : ℕ, Continuous (roughW (R / 2 ^ (k * N + l)) F) := fun l =>
    (roughW_mem (by positivity) hF).1.continuous
  have hpt : ∀ y ∈ U, (R ^ 2)⁻¹ * blockB h R f k y ^ 2 ≤
      2 * q ^ 2 * ∑ l ∈ Finset.range N,
        ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2 := by
    intro y hy
    have hsum : ∑ l ∈ Finset.range N, R / 2 ^ (k * N + l) * roughW (R / 2 ^ (k * N + l)) F y =
        R * ∑ l ∈ Finset.range N, (q * ((2 : ℝ) ^ l)⁻¹) * roughW (R / 2 ^ (k * N + l)) F y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hq, pow_add, div_eq_mul_inv, mul_inv]; ring
    rw [blockB_eq_sum hhN hR hf hFf k hy, hsum, mul_pow, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    refine (sq_sum_mul_le fun l _ => by positivity).trans ?_
    have hs : ∑ l ∈ Finset.range N, q * ((2 : ℝ) ^ l)⁻¹ ≤ 2 * q := by
      rw [← Finset.mul_sum]
      nlinarith [sum_inv_two_pow_le N]
    have hs2 : 0 ≤ ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2 :=
      Finset.sum_nonneg fun l _ => by positivity
    calc (∑ l ∈ Finset.range N, q * ((2 : ℝ) ^ l)⁻¹) *
          ∑ l ∈ Finset.range N, q * ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2
        = (∑ l ∈ Finset.range N, q * ((2 : ℝ) ^ l)⁻¹) *
          (q * ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 2 * q * (q * ∑ l ∈ Finset.range N,
            ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2) :=
          mul_le_mul_of_nonneg_right hs (mul_nonneg hq0 hs2)
      _ = 2 * q ^ 2 * ∑ l ∈ Finset.range N,
            ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2 := by ring
  have hB2 : Continuous fun y => blockB h R f k y ^ 2 := (blockB_mem hR hf k).1.continuous.pow 2
  have hint : ∀ l ∈ Finset.range N, IntegrableOn
      (fun y => ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2) U := fun l _ =>
    integrableOn_ball_of_continuous (continuous_const.mul ((hWc l).pow 2)) _ _
  have hint' : IntegrableOn (fun y => ∑ l ∈ Finset.range N,
      ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2) U := integrable_finsetSum _ hint
  calc (R ^ 2)⁻¹ * ∫ y in U, blockB h R f k y ^ 2
      = ∫ y in U, (R ^ 2)⁻¹ * blockB h R f k y ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ y in U, 2 * q ^ 2 * ∑ l ∈ Finset.range N,
          ((2 : ℝ) ^ l)⁻¹ * roughW (R / 2 ^ (k * N + l)) F y ^ 2 :=
        setIntegral_mono_on (integrableOn_ball_of_continuous (continuous_const.mul hB2) _ _)
          (hint'.const_mul _) measurableSet_ball hpt
    _ = 2 * q ^ 2 * ∑ l ∈ Finset.range N,
          ((2 : ℝ) ^ l)⁻¹ * ∫ y in U, roughW (R / 2 ^ (k * N + l)) F y ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ hint]
        congr 1
        exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    _ ≤ 2 * q ^ 2 * ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ * levelZ M 1 R x F (k * N + l) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_sq_roughW_le_levelZ M 1 R x F (k * N + l)
    _ = Real.exp (-(2 * ((k : ℝ) * h))) * (2 * blockBeta M N R x F k) := by
        rw [hexp, blockBeta]; ring

/-- `∫_U |∇B_k|² = e_k` on `U = B(x, 3R/2)`. -/
theorem integral_norm_fderiv_blockB_sq {h R : ℝ} (hh : 0 ≤ h) (hR : 0 < R) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) {x : Plane} {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions)
    (hFf : ∀ b, ∀ y ∈ closedBall x ((1 + 3 / 4) * R), F b y = fderiv ℝ f y (ev b)) (k : ℕ) :
    ∫ y in ball x ((1 + 1 / 2) * R), ‖fderiv ℝ (blockB h R f k) y‖ ^ 2 = blockE h R x F k := by
  have ha : ∀ t : ℝ, 0 ≤ t → 0 < R * Real.exp (-(t * h)) := fun t _ => by positivity
  have haR : ∀ t : ℝ, 0 ≤ t → R * Real.exp (-(t * h)) ≤ R := fun t ht =>
    mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (by nlinarith))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) ≤ k + 1 := by positivity
  have hint : ∀ b ∈ (Finset.univ : Finset (Fin 2)), IntegrableOn (fun y =>
      (smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
        smoothOp (R * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2) (ball x ((1 + 1 / 2) * R)) :=
    fun b _ => integrableOn_ball_of_continuous
      ((smoothOp_sub_mem (ha _ hk1) (ha _ hk0) (hF b)).1.continuous.pow 2) _ _
  rw [blockE, ← integral_finsetSum _ hint]
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e := fderiv_smoothOp_sub_apply (ha _ hk1) (ha _ hk0) (haR _ hk1) (haR _ hk0) hf hFf hy b
  rw [show blockB h R f k = fun z => smoothOp (R * Real.exp (-(((k : ℝ) + 1) * h))) f z -
    smoothOp (R * Real.exp (-((k : ℝ) * h))) f z from rfl, e]

/-! ### Sums over the sites -/

theorem sum_blockBeta_le (M : ℝ) {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] (x : ι → Plane)
    (m : ι → ℤ) (hsep : GroupSeparated h x m) {F : Fin 2 → Plane → ℝ}
    (hF : ∀ b, F b ∈ testFunctions) {Cθ CΔ : ℝ} (hCθ : 0 ≤ Cθ) (hCΔ : 0 ≤ CΔ)
    (hθ : ∀ a, SquareBound h Cθ (theta a)) (hΔ : SquareBound h CΔ bumpDiff) (k : ℕ) :
    ∑ j, blockBeta M N (groupRad h (m j)) (x j) F k ≤
      2 * ((1 + 3 / 2) ^ 2 * (8 * (1 + 72 * M ^ 2) * Cθ + 8 * CΔ) * ∑ b, ∫ y, F b y ^ 2) := by
  set K := (1 + 3 / 2) ^ 2 * (8 * (1 + 72 * M ^ 2) * Cθ + 8 * CΔ) * ∑ b, ∫ y, F b y ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∑ b, ∫ y, F b y ^ 2 := Finset.sum_nonneg fun b _ =>
      integral_nonneg fun y => sq_nonneg _
    positivity
  unfold blockBeta
  rw [Finset.sum_comm]
  calc ∑ l ∈ Finset.range N, ∑ j, ((2 : ℝ) ^ l)⁻¹ * levelZ M 1 (groupRad h (m j)) (x j) F (k * N + l)
      = ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ *
          ∑ j, levelZ M 1 (groupRad h (m j)) (x j) F (k * N + l) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹ * K := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_levelZ_le M le_rfl x m hsep hF hθ hΔ (k * N + l)
    _ = (∑ l ∈ Finset.range N, ((2 : ℝ) ^ l)⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ 2 * K := mul_le_mul_of_nonneg_right (sum_inv_two_pow_le N) hK0

theorem sum_blockE_le {h : ℝ} {ι : Type*} [Fintype ι] (x : ι → Plane) (m : ι → ℤ)
    (hsep : GroupSeparated h x m) {F : Fin 2 → Plane → ℝ} (hF : ∀ b, F b ∈ testFunctions)
    {CB : ℝ} (hCB : ∀ c : ℝ, 0 < c → ∀ S : Finset ℤ, ∀ G ∈ testFunctions,
      ∑ n ∈ S, ∫ y, (smoothOp (c * Real.exp (-(((n : ℝ) + 1) * h))) G y -
        smoothOp (c * Real.exp (-((n : ℝ) * h))) G y) ^ 2 ≤ CB * ∫ y, G y ^ 2) (k : ℕ) :
    ∑ j, blockE h (groupRad h (m j)) (x j) F k ≤
      (1 + 1 / 2 + 1) ^ 2 * (CB * ∑ b, ∫ y, F b y ^ 2) := by
  classical
  have hc0 : 0 < Real.exp (-(((k : ℝ) + 1) * h)) := Real.exp_pos _
  have s1 : ∀ n : ℤ, groupRad h n * Real.exp (-(((k : ℝ) + 1) * h)) =
      Real.exp (-(((k : ℝ) + 1) * h)) * Real.exp (-(((n : ℝ) + 1) * h)) := fun n => by
    rw [groupRad, mul_comm]
  have s2 : ∀ n : ℤ, groupRad h n * Real.exp (-((k : ℝ) * h)) =
      Real.exp (-(((k : ℝ) + 1) * h)) * Real.exp (-((n : ℝ) * h)) := fun n => by
    rw [groupRad, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hGint : ∀ b, ∀ n : ℤ, Integrable (fun y =>
      (smoothOp (groupRad h n * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
        smoothOp (groupRad h n * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2) := fun b n =>
    integrable_of_mem_testFunctions (sq_mem_testFunctions
      (smoothOp_sub_mem (mul_pos (groupRad_pos h n) (Real.exp_pos _))
        (mul_pos (groupRad_pos h n) (Real.exp_pos _)) (hF b)))
  unfold blockE
  rw [Finset.sum_comm]
  calc ∑ b, ∑ j, ∫ y in ball (x j) ((1 + 1 / 2) * groupRad h (m j)),
        (smoothOp (groupRad h (m j) * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
          smoothOp (groupRad h (m j) * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2
      ≤ ∑ b, (1 + 1 / 2 + 1) ^ 2 * ∑ n ∈ Finset.univ.image m, ∫ y,
          (smoothOp (groupRad h n * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
            smoothOp (groupRad h n * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2 :=
        Finset.sum_le_sum fun b _ => sum_sites_le h x m hsep (by norm_num)
          (fun n y => (smoothOp (groupRad h n * Real.exp (-(((k : ℝ) + 1) * h))) (F b) y -
            smoothOp (groupRad h n * Real.exp (-((k : ℝ) * h))) (F b) y) ^ 2)
          (fun _ _ => sq_nonneg _) (hGint b)
    _ = ∑ b, (1 + 1 / 2 + 1) ^ 2 * ∑ n ∈ Finset.univ.image m, ∫ y,
          (smoothOp (Real.exp (-(((k : ℝ) + 1) * h)) * Real.exp (-(((n : ℝ) + 1) * h))) (F b) y -
            smoothOp (Real.exp (-(((k : ℝ) + 1) * h)) * Real.exp (-((n : ℝ) * h))) (F b) y) ^ 2 := by
        simp only [s1, s2]
    _ ≤ ∑ b, (1 + 1 / 2 + 1) ^ 2 * (CB * ∫ y, F b y ^ 2) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hCB _ hc0 _ (F b) (hF b)
    _ = (1 + 1 / 2 + 1) ^ 2 * (CB * ∑ b, ∫ y, F b y ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

end LTSmallExp.Comparison.AffineApprox
