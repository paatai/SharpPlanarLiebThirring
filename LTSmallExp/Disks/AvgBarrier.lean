import LTSmallExp.Disks.Green

/-!
# The barrier for the maximum principle

For `K ⊆ ℝ²` nonempty, `g > 0` and `S ≥ 2` let `b(z) = (log (max (2 d(z, K)/g) 1) / S)^{1/2}`,
where `d(z, K)` is the distance from `z` to `K`, and let `𝓜_{x,ρ}` denote the mean over the circle
of radius `ρ` about `x`.

* `circleMean_log_dist`: `𝓜_{x,ρ} log |· - p| = log |x - p|` for `0 < ρ ≤ |x - p|`;
* `circleMean_log_sq_ge`: `𝓜_{x,ρ} (log (|· - p|/|x - p|))² ≥ 1/4096` for
  `|x - p|/16 ≤ ρ ≤ |x - p|/8`;
* `distBarrier_circleMean_le`: if `D = d(x, K) > 2g` and `log (2D/g) ≤ S`, then
  `𝓜_{x,D/8} b ≤ b(x) - 2⁻¹⁸ S⁻²`.
-/

open MeasureTheory Metric Set Real Filter

noncomputable section

namespace LTSmallExp.Disks

/-- The identification `ℝ² ≅ ℂ`. -/
def planeToC (v : Plane) : ℂ := ⟨v 0, v 1⟩

lemma planeToC_sub (v w : Plane) : planeToC (v - w) = planeToC v - planeToC w := by
  apply Complex.ext <;> simp [planeToC]

lemma norm_planeToC (v : Plane) : ‖planeToC v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp [planeToC, Real.norm_eq_abs, sq]

lemma planeToC_add_smul_circlePt (x : Plane) (r θ : ℝ) :
    planeToC (x + r • Trace.circlePt θ) = circleMap (planeToC x) r θ := by
  apply Complex.ext
  · simp [planeToC, circleMap, Trace.circlePt, Complex.exp_ofReal_mul_I_re]
  · simp [planeToC, circleMap, Trace.circlePt, Complex.exp_ofReal_mul_I_im]

/-- The circle means of `log |· - p|` about `x` are `log |x - p|` at radii `ρ ≤ |x - p|`. -/
theorem circleMean_log_dist (x p : Plane) {ρ : ℝ} (hρ : 0 < ρ) (hρp : ρ ≤ dist x p) :
    circleMean (fun z => log (dist z p)) x ρ = log (dist x p) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (c := planeToC x)
    (a := planeToC p) hρ.ne'
  rw [Real.circleAverage_def] at h
  unfold circleMean
  have e : ∀ θ, log (dist (x + ρ • Trace.circlePt θ) p) =
      log ‖circleMap (planeToC x) ρ θ - planeToC p‖ := by
    intro θ
    rw [← planeToC_add_smul_circlePt, ← planeToC_sub, norm_planeToC, dist_eq_norm]
  simp_rw [e]
  rw [← smul_eq_mul, h, ← planeToC_sub, norm_planeToC, ← dist_eq_norm]
  have hp : 0 < dist x p := hρ.trans_le hρp
  have h1 : 1 ≤ ρ⁻¹ * dist x p := by
    rw [inv_mul_eq_div, le_div_iff₀ hρ, one_mul]; exact hρp
  rw [posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact h1),
    log_mul (inv_ne_zero hρ.ne') hp.ne', log_inv]
  ring

lemma integral_cos_add_sin_sq (a b : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (a * cos θ + b * sin θ) ^ 2 = π * (a ^ 2 + b ^ 2) := by
  have e : ∀ θ, (a * cos θ + b * sin θ) ^ 2 =
      a ^ 2 * cos θ ^ 2 + (2 * a * b) * (sin θ * cos θ) + b ^ 2 * sin θ ^ 2 := by
    intro θ; ring
  simp_rw [e]
  have h1 : IntervalIntegrable (fun θ => a ^ 2 * cos θ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => a ^ 2 * cos θ ^ 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => (2 * a * b) * (sin θ * cos θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => (2 * a * b) * (sin θ * cos θ)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ => b ^ 2 * sin θ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => b ^ 2 * sin θ ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero]
  ring

/-- `√(a + h) ≤ √a + h/(2√a) - h²/(8A√A)` for `0 < a`, `0 ≤ a + h` and `a, a + h ≤ A`. -/
lemma sqrt_add_le_of_le {a h A : ℝ} (ha : 0 < a) (hah : 0 ≤ a + h) (haA : a ≤ A)
    (hahA : a + h ≤ A) :
    √(a + h) ≤ √a + h / (2 * √a) - h ^ 2 / (8 * A * √A) := by
  have hA : 0 < A := ha.trans_le haA
  set t := √a with htdef
  set s := √(a + h) with hsdef
  have ht : 0 < t := Real.sqrt_pos.2 ha
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have htt : t ^ 2 = a := Real.sq_sqrt ha.le
  have hss : s ^ 2 = a + h := Real.sq_sqrt hah
  have hsA0 : 0 < √A := Real.sqrt_pos.2 hA
  have hAA : √A ^ 2 = A := Real.sq_sqrt hA.le
  have htA : t ≤ √A := Real.sqrt_le_sqrt haA
  have hsA : s ≤ √A := Real.sqrt_le_sqrt hahA
  have hh : h = s ^ 2 - t ^ 2 := by linarith
  have key : t + h / (2 * t) - h ^ 2 / (8 * A * √A) - s =
      (s - t) ^ 2 * (8 * A * √A - 2 * t * (s + t) ^ 2) / (16 * t * A * √A) := by
    rw [hh]; field_simp; ring
  have hnn : 0 ≤ (s - t) ^ 2 * (8 * A * √A - 2 * t * (s + t) ^ 2) / (16 * t * A * √A) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (sq_nonneg _)
    have h1 : (s + t) ^ 2 ≤ 4 * A := by nlinarith
    have h2 : 2 * t * (s + t) ^ 2 ≤ 2 * √A * (4 * A) := by
      apply mul_le_mul (by linarith) h1 (sq_nonneg _) (by positivity)
    nlinarith
  linarith

lemma sqrt_add_le_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √(u + v) ≤ √u + √v := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hu
  have := Real.sq_sqrt hv
  nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v, mul_nonneg (Real.sqrt_nonneg u)
    (Real.sqrt_nonneg v)]

/-- `(log(1 + u))² ≥ u²/4` for `|u| ≤ 1/2`. -/
lemma sq_le_four_mul_log_one_add_sq {u : ℝ} (hu : |u| ≤ 1 / 2) : u ^ 2 ≤ 4 * log (1 + u) ^ 2 := by
  have hu1 := (abs_le.1 hu).1
  have hu2 := (abs_le.1 hu).2
  rcases le_or_gt 0 u with h0 | h0
  · have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 + u by linarith)
    have h2 : u / 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    nlinarith
  · have h1 := log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
    nlinarith

/-- `𝓜_{x,ρ} (log(|· - p|/|x - p|))² ≥ 1/4096` for `|x - p|/16 ≤ ρ ≤ |x - p|/8`. -/
theorem circleMean_log_sq_ge (x p : Plane) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : dist x p ≤ 16 * ρ)
    (hρ2 : 8 * ρ ≤ dist x p) :
    1 / 4096 ≤ circleMean (fun z => log (dist z p / dist x p) ^ 2) x ρ := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = dist x p := ⟨_, rfl⟩
  rw [← hDdef] at hρ1 hρ2 ⊢
  have hD : 0 < D := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = x 0 - p 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x 1 - p 1 := ⟨_, rfl⟩
  have hab : a ^ 2 + b ^ 2 = D ^ 2 := by
    rw [hDdef, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [ha, hb, Real.dist_eq, sq_abs]
  obtain ⟨s, hs⟩ : ∃ s, s = ρ / D := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : 1 / 16 ≤ s := by rw [hs, le_div_iff₀ hD]; linarith
  have hs2 : s ≤ 1 / 8 := by rw [hs, div_le_iff₀ hD]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun θ => (a * cos θ + b * sin θ) / D := ⟨_, rfl⟩
  have hc1 : ∀ θ, c θ ^ 2 ≤ 1 := by
    intro θ
    simp only [hc]
    rw [div_pow, div_le_one (by positivity), ← hab]
    nlinarith [sq_nonneg (a * sin θ - b * cos θ), sin_sq_add_cos_sq θ]
  have hcabs : ∀ θ, -1 ≤ c θ := by
    intro θ; nlinarith [hc1 θ]
  have hdist2 : ∀ θ, dist (x + ρ • Trace.circlePt θ) p ^ 2 =
      (a + ρ * cos θ) ^ 2 + (b + ρ * sin θ) ^ 2 := by
    intro θ
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Trace.circlePt, Real.dist_eq, sq_abs]
    rw [ha, hb]
    ring
  have hq : ∀ θ, (dist (x + ρ • Trace.circlePt θ) p / D) ^ 2 = 1 + (2 * s * c θ + s ^ 2) := by
    intro θ
    rw [div_pow, hdist2]
    simp only [hs, hc]
    field_simp
    linear_combination hab + ρ ^ 2 * (sin_sq_add_cos_sq θ)
  have hu : ∀ θ, |2 * s * c θ + s ^ 2| ≤ 1 / 2 := by
    intro θ
    have h1 : |c θ| ≤ 1 := abs_le.2 ⟨hcabs θ, by nlinarith [hc1 θ]⟩
    calc |2 * s * c θ + s ^ 2| ≤ |2 * s * c θ| + |s ^ 2| := abs_add_le _ _
      _ = 2 * s * |c θ| + s ^ 2 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), abs_of_nonneg (sq_nonneg s)]
      _ ≤ 2 * s * 1 + s ^ 2 := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  have hpos : ∀ θ, 0 < dist (x + ρ • Trace.circlePt θ) p := by
    intro θ
    have h1 := hq θ
    have h2 := (abs_le.1 (hu θ)).1
    have h3 : 0 < (dist (x + ρ • Trace.circlePt θ) p / D) ^ 2 := by linarith
    rcases (dist_nonneg (x := x + ρ • Trace.circlePt θ) (y := p)).eq_or_lt with h | h
    · rw [← h, zero_div] at h3; simp at h3
    · exact h
  have hpt : ∀ θ, (s ^ 2 * c θ ^ 2 - s ^ 3) / 4 ≤
      log (dist (x + ρ • Trace.circlePt θ) p / D) ^ 2 := by
    intro θ
    obtain ⟨u, hu_def⟩ : ∃ u, u = 2 * s * c θ + s ^ 2 := ⟨_, rfl⟩
    have hu' : |u| ≤ 1 / 2 := by rw [hu_def]; exact hu θ
    have hl : log (dist (x + ρ • Trace.circlePt θ) p / D) = log (1 + u) / 2 := by
      rw [show 1 + u = (dist (x + ρ • Trace.circlePt θ) p / D) ^ 2 by rw [hq θ, hu_def], log_pow]
      push_cast; ring
    rw [hl]
    have h1 := sq_le_four_mul_log_one_add_sq hu'
    have h2 : 4 * s ^ 2 * c θ ^ 2 - 4 * s ^ 3 ≤ u ^ 2 := by
      have : -s ^ 3 ≤ s ^ 3 * c θ := by
        nlinarith [mul_nonneg (pow_pos hs0 3).le (show 0 ≤ 1 + c θ by linarith [hcabs θ])]
      rw [hu_def]
      nlinarith [pow_nonneg hs0.le 4]
    have h3 : (log (1 + u) / 2) ^ 2 = log (1 + u) ^ 2 / 4 := by ring
    rw [h3]
    linarith
  have hcont : Continuous fun θ => log (dist (x + ρ • Trace.circlePt θ) p / D) ^ 2 := by
    have hd : Continuous fun θ => dist (x + ρ • Trace.circlePt θ) p / D := by
      have := Trace.continuous_circlePt
      fun_prop
    exact (hd.log fun θ => (div_pos (hpos θ) hD).ne').pow 2
  have hcont' : Continuous fun θ => (s ^ 2 * c θ ^ 2 - s ^ 3) / 4 := by
    simp only [hc]; fun_prop
  have hint : (∫ θ in (0 : ℝ)..(2 * π), (s ^ 2 * c θ ^ 2 - s ^ 3) / 4) =
      π * s ^ 2 / 4 - π * s ^ 3 / 2 := by
    have e : ∀ θ, (s ^ 2 * c θ ^ 2 - s ^ 3) / 4 =
        s ^ 2 / (4 * D ^ 2) * (a * cos θ + b * sin θ) ^ 2 - s ^ 3 / 4 := by
      intro θ; simp only [hc]; field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun θ =>
        s ^ 2 / (4 * D ^ 2) * (a * cos θ + b * sin θ) ^ 2).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_cos_add_sin_sq, intervalIntegral.integral_const, hab]
    simp only [sub_zero, smul_eq_mul]
    field_simp
    ring
  unfold circleMean
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    (hcont'.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    fun θ _ => hpt θ
  rw [hint] at hmono
  have h2pi : 0 < 2 * π := by positivity
  calc 1 / 4096 ≤ (2 * π)⁻¹ * (π * s ^ 2 / 4 - π * s ^ 3 / 2) := by
        rw [show (2 * π)⁻¹ * (π * s ^ 2 / 4 - π * s ^ 3 / 2) = s ^ 2 / 8 - s ^ 3 / 4 by
          field_simp; ring]
        nlinarith
    _ ≤ _ := by gcongr

/-- The barrier `b(z) = (log (max (2 d(z, K)/g) 1) / S)^{1/2}`. -/
def distBarrier (g S : ℝ) (K : Set Plane) (z : Plane) : ℝ :=
  √(log (max (2 * infDist z K / g) 1) / S)

lemma continuous_distBarrier (g S : ℝ) (K : Set Plane) : Continuous (distBarrier g S K) := by
  unfold distBarrier
  have h1 : Continuous fun z => max (2 * infDist z K / g) 1 :=
    (((continuous_infDist_pt K).const_mul 2).div_const g).max continuous_const
  exact ((h1.log fun z => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne').div_const S).sqrt

lemma distBarrier_nonneg (g S : ℝ) (K : Set Plane) (z : Plane) : 0 ≤ distBarrier g S K z :=
  Real.sqrt_nonneg _

lemma distBarrier_consts {S t₀ L η G : ℝ} (hS : 2 ≤ S) (hL : 0 ≤ L) (ht₀ : 0 < t₀)
    (ht₀le : t₀ ≤ L + η) (hη : η = (G / 2) ^ 2) (hG : G = 1 / (2 ^ 17 * S ^ 2)) :
    √t₀ / √S - 1 / (8 * (2 * S) * √(2 * S) * √S) / 4096 ≤ √(L / S) - 1 / (2 ^ 18 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hG0 : 0 < G := by rw [hG]; positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hc₀le : √t₀ / √S ≤ √(L / S) + G / 2 := by
    rw [← Real.sqrt_div ht₀.le]
    calc √(t₀ / S) ≤ √(L / S + η) := by
          apply Real.sqrt_le_sqrt
          have h1 : t₀ / S ≤ (L + η) / S := div_le_div_of_nonneg_right ht₀le hS0.le
          have h2 : η / S ≤ η := div_le_self hη0 (by linarith)
          rw [add_div] at h1
          linarith
      _ ≤ √(L / S) + √η := sqrt_add_le_add_sqrt (by positivity) hη0
      _ = √(L / S) + G / 2 := by rw [hη, Real.sqrt_sq (by positivity)]
  have hc₂ge : G ≤ 1 / (8 * (2 * S) * √(2 * S) * √S) / 4096 := by
    have h1 : √(2 * S) * √S ≤ 2 * S := by
      rw [← Real.sqrt_mul (by positivity)]
      calc √(2 * S * S) ≤ √((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by positivity)
    have h2 : 8 * (2 * S) * √(2 * S) * √S ≤ 32 * S ^ 2 := by
      have : 8 * (2 * S) * √(2 * S) * √S = 16 * S * (√(2 * S) * √S) := by ring
      rw [this]
      nlinarith
    have h4 : 0 < √(2 * S) := Real.sqrt_pos.2 (by positivity)
    have h5 : 0 < √S := Real.sqrt_pos.2 hS0
    have h3 : 1 / (32 * S ^ 2) ≤ 1 / (8 * (2 * S) * √(2 * S) * √S) :=
      one_div_le_one_div_of_le (by positivity) h2
    have e : (1 : ℝ) / (2 ^ 17 * S ^ 2) = 1 / (32 * S ^ 2) / 4096 := by
      rw [div_div]; congr 1; ring
    rw [hG, e]
    exact div_le_div_of_nonneg_right h3 (by norm_num)
  have e2 : (1 : ℝ) / (2 ^ 18 * S ^ 2) = G / 2 := by
    rw [hG, div_div]; congr 1; ring
  rw [e2]
  linarith

/-- The barrier drops on circles: for `D = d(x, K) > 2g` with `log (2D/g) ≤ S`,
`𝓜_{x, D/8} b ≤ b(x) - 2⁻¹⁸ S⁻²`. -/
theorem distBarrier_circleMean_le {g S : ℝ} (hg : 0 < g) (hS : 2 ≤ S) {K : Set Plane}
    (hK : K.Nonempty) {x : Plane} (hD : 2 * g < infDist x K)
    (hDS : log (2 * infDist x K / g) ≤ S) :
    circleMean (distBarrier g S K) x (infDist x K / 8) ≤
      distBarrier g S K x - 1 / (2 ^ 18 * S ^ 2) := by
  have hbx : distBarrier g S K x = √(log (2 * infDist x K / g) / S) := by
    unfold distBarrier
    rw [max_eq_left]
    rw [le_div_iff₀ hg]; linarith
  rw [hbx]
  obtain ⟨D, hDdef⟩ : ∃ D, D = infDist x K := ⟨_, rfl⟩
  rw [← hDdef] at hD hDS ⊢
  have hD0 : 0 < D := by linarith
  have hS0 : 0 < S := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 1 / (2 ^ 17 * S ^ 2) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  have hG1 : G ≤ 1 / 8 := by
    rw [hG, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = (G / 2) ^ 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 64 := by rw [hη]; nlinarith
  obtain ⟨p₀, hp₀K, hp₀⟩ := (infDist_lt_iff hK).1
    (show infDist x K < D * (1 + η) by rw [← hDdef]; nlinarith)
  obtain ⟨D', hD'def⟩ : ∃ D', D' = dist x p₀ := ⟨_, rfl⟩
  have hDD' : D ≤ D' := by rw [hDdef, hD'def]; exact infDist_le_dist_of_mem hp₀K
  have hD'D : D' < D * (1 + η) := by rw [hD'def]; exact hp₀
  have hD'0 : 0 < D' := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℝ → Plane, z = fun θ => x + (D / 8) • Trace.circlePt θ := ⟨_, rfl⟩
  have hxz : ∀ θ, dist x (z θ) = D / 8 := by
    intro θ
    rw [hz, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Trace.norm_circlePt,
      mul_one, Real.norm_of_nonneg (by positivity)]
  have hlow : ∀ θ, 7 * D / 8 ≤ dist (z θ) p₀ := by
    intro θ
    have := dist_triangle x (z θ) p₀
    rw [hxz, ← hD'def] at this
    linarith
  have hup : ∀ θ, dist (z θ) p₀ ≤ 2 * D := by
    intro θ
    have := dist_triangle (z θ) x p₀
    rw [dist_comm (z θ) x, hxz, ← hD'def] at this
    nlinarith
  have hzpos : ∀ θ, 0 < dist (z θ) p₀ := fun θ => by linarith [hlow θ]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = log (2 * D' / g) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun θ => log (dist (z θ) p₀ / D') := ⟨_, rfl⟩
  have ht₀pos : 0 < t₀ := by
    rw [ht₀]; apply Real.log_pos; rw [lt_div_iff₀ hg]; linarith
  have hlog1 : log (1 + η) ≤ η := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith); linarith
  have ht₀le : t₀ ≤ log (2 * D / g) + η := by
    rw [ht₀]
    calc log (2 * D' / g) ≤ log (2 * D / g * (1 + η)) := by
          apply Real.log_le_log (by positivity)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hg]; nlinarith
      _ = log (2 * D / g) + log (1 + η) := by
          rw [Real.log_mul (by positivity) (by positivity)]
      _ ≤ _ := by linarith
  have hsplit : ∀ θ, log (2 * dist (z θ) p₀ / g) = t₀ + h θ := by
    intro θ
    rw [ht₀, hh, ← Real.log_mul (by positivity) (div_pos (hzpos θ) hD'0).ne']
    congr 1
    field_simp
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hah0 : ∀ θ, 0 ≤ t₀ + h θ := by
    intro θ
    rw [← hsplit]; apply Real.log_nonneg; rw [le_div_iff₀ hg]; linarith [hlow θ]
  have hahA : ∀ θ, t₀ + h θ ≤ 2 * S := by
    intro θ
    rw [← hsplit]
    calc log (2 * dist (z θ) p₀ / g) ≤ log (2 * D / g * 2) := by
          apply Real.log_le_log (by have := hzpos θ; positivity)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hg]; linarith [hup θ]
      _ = log (2 * D / g) + log 2 := by rw [Real.log_mul (by positivity) (by norm_num)]
      _ ≤ 2 * S := by linarith
  have haA : t₀ ≤ 2 * S := by linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = √t₀ / √S := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 1 / (2 * √t₀ * √S) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 1 / (8 * (2 * S) * √(2 * S) * √S) := ⟨_, rfl⟩
  have hsS : 0 < √S := Real.sqrt_pos.2 hS0
  have hst : 0 < √t₀ := Real.sqrt_pos.2 ht₀pos
  have hpt : ∀ θ, distBarrier g S K (z θ) ≤ c₀ + c₁ * h θ - c₂ * h θ ^ 2 := by
    intro θ
    have h1 : distBarrier g S K (z θ) ≤ √((t₀ + h θ) / S) := by
      unfold distBarrier
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ hS0.le
      rw [← hsplit]
      apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
      apply max_le
      · apply div_le_div_of_nonneg_right _ hg.le
        have := infDist_le_dist_of_mem (x := z θ) hp₀K
        linarith
      · rw [le_div_iff₀ hg]; linarith [hlow θ]
    have h2 := sqrt_add_le_of_le ht₀pos (hah0 θ) haA (hahA θ)
    rw [Real.sqrt_div (hah0 θ)] at h1
    have h3 : √(t₀ + h θ) / √S ≤
        (√t₀ + h θ / (2 * √t₀) - h θ ^ 2 / (8 * (2 * S) * √(2 * S))) / √S :=
      div_le_div_of_nonneg_right h2 hsS.le
    have h4 : (√t₀ + h θ / (2 * √t₀) - h θ ^ 2 / (8 * (2 * S) * √(2 * S))) / √S =
        c₀ + c₁ * h θ - c₂ * h θ ^ 2 := by
      rw [hc₀, hc₁, hc₂]
      have : 0 < √(2 * S) := Real.sqrt_pos.2 (by positivity)
      field_simp
    linarith
  have hhc : Continuous h := by
    rw [hh]
    have hd : Continuous fun θ => dist (z θ) p₀ / D' := by
      rw [hz]
      have := Trace.continuous_circlePt
      fun_prop
    exact hd.log fun θ => (div_pos (hzpos θ) hD'0).ne'
  have hI1 : ∫ θ in (0 : ℝ)..(2 * π), h θ = 0 := by
    have hm := circleMean_log_dist x p₀ (by positivity : 0 < D / 8)
      (by rw [← hD'def]; linarith)
    unfold circleMean at hm
    have e : ∀ θ, h θ = log (dist (z θ) p₀) - log D' := by
      intro θ
      simp only [hh]
      rw [Real.log_div (hzpos θ).ne' hD'0.ne']
    simp_rw [e]
    have hcd : Continuous fun θ => log (dist (z θ) p₀) := by
      have hd : Continuous fun θ => dist (z θ) p₀ := by
        rw [hz]
        have := Trace.continuous_circlePt
        fun_prop
      exact hd.log fun θ => (hzpos θ).ne'
    rw [intervalIntegral.integral_sub (hcd.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    have hpi : 0 < 2 * π := by positivity
    have hm' : (∫ θ in (0 : ℝ)..(2 * π), log (dist (x + (D / 8) • Trace.circlePt θ) p₀)) =
        2 * π * log D' := by
      rw [hD'def, ← inv_mul_eq_iff_eq_mul₀ hpi.ne']; exact hm
    simp only [hz]
    rw [hm']
    simp
  have hI2 : 2 * π / 4096 ≤ ∫ θ in (0 : ℝ)..(2 * π), h θ ^ 2 := by
    have hm := circleMean_log_sq_ge x p₀ (by positivity : 0 < D / 8)
      (by rw [← hD'def]; nlinarith) (by rw [← hD'def]; linarith)
    unfold circleMean at hm
    have hpi : 0 < 2 * π := by positivity
    simp only [hh, hz, hD'def]
    calc 2 * π / 4096 = 2 * π * (1 / 4096) := by ring
      _ ≤ 2 * π * ((2 * π)⁻¹ * _) := mul_le_mul_of_nonneg_left hm hpi.le
      _ = _ := mul_inv_cancel_left₀ hpi.ne' _
  have hzθ : ∀ θ, x + (D / 8) • Trace.circlePt θ = z θ := by intro θ; rw [hz]
  unfold circleMean
  simp_rw [hzθ]
  have hzc : Continuous z := by
    rw [hz]; have := Trace.continuous_circlePt; fun_prop
  have hbc : Continuous fun θ => distBarrier g S K (z θ) :=
    (continuous_distBarrier g S K).comp hzc
  have hrc : Continuous fun θ => c₀ + c₁ * h θ - c₂ * h θ ^ 2 := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    (hbc.intervalIntegrable (μ := volume) _ _) (hrc.intervalIntegrable (μ := volume) _ _)
    fun θ _ => hpt θ
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => c₀ + c₁ * h θ).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => c₂ * h θ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun θ => c₁ * h θ).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hI1] at hmono
  have hpi : 0 < 2 * π := by positivity
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hstep1 :
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), distBarrier g S K (z θ) ≤ c₀ - c₂ / 4096 := by
    have h1 : ∫ θ in (0 : ℝ)..(2 * π), distBarrier g S K (z θ) ≤
        2 * π * c₀ - c₂ * (2 * π / 4096) := by
      have := mul_le_mul_of_nonneg_left hI2 hc₂0
      simp only [sub_zero, smul_eq_mul, mul_zero, add_zero] at hmono
      linarith
    calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), distBarrier g S K (z θ)
        ≤ (2 * π)⁻¹ * (2 * π * c₀ - c₂ * (2 * π / 4096)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c₀ - c₂ / 4096 := by field_simp
  have := distBarrier_consts hS (Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith)) ht₀pos ht₀le
    hη hG
  rw [← hc₀, ← hc₂] at this
  linarith

end LTSmallExp.Disks
