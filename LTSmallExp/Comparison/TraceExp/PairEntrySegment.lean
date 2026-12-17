import LTSmallExp.Comparison.TraceExp.PairEntryDeriv

/-!
# Pair entries on a real segment: concentrated sources (paper, lines 1724–1732)

A real source at momentum `k` about a center `c`, for a partner at center distance `D`, is
*concentrated* (`ConcSource`) if it has total variation at most `N`, mass `m + O(ε)`, first
absolute displacement moment at most `ε` with weight `e^{k|y − c|}` (the weight `momWt`), and
pointwise tail at most `ε k² e^{−2kD}` at distance at least `D/8` from `c`
(paper, lines 1727–1729: masses `1 + O(e^{−c/g})`, exponentially small moments, pointwise tails,
also for the derivatives with the constant mass removed).

For concentrated sources the coupling through `K₀(k·)` is `(∫u)(∫v) K₀(kD)` up to
`C(1 + N) ε K₀(kD)`, and the coupling through `P(k·)` is `(∫u)(∫v) P(kD)` up to
`C(1 + N) ε (K₀ + P)(kD)`, when `kD ≥ 1/2`: this is the bilinear approximation with the mean value
estimates for `K₀` and `P` (`(tK₁)' = −tK₀`) on displacements at most `D/4`, and the tails
estimated by the pointwise bound and the `L¹` norms `∫ K₀(k|·|) = 2π/k²`, `∫ P(k|·|) ≤ 40π/k²`.
-/

open MeasureTheory Set Filter Metric

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 besselP)

namespace PairEntry

/-- A concentrated real source (paper, lines 1727–1729): at momentum `k` about the center `c`, for
a partner at center distance `D`, with total variation at most `N`, mass `m + O(ε)`, first absolute
displacement moment at most `ε` with weight `e^{k|y − c|}`, and pointwise tail at most
`ε k² e^{−2kD}` at distance at least `D/8` from `c`. -/
structure ConcSource (k D ε N m : ℝ) (c : Plane) (u : Plane → ℝ) : Prop where
  measurable : Measurable u
  integrable : Integrable u
  norm_le : ∫ y, |u y| ≤ N
  mass_le : |(∫ y, u y) - m| ≤ ε
  integrable_mom : Integrable fun y => |u y| * momWt k c y
  mom_le : ∫ y, |u y| * momWt k c y ≤ ε
  tail_le : ∀ y, D / 8 ≤ dist y c → |u y| ≤ ε * k ^ 2 * Real.exp (-(2 * (k * D)))

namespace ConcSource

variable {k D ε N m : ℝ} {c : Plane} {u : Plane → ℝ}

lemma N_nonneg (h : ConcSource k D ε N m c u) : 0 ≤ N :=
  (integral_nonneg fun y => abs_nonneg (u y)).trans h.norm_le

lemma ε_nonneg (h : ConcSource k D ε N m c u) : 0 ≤ ε := (abs_nonneg _).trans h.mass_le

lemma abs_integral_le (h : ConcSource k D ε N m c u) : |∫ y, u y| ≤ N :=
  abs_integral_le_integral_abs.trans h.norm_le

lemma mom_nonneg (_h : ConcSource k D ε N m c u) (hk : 0 ≤ k) :
    0 ≤ ∫ y, |u y| * momWt k c y :=
  integral_nonneg fun y => mul_nonneg (abs_nonneg _) (momWt_nonneg hk c y)

end ConcSource

/-- The arithmetic of the error terms of the bilinear approximation. -/
lemma bilinear_error_le {E mu mv nu nv τ K N ε : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hε1 : ε ≤ 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ ε) (hmv0 : 0 ≤ mv) (hmv : mv ≤ ε)
    (hnu0 : 0 ≤ nu) (hnu : nu ≤ N) (hnv0 : 0 ≤ nv) (hnv : nv ≤ N) :
    E * (mu * (nv + mv) + (nu + mu) * mv) + nu * τ + nv * τ + 16 * K * (nu * mv + nv * mu) ≤
      2 * (N + 1) * ε * E + 2 * N * τ + 32 * N * ε * K := by
  have hN : 0 ≤ N := hnu0.trans hnu
  have hε : 0 ≤ ε := hmu0.trans hmu
  have h1a : mu * (nv + mv) ≤ ε * (N + 1) := mul_le_mul hmu (by linarith) (by linarith) hε
  have h1b : (nu + mu) * mv ≤ (N + 1) * ε := mul_le_mul (by linarith) hmv hmv0 (by linarith)
  have h2a : nu * mv ≤ N * ε := mul_le_mul hnu hmv hmv0 hN
  have h2b : nv * mu ≤ N * ε := mul_le_mul hnv hmu hmu0 hN
  have h3a : nu * τ ≤ N * τ := mul_le_mul_of_nonneg_right hnu hτ
  have h3b : nv * τ ≤ N * τ := mul_le_mul_of_nonneg_right hnv hτ
  have hA : E * (mu * (nv + mv) + (nu + mu) * mv) ≤ E * (ε * (N + 1) + (N + 1) * ε) :=
    mul_le_mul_of_nonneg_left (add_le_add h1a h1b) hE
  have hB : 16 * K * (nu * mv + nv * mu) ≤ 16 * K * (N * ε + N * ε) :=
    mul_le_mul_of_nonneg_left (add_le_add h2a h2b) (by positivity)
  calc E * (mu * (nv + mv) + (nu + mu) * mv) + nu * τ + nv * τ + 16 * K * (nu * mv + nv * mu)
      ≤ E * (ε * (N + 1) + (N + 1) * ε) + N * τ + N * τ + 16 * K * (N * ε + N * ε) := by
        linarith
    _ = 2 * (N + 1) * ε * E + 2 * N * τ + 32 * N * ε * K := by ring

/-- The coupling of two concentrated sources through a nonnegative radial kernel `κ(k·)` with the
mean value estimate `|κ(kρ) − κ(kD)| ≤ E kδ e^{kδ}` for `|ρ − D| ≤ δ ≤ D/4` and `L¹` norm at most
`A/k²` (paper, lines 1729–1732). -/
lemma abs_couplingK_sub_le {κf : ℝ → ℝ} {k ε N m m' E A B : ℝ} {c c' : Plane}
    {u v : Plane → ℝ} (hk : 0 < k) (hkD : 1 / 2 ≤ k * dist c c') (hε1 : ε ≤ 1)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hκm : Measurable κf) (hκ0 : ∀ t, 0 ≤ t → 0 ≤ κf t)
    (hnear : ∀ ρ δ, |ρ - dist c c'| ≤ δ → δ ≤ dist c c' / 4 →
      |κf (k * ρ) - κf (k * dist c c')| ≤ E * (k * δ * Real.exp (k * δ)))
    (hint : ∀ w : Plane, Integrable (fun y => κf (k * dist y w)) ∧
      ∫ y, κf (k * dist y w) ≤ A / k ^ 2)
    (hu : ConcSource k (dist c c') ε N m c u) (hv : ConcSource k (dist c c') ε N m' c' v)
    (hpot : ∀ y, Integrable fun w => κf (k * dist y w) * |v w|)
    (hpotB : ∀ y, ∫ w, κf (k * dist y w) * |v w| ≤ B) :
    |couplingK (fun ρ => κf (k * ρ)) u v - (∫ y, u y) * (∫ w, v w) * κf (k * dist c c')| ≤
      2 * (N + 1) * ε * E + 2 * N * (ε * A * Real.exp (-(2 * (k * dist c c')))) +
        32 * N * ε * κf (k * dist c c') := by
  set T := ε * k ^ 2 * Real.exp (-(2 * (k * dist c c'))) with hT
  set τ := ε * A * Real.exp (-(2 * (k * dist c c'))) with hτ
  have hε := hu.ε_nonneg
  have hT0 : 0 ≤ T := by positivity
  have hτ0 : 0 ≤ τ := by positivity
  have hTτ : T * (A / k ^ 2) = τ := by rw [hT, hτ]; field_simp
  have hκ : ∀ y w : Plane, 0 ≤ κf (k * dist y w) := fun y w => hκ0 _ (by positivity)
  have habs : ∀ y w : Plane, |κf (k * dist y w)| = κf (k * dist y w) := fun y w =>
    abs_of_nonneg (hκ y w)
  have hKD : |κf (k * dist c c')| = κf (k * dist c c') := habs c c'
  have htail_u : ∀ w, IntegrableOn (fun y => |u y| * κf (k * dist y w)) (ball c (dist c c' / 8))ᶜ ∧
      ∫ y in (ball c (dist c c' / 8))ᶜ, |u y| * κf (k * dist y w) ≤ τ := by
    intro w
    have hpt : ∀ y ∈ (ball c (dist c c' / 8))ᶜ, |u y| * κf (k * dist y w) ≤
        T * κf (k * dist y w) := fun y hy =>
      mul_le_mul_of_nonneg_right (hu.tail_le y (not_lt.1 hy)) (hκ y w)
    have hmeas : Measurable fun y => |u y| * κf (k * dist y w) :=
      hu.measurable.abs.mul (hκm.comp (measurable_const.mul (measurable_id.dist measurable_const)))
    have hI : IntegrableOn (fun y => |u y| * κf (k * dist y w)) (ball c (dist c c' / 8))ᶜ :=
      Integrable.mono' ((hint w).1.const_mul T).integrableOn hmeas.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hκ y w))]
          exact hpt y hy))
    refine ⟨hI, ?_⟩
    calc ∫ y in (ball c (dist c c' / 8))ᶜ, |u y| * κf (k * dist y w)
        ≤ ∫ y in (ball c (dist c c' / 8))ᶜ, T * κf (k * dist y w) :=
          setIntegral_mono_on hI ((hint w).1.const_mul T).integrableOn
            measurableSet_ball.compl hpt
      _ ≤ ∫ y, T * κf (k * dist y w) :=
          setIntegral_le_integral ((hint w).1.const_mul T)
            (Eventually.of_forall fun y => mul_nonneg hT0 (hκ y w))
      _ = T * ∫ y, κf (k * dist y w) := integral_const_mul _ _
      _ ≤ T * (A / k ^ 2) := mul_le_mul_of_nonneg_left (hint w).2 hT0
      _ = τ := hTτ
  have htail_v : ∀ y, ∫ w in (ball c' (dist c c' / 8))ᶜ, κf (k * dist y w) * |v w| ≤ τ := by
    intro y
    have hint' : Integrable (fun w => κf (k * dist y w)) ∧
        ∫ w, κf (k * dist y w) ≤ A / k ^ 2 := by
      have : (fun w => κf (k * dist y w)) = fun w => κf (k * dist w y) := by
        funext w; rw [dist_comm]
      rw [this]; exact hint y
    have hpt : ∀ w ∈ (ball c' (dist c c' / 8))ᶜ, κf (k * dist y w) * |v w| ≤
        κf (k * dist y w) * T := fun w hw =>
      mul_le_mul_of_nonneg_left (hv.tail_le w (not_lt.1 hw)) (hκ y w)
    calc ∫ w in (ball c' (dist c c' / 8))ᶜ, κf (k * dist y w) * |v w|
        ≤ ∫ w in (ball c' (dist c c' / 8))ᶜ, κf (k * dist y w) * T :=
          setIntegral_mono_on (hpot y).integrableOn (hint'.1.mul_const T).integrableOn
            measurableSet_ball.compl hpt
      _ ≤ ∫ w, κf (k * dist y w) * T :=
          setIntegral_le_integral (hint'.1.mul_const T)
            (Eventually.of_forall fun w => mul_nonneg (hκ y w) hT0)
      _ = (∫ w, κf (k * dist y w)) * T := integral_mul_const _ _
      _ ≤ (A / k ^ 2) * T := mul_le_mul_of_nonneg_right hint'.2 hT0
      _ = τ := by rw [mul_comm]; exact hTτ
  have key := norm_coupling_sub_le (𝕜 := ℝ) (u := u) (v := v) (𝒦 := fun ρ => κf (k * ρ))
    (E := E) (B := B) (τ := τ) (τ' := τ) hk hkD hE hu.measurable hv.measurable
    (hκm.comp (measurable_const.mul measurable_id)) hu.integrable hv.integrable
    (by simpa only [Real.norm_eq_abs] using hu.integrable_mom)
    (by simpa only [Real.norm_eq_abs] using hv.integrable_mom)
    (fun ρ δ h1 h2 => by simpa only [Real.norm_eq_abs] using hnear ρ δ h1 h2)
    (fun y => by simpa only [Real.norm_eq_abs, habs] using hpot y)
    (fun y => by simpa only [Real.norm_eq_abs, habs] using hpotB y)
    (fun w => by simpa only [Real.norm_eq_abs, habs] using htail_u w)
    (fun y => by simpa only [Real.norm_eq_abs, habs] using htail_v y)
  simp only [Real.norm_eq_abs, hKD] at key
  exact key.trans (bilinear_error_le hE (hκ0 _ (by positivity)) hτ0 hε1 (hu.mom_nonneg hk.le)
    hu.mom_le (hv.mom_nonneg hk.le) hv.mom_le (integral_nonneg fun y => abs_nonneg _) hu.norm_le
    (integral_nonneg fun y => abs_nonneg _) hv.norm_le)

/-- The coupling of concentrated sources through `K₀(k·)`. -/
lemma abs_coupling_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (k ε N m m' B : ℝ) (c c' : Plane)
    (u v : Plane → ℝ), 0 < k → 1 / 2 ≤ k * dist c c' → ε ≤ 1 →
    ConcSource k (dist c c') ε N m c u → ConcSource k (dist c c') ε N m' c' v →
    (∀ y, Integrable fun w => besselK0 (k * dist y w) * |v w|) →
    (∀ y, ∫ w, besselK0 (k * dist y w) * |v w| ≤ B) →
    |coupling k u v - (∫ y, u y) * (∫ w, v w) * besselK0 (k * dist c c')| ≤
      C * (1 + N) * ε * besselK0 (k * dist c c') := by
  obtain ⟨C₂, hC₂, hK⟩ := abs_besselK0_sub_le
  refine ⟨2 * C₂ + 12 * Real.pi * Real.exp 2 + 32, by positivity, ?_⟩
  intro k ε N m m' B c c' u v hk hkD hε1 hu hv hpot hpotB
  have hε := hu.ε_nonneg
  have hN := hu.N_nonneg
  have hD : 0 < k * dist c c' := by linarith
  have hK0 := LTFixedRank.besselK0_nonneg (k * dist c c')
  have h := abs_couplingK_sub_le (κf := besselK0) (E := C₂ * besselK0 (k * dist c c'))
    (A := 2 * Real.pi) hk hkD hε1 (by positivity) (by positivity)
    LTFixedRank.measurable_besselK0 (fun t _ => LTFixedRank.besselK0_nonneg t)
    (fun ρ δ h1 h2 => hK k (dist c c') ρ δ hk hkD h1 h2)
    (fun w => by
      simp only [dist_eq_norm]
      exact ⟨integrable_besselK0_norm_sub hk w, (integral_besselK0_norm_sub hk w).le⟩)
    hu hv hpot hpotB
  have hexp : 2 * N * (ε * (2 * Real.pi) * Real.exp (-(2 * (k * dist c c')))) ≤
      2 * N * (ε * (2 * Real.pi) * (3 * Real.exp 2 * besselK0 (k * dist c c'))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_neg_two_mul_le hD)
      (by positivity)) (by positivity)
  have hrest : 0 ≤ (12 * Real.pi * Real.exp 2 + 32) * (ε * besselK0 (k * dist c c')) := by
    positivity
  unfold coupling
  calc _ ≤ 2 * (N + 1) * ε * (C₂ * besselK0 (k * dist c c')) +
        2 * N * (ε * (2 * Real.pi) * Real.exp (-(2 * (k * dist c c')))) +
        32 * N * ε * besselK0 (k * dist c c') := h
    _ ≤ 2 * (N + 1) * ε * (C₂ * besselK0 (k * dist c c')) +
        2 * N * (ε * (2 * Real.pi) * (3 * Real.exp 2 * besselK0 (k * dist c c'))) +
        32 * N * ε * besselK0 (k * dist c c') := by linarith
    _ = (2 * C₂ + 12 * Real.pi * Real.exp 2 + 32) * (1 + N) * ε * besselK0 (k * dist c c') -
        (12 * Real.pi * Real.exp 2 + 32) * (ε * besselK0 (k * dist c c')) := by ring
    _ ≤ _ := by linarith

/-- The coupling of concentrated sources through `P(k·)`, `P(t) = tK₁(t)`. -/
lemma abs_couplingP_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (k ε N m m' B : ℝ) (c c' : Plane)
    (u v : Plane → ℝ), 0 < k → 1 / 2 ≤ k * dist c c' → ε ≤ 1 →
    ConcSource k (dist c c') ε N m c u → ConcSource k (dist c c') ε N m' c' v →
    (∀ y, Integrable fun w => besselP (k * dist y w) * |v w|) →
    (∀ y, ∫ w, besselP (k * dist y w) * |v w| ≤ B) →
    |couplingK (fun ρ => besselP (k * ρ)) u v - (∫ y, u y) * (∫ w, v w) * besselP (k * dist c c')| ≤
      C * (1 + N) * ε * (besselK0 (k * dist c c') + besselP (k * dist c c')) := by
  obtain ⟨C₃, hC₃, hP⟩ := abs_besselP_sub_le
  refine ⟨2 * C₃ + 240 * Real.pi * Real.exp 2 + 32, by positivity, ?_⟩
  intro k ε N m m' B c c' u v hk hkD hε1 hu hv hpot hpotB
  have hε := hu.ε_nonneg
  have hN := hu.N_nonneg
  have hD : 0 < k * dist c c' := by linarith
  have hDpos : 0 < dist c c' := pos_of_mul_pos_right hD hk.le
  have hK0 := LTFixedRank.besselK0_nonneg (k * dist c c')
  have hP0 := besselP_nonneg hD.le
  have h := abs_couplingK_sub_le (κf := besselP) (E := C₃ * besselP (k * dist c c'))
    (A := 40 * Real.pi) hk hkD hε1 (by positivity) (by positivity)
    measurable_besselP (fun t ht => besselP_nonneg ht)
    (fun ρ δ h1 h2 => hP k (dist c c') ρ δ hk hDpos h1 h2)
    (fun w => by
      simp only [dist_eq_norm]
      exact ⟨integrable_besselP_norm_sub hk w, integral_besselP_norm_sub_le hk w⟩)
    hu hv hpot hpotB
  have hexp : 2 * N * (ε * (40 * Real.pi) * Real.exp (-(2 * (k * dist c c')))) ≤
      2 * N * (ε * (40 * Real.pi) * (3 * Real.exp 2 * besselK0 (k * dist c c'))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_neg_two_mul_le hD)
      (by positivity)) (by positivity)
  have hrest : 0 ≤ 2 * C₃ * (1 + N) * ε * besselK0 (k * dist c c') +
      (240 * Real.pi * Real.exp 2 + 32) * (ε * (besselK0 (k * dist c c') +
        besselP (k * dist c c'))) +
      240 * Real.pi * Real.exp 2 * N * ε * besselP (k * dist c c') := by
    positivity
  calc _ ≤ 2 * (N + 1) * ε * (C₃ * besselP (k * dist c c')) +
        2 * N * (ε * (40 * Real.pi) * Real.exp (-(2 * (k * dist c c')))) +
        32 * N * ε * besselP (k * dist c c') := h
    _ ≤ 2 * (N + 1) * ε * (C₃ * besselP (k * dist c c')) +
        2 * N * (ε * (40 * Real.pi) * (3 * Real.exp 2 * besselK0 (k * dist c c'))) +
        32 * N * ε * besselP (k * dist c c') := by linarith
    _ = (2 * C₃ + 240 * Real.pi * Real.exp 2 + 32) * (1 + N) * ε *
          (besselK0 (k * dist c c') + besselP (k * dist c c')) -
        (2 * C₃ * (1 + N) * ε * besselK0 (k * dist c c') +
          (240 * Real.pi * Real.exp 2 + 32) * (ε * (besselK0 (k * dist c c') +
            besselP (k * dist c c'))) +
          240 * Real.pi * Real.exp 2 * N * ε * besselP (k * dist c c') +
          32 * N * ε * besselK0 (k * dist c c')) := by ring
    _ ≤ _ := by
        have : 0 ≤ 32 * N * ε * besselK0 (k * dist c c') := by positivity
        linarith

/-- The derivative of the coupling splits into the three couplings
`∬ ∂u K₀ v + ∬ u K₀ ∂v − ∬ u P v`. -/
lemma couplingDeriv_eq {k B : ℝ} {u v du dv F : Plane → ℝ} (hk : 0 ≤ k)
    (hum : Measurable u) (hvm : Measurable v) (hdvm : Measurable dv)
    (hb : ∀ y, |u y| ≤ F y ∧ |v y| ≤ F y ∧ |dv y| ≤ F y) (hFi : Integrable F)
    (hpot : ∀ y, Integrable fun w => besselK0 (k * dist y w) * F w)
    (hpotB : ∀ y, ∫ w, besselK0 (k * dist y w) * F w ≤ B) :
    couplingDeriv k u v du dv = couplingK (fun ρ => besselK0 (k * ρ)) du v +
      couplingK (fun ρ => besselK0 (k * ρ)) u dv - couplingK (fun ρ => besselP (k * ρ)) u v := by
  have hF0 : ∀ y, 0 ≤ F y := fun y => (abs_nonneg _).trans (hb y).1
  have hK0 : ∀ y w : Plane, 0 ≤ besselK0 (k * dist y w) := fun y w =>
    LTFixedRank.besselK0_nonneg _
  have hP0 : ∀ y w : Plane, 0 ≤ besselP (k * dist y w) := fun y w =>
    besselP_nonneg (by positivity)
  have hP1 : ∀ y w : Plane, besselP (k * dist y w) ≤ 1 := fun y w =>
    besselP_le_one' (by positivity)
  have hI1 : ∀ y, Integrable fun w => besselK0 (k * dist y w) * dv w := fun y =>
    (hpot y).mono' ((measurable_besselK0_dist k y).mul hdvm).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 y w)]
        exact mul_le_mul_of_nonneg_left (hb w).2.2 (hK0 y w))
  have hPv : ∀ y w, besselP (k * dist y w) * |v w| ≤ F w := fun y w =>
    (mul_le_of_le_one_left (abs_nonneg _) (hP1 y w)).trans (hb w).2.1
  have hI2 : ∀ y, Integrable fun w => besselP (k * dist y w) * v w := fun y =>
    hFi.mono' ((measurable_besselP_dist k y).mul hvm).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP0 y w)]
        exact hPv y w)
  have hm1 : Measurable fun y => ∫ w, besselK0 (k * dist y w) * dv w := by
    have : Measurable (Function.uncurry fun (y w : Plane) => besselK0 (k * dist y w) * dv w) :=
      (LTFixedRank.measurable_besselK0.comp (measurable_const.mul
        (measurable_fst.dist measurable_snd))).mul (hdvm.comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hm2 : Measurable fun y => ∫ w, besselP (k * dist y w) * v w := by
    have : Measurable (Function.uncurry fun (y w : Plane) => besselP (k * dist y w) * v w) :=
      (measurable_besselP.comp (measurable_const.mul
        (measurable_fst.dist measurable_snd))).mul (hvm.comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hb1 : ∀ y, |∫ w, besselK0 (k * dist y w) * dv w| ≤ B := fun y =>
    calc |∫ w, besselK0 (k * dist y w) * dv w| ≤ ∫ w, |besselK0 (k * dist y w) * dv w| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w, besselK0 (k * dist y w) * F w :=
          integral_mono (hI1 y).abs (hpot y) fun w => by
            rw [abs_mul, abs_of_nonneg (hK0 y w)]
            exact mul_le_mul_of_nonneg_left (hb w).2.2 (hK0 y w)
      _ ≤ B := hpotB y
  have hb2 : ∀ y, |∫ w, besselP (k * dist y w) * v w| ≤ ∫ w, F w := fun y =>
    calc |∫ w, besselP (k * dist y w) * v w| ≤ ∫ w, |besselP (k * dist y w) * v w| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w, F w :=
          integral_mono (hI2 y).abs hFi fun w => by
            rw [abs_mul, abs_of_nonneg (hP0 y w)]
            exact hPv y w
  have hO1 : Integrable fun y => u y * ∫ w, besselK0 (k * dist y w) * dv w :=
    (hFi.mul_const B).mono' (hum.mul hm1).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb y).1 (hb1 y) (abs_nonneg _) (hF0 y))
  have hO2 : Integrable fun y => u y * ∫ w, besselP (k * dist y w) * v w :=
    (hFi.mul_const (∫ w, F w)).mono' (hum.mul hm2).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb y).1 (hb2 y) (abs_nonneg _) (hF0 y))
  unfold couplingDeriv couplingK
  beta_reduce
  rw [add_sub_assoc, ← integral_sub hO1 hO2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_sub (hI1 y) (hI2 y), mul_sub]

end PairEntry

end LTSmallExp.Comparison
