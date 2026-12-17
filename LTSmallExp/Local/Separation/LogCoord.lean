import LTSmallExp.Local.Separation.Drop

/-!
# The logarithmic coordinate `v = log k²` (paper, lines 914–937)

In the coordinate `v = 2 log k` the measure `d(k^{2g})` becomes `g e^{gv} dv` (`dkr_exp_half`).
Consequences used for the cost of the rank-one penalty:

* `volume_le_of_dkr_sub_le`: if `0 ≤ F ≤ N` and `∫ (N - F) d(k^{2g}) ≤ Λ` over
  `(e^{A/2}, e^{B/2}]`, the set of `v ∈ (A, B]` with `F(e^{v/2}) ≤ N - 1` has measure at most
  `Λ / (g e^{gA})`;
* `dkr_le_of_vanish`: if `0 ≤ φ ≤ 1` and `φ(e^{v/2}) = 0` for `v ∈ (a, v₀]` outside a set `E`,
  then `∫_0^{e^{v₀/2}} φ d(k^{2g}) ≤ e^{ga} + g |E|` (for `a ≤ v₀ ≤ 0`);
* `measurable_dropPen_exp_half`: `v ↦ ξ(e^{v/2})` is a difference of antitone functions.
-/

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

theorem image_exp_half_Ioc (A B : ℝ) :
    (fun v : ℝ => Real.exp (v / 2)) '' Ioc A B = Ioc (Real.exp (A / 2)) (Real.exp (B / 2)) := by
  ext k
  constructor
  · rintro ⟨v, ⟨hAv, hvB⟩, rfl⟩
    exact ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have hk : 0 < k := (Real.exp_pos _).trans h1
    refine ⟨2 * Real.log k, ⟨?_, ?_⟩, ?_⟩
    · have := Real.log_lt_log (Real.exp_pos _) h1
      rw [Real.log_exp] at this
      linarith
    · have := Real.log_le_log hk h2
      rw [Real.log_exp] at this
      linarith
    · show Real.exp (2 * Real.log k / 2) = k
      rw [show 2 * Real.log k / 2 = Real.log k by ring, Real.exp_log hk]

theorem hasDerivAt_exp_half (v : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (v / 2) / 2) v := by
  have h := (Real.hasDerivAt_exp (v / 2)).comp v ((hasDerivAt_id v).div_const 2)
  convert h using 1
  simp only [id, Function.comp_def]
  ring

theorem injective_exp_half : Function.Injective fun v : ℝ => Real.exp (v / 2) := fun u v h => by
  have := Real.exp_injective h
  linarith

theorem abs_deriv_mul_weight (g v : ℝ) :
    |Real.exp (v / 2) / 2| * (2 * g * Real.exp (v / 2) ^ (2 * g - 1)) =
      g * Real.exp (g * v) := by
  rw [abs_of_pos (by positivity), ← Real.exp_mul,
    show g * v = v / 2 + v / 2 * (2 * g - 1) by ring, Real.exp_add]
  ring

/-- **The logarithmic coordinate**: `∫_{(e^{A/2}, e^{B/2}]} F d(k^{2g}) =
∫_{(A, B]} F(e^{v/2}) g e^{gv} dv`. -/
theorem dkr_exp_half (g : ℝ) (F : ℝ → ℝ) (A B : ℝ) :
    dkr (2 * g) F (Real.exp (A / 2)) (Real.exp (B / 2)) =
      ∫ v in Ioc A B, F (Real.exp (v / 2)) * (g * Real.exp (g * v)) := by
  unfold dkr
  rw [← image_exp_half_Ioc, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun v _ => (hasDerivAt_exp_half v).hasDerivWithinAt) injective_exp_half.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
  simp only [smul_eq_mul]
  rw [← abs_deriv_mul_weight g v]
  ring

/-- The positive dimension of `B_Z(e^{v/2}) - Q` decreases in `v`. -/
theorem antitone_posDim_exp_half {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z)
    {Q : L2 →L[ℝ] L2} (hQ : ∀ u, 0 ≤ ⟪Q u, u⟫) (W : Submodule ℝ L2) :
    Antitone fun v : ℝ => ((posDim (bsMul Z (Real.exp (v / 2)) - Q) W).toNat : ℝ) :=
  fun v v' hvv' => Nat.cast_le.2 (ENat.toNat_le_toNat
    (posDim_bsMul_sub_anti hg hZ Q (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)) W)
    (posDim_bsMul_sub_lt_top hg hZ (Real.exp_pos _) hQ W).ne)

theorem measurable_dropPen_exp_half {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z)
    {m : ℕ} (b : ℝ) (x : Fin m → Plane) (J : Finset (Fin m)) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ c, 0 ≤ c ⬝ᵥ (P *ᵥ c)) :
    Measurable fun v : ℝ => dropPen g b Z x J P (Real.exp (v / 2)) := by
  have hQ := inner_penalty_nonneg hg.le hP (chargeVec g b Z x)
  exact (antitone_posDim_exp_half hg hZ hQ ⊤).measurable.sub
    (antitone_posDim_exp_half hg hZ hQ _).measurable

/-- **A deficit of the integrand costs measure**: if `0 ≤ F ≤ N` and
`∫_{(e^{A/2}, e^{B/2}]} (N - F) d(k^{2g}) ≤ Λ`, the set of `v ∈ (A, B]` with `F(e^{v/2}) ≤ N - 1`
has measure at most `Λ / (g e^{gA})`. -/
theorem volume_le_of_dkr_sub_le {g : ℝ} (hg : 0 < g) {F : ℝ → ℝ} {N Λ A B : ℝ}
    (hFm : Measurable fun v : ℝ => F (Real.exp (v / 2)))
    (hF0 : ∀ k, 0 < k → 0 ≤ F k) (hFN : ∀ k, 0 < k → F k ≤ N)
    (hΛ : dkr (2 * g) (fun k => N - F k) (Real.exp (A / 2)) (Real.exp (B / 2)) ≤ Λ) :
    volume {v | v ∈ Ioc A B ∧ F (Real.exp (v / 2)) ≤ N - 1} ≤
      ENNReal.ofReal (Λ / (g * Real.exp (g * A))) := by
  set S := {v | v ∈ Ioc A B ∧ F (Real.exp (v / 2)) ≤ N - 1} with hS
  have hSm : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_le hFm measurable_const)
  have hSsub : S ⊆ Ioc A B := fun v hv => hv.1
  have hSfin : volume S ≠ ⊤ := ((measure_mono hSsub).trans_lt measure_Ioc_lt_top).ne
  have hc0 : 0 < g * Real.exp (g * A) := mul_pos hg (Real.exp_pos _)
  have hN0 : 0 ≤ N := (hF0 1 one_pos).trans (hFN 1 one_pos)
  rw [dkr_exp_half] at hΛ
  set G : ℝ → ℝ := fun v => (N - F (Real.exp (v / 2))) * (g * Real.exp (g * v)) with hG
  have hGm : Measurable G :=
    (measurable_const.sub hFm).mul (measurable_const.mul (measurable_const.mul measurable_id).exp)
  have hGint : IntegrableOn G (Ioc A B) := by
    refine Measure.integrableOn_of_bounded (M := N * (g * Real.exp (g * B)))
      measure_Ioc_lt_top.ne hGm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_)
    have h1 : 0 ≤ N - F (Real.exp (v / 2)) := by linarith [hFN _ (Real.exp_pos (v / 2))]
    have h2 : N - F (Real.exp (v / 2)) ≤ N := by linarith [hF0 _ (Real.exp_pos (v / 2))]
    have h3 : g * Real.exp (g * v) ≤ g * Real.exp (g * B) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.2 hg.le)) hg.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (by positivity))]
    exact mul_le_mul h2 h3 (by positivity) hN0
  have hind : ∀ v ∈ Ioc A B, S.indicator (fun _ => g * Real.exp (g * A)) v ≤ G v := by
    intro v hv
    have h1 : 0 ≤ N - F (Real.exp (v / 2)) := by linarith [hFN _ (Real.exp_pos (v / 2))]
    by_cases hvS : v ∈ S
    · rw [indicator_of_mem hvS]
      have h2 : 1 ≤ N - F (Real.exp (v / 2)) := by linarith [hvS.2]
      have h3 : g * Real.exp (g * A) ≤ g * Real.exp (g * v) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.1.le hg.le)) hg.le
      show g * Real.exp (g * A) ≤ (N - F (Real.exp (v / 2))) * (g * Real.exp (g * v))
      nlinarith [Real.exp_pos (g * v)]
    · rw [indicator_of_notMem hvS]
      exact mul_nonneg h1 (by positivity)
  have hint : IntegrableOn (S.indicator fun _ => g * Real.exp (g * A)) (Ioc A B) :=
    (integrable_const _).indicator hSm
  have h1 := setIntegral_mono_on hint hGint measurableSet_Ioc hind
  rw [integral_indicator_const _ hSm, measureReal_restrict_apply hSm, inter_eq_left.2 hSsub,
    smul_eq_mul] at h1
  have h3 : volume.real S ≤ Λ / (g * Real.exp (g * A)) := by
    rw [le_div_iff₀ hc0]
    exact h1.trans hΛ
  calc volume S = ENNReal.ofReal (volume.real S) := (ENNReal.ofReal_toReal hSfin).symm
    _ ≤ ENNReal.ofReal (Λ / (g * Real.exp (g * A))) := ENNReal.ofReal_le_ofReal h3

/-- **The cost of an integrand vanishing off a small set**: if `0 ≤ φ ≤ 1` on `(0, ∞)` and
`φ(e^{v/2}) = 0` for `v ∈ (a, v₀]` outside `E`, then
`∫_0^{e^{v₀/2}} φ d(k^{2g}) ≤ e^{ga} + g |E|`. -/
theorem dkr_le_of_vanish {g : ℝ} (hg : 0 < g) {φ : ℝ → ℝ} (hφ0 : ∀ k, 0 < k → 0 ≤ φ k)
    (hφ1 : ∀ k, 0 < k → φ k ≤ 1) {a v₀ : ℝ} (hav : a ≤ v₀) (hv₀ : v₀ ≤ 0) {E : Set ℝ}
    (hE : MeasurableSet E) (hEfin : volume E ≠ ⊤)
    (hvan : ∀ v ∈ Ioc a v₀, v ∉ E → φ (Real.exp (v / 2)) = 0) :
    dkr (2 * g) φ 0 (Real.exp (v₀ / 2)) ≤ Real.exp (g * a) + g * volume.real E := by
  have hρ : 0 < 2 * g := by linarith
  have hRHS : 0 ≤ Real.exp (g * a) + g * volume.real E := by positivity
  by_cases hint : IntegrableOn (fun k => φ k * (2 * g * k ^ (2 * g - 1)))
    (Ioc 0 (Real.exp (v₀ / 2)))
  swap
  · unfold dkr
    rw [integral_undef hint]
    exact hRHS
  have hk₁ : (0 : ℝ) ≤ Real.exp (a / 2) := (Real.exp_pos _).le
  have hk₁₀ : Real.exp (a / 2) ≤ Real.exp (v₀ / 2) := Real.exp_le_exp.2 (by linarith)
  have hint₁ := hint.mono_set (Ioc_subset_Ioc_right hk₁₀)
  rw [dkr_split hk₁ hk₁₀ hint₁ (hint.mono_set (Ioc_subset_Ioc_left hk₁))]
  have hw1 : IntegrableOn (fun k : ℝ => (fun _ => (1 : ℝ)) k * (2 * g * k ^ (2 * g - 1)))
      (Ioc 0 (Real.exp (a / 2))) := by
    have := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.exp (a / 2))
      (by linarith : -1 < 2 * g - 1)).const_mul (2 * g)).1
    simpa using this
  have hA : dkr (2 * g) φ 0 (Real.exp (a / 2)) ≤ Real.exp (g * a) := by
    have h := dkr_mono (h := fun _ => (1 : ℝ)) hρ le_rfl hint₁ hw1 fun k hk => hφ1 k hk.1
    rw [dkr_const hρ hk₁, Real.zero_rpow hρ.ne', ← Real.exp_mul] at h
    calc dkr (2 * g) φ 0 (Real.exp (a / 2)) ≤ 1 * (Real.exp (a / 2 * (2 * g)) - 0) := h
      _ = Real.exp (g * a) := by rw [one_mul, sub_zero]; congr 1; ring
  have hB : dkr (2 * g) φ (Real.exp (a / 2)) (Real.exp (v₀ / 2)) ≤ g * volume.real E := by
    rw [dkr_exp_half]
    have hnn : ∀ v ∈ Ioc a v₀, 0 ≤ φ (Real.exp (v / 2)) * (g * Real.exp (g * v)) :=
      fun v _ => mul_nonneg (hφ0 _ (Real.exp_pos _)) (by positivity)
    have hle : ∀ v ∈ Ioc a v₀,
        φ (Real.exp (v / 2)) * (g * Real.exp (g * v)) ≤ E.indicator (fun _ => g) v := by
      intro v hv
      by_cases hvE : v ∈ E
      · rw [indicator_of_mem hvE]
        have h1 : Real.exp (g * v) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hg.le (hv.2.trans hv₀))
        have h2 := hφ1 _ (Real.exp_pos (v / 2))
        have h3 := hφ0 _ (Real.exp_pos (v / 2))
        calc φ (Real.exp (v / 2)) * (g * Real.exp (g * v)) ≤ 1 * (g * 1) :=
              mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hg.le) (by positivity) zero_le_one
          _ = g := by ring
      · rw [indicator_of_notMem hvE, hvan v hv hvE, zero_mul]
    have hIint : IntegrableOn (E.indicator fun _ => g) (Ioc a v₀) :=
      (integrable_const _).indicator hE
    calc ∫ v in Ioc a v₀, φ (Real.exp (v / 2)) * (g * Real.exp (g * v))
        ≤ ∫ v in Ioc a v₀, E.indicator (fun _ => g) v :=
          integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc hnn) hIint
            (ae_restrict_of_forall_mem measurableSet_Ioc hle)
      _ = volume.real (E ∩ Ioc a v₀) * g := by
          rw [integral_indicator_const _ hE, measureReal_restrict_apply hE, smul_eq_mul]
      _ ≤ g * volume.real E := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hEfin) hg.le
  linarith

end LTSmallExp.Local
