import LTSmallExp.Disks.EmptyCount
import LTSmallExp.Disks.EmptyCut
import LTSmallExp.Disks.EmptyAsymp
import LTSmallExp.Disks.Modes
import LTSmallExp.Disks.LamCrude
import LTFixedRank.Scalar.UpperBound

/-!
# Lemma `empty`: the step (paper, lines 345–369)

Let `E = B(x, a)` with `t ≤ a ≤ 5t/4`, `X = Z 1_E`, `0 < h ≤ 1/2`, `η > 0`, and

    U = η⁻¹ (U_D + U_Λ),   U_D = 1_E (∫_{B̄(x, a - ht)} X) 17 h⁻³ t⁻² e^{-hm/5}

with the layer density `U_Λ` of `X` of width `ht` (`emptyDens`).

* `negCount_le_empty`: if `‖B_X(k')‖ ≤ β` for `k' ∈ [1/t, 1]`, `t ≥ 1`, and
  `β + ∫ X ≤ 1 - η`, then for `0 < k < 1`, `N_Z(k) ≤ N_{Z 1_{Eᶜ} + U}(k) + 2m + 1`: the charge
  and the angular modes `j < m` on the circle of radius `a - ht/4` are the conditions, the
  neutral gap gives the inner form, and `∫ X ψ² ≤ η ∫ U ψ²` is `integral_mul_sq_le_density`.
* `isPot_emptyDens`: if `∫_Λ X(y) (1 - 2g) l(y)^{-2g} dy ≤ B`, `U` is a potential with
  `∫ U^{1+g} ≤ 4 η^{-(1+g)} (c_D^{1+g} π a² + 4 (∫ X)^g B)`, `c_D` the value of `U_D` on `E`.
* `norm_bsMul_core_ball_le`: if `B(x, 4t) ∩ K = ∅` and `a + g⁴ ≤ 4t`, then
  `‖B_{X 1_{B(y, g⁴)}}(1)‖ ≤ 1 - α` for every `y`.
* `deep_term_le`, `layer_term_le`: for `L = log(1/g)`, `h = L^{-4}`, `m ≥ L^6` and
  `∫ X ≤ N₀ L^{10} g`, the two parts of `∫ U^{1+g}` are `O(N₀ g / L²)` and `O(N₀ L^6 g)`.
* `empty_step`: for every `N₀ > 0` and small `g`: if `1 ≤ t ≤ R_*`, `B(x, 4t) ∩ K = ∅` and
  `∫_{B(x, 5t/4)} Z ≤ N₀ A' g`, then `∫_{B(x,t)} Z ≤ A' g`, `A' = log(1/g)^{10}`. Otherwise,
  with `h = L^{-4}`, `m = ⌈L^6⌉`, `η = 1/(2L)` and the cut radius `a` of `exists_cut`, the gap
  holds by `norm_bsMul_le_log`, and `price_le_empty` gives
  `c L^{10} ≤ (λ - ε) 𝒫(X) ≤ 2m + 1 + C N₀ L^7`, which fails for small `g`.
-/

open MeasureTheory Metric Real Filter
open scoped Topology ENNReal Laplacian

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul negCount L2 L1)
open LTSmallExp.Trace (circlePt)

/-- The density `U = η⁻¹ (U_D + U_Λ)` of lemma `empty` for `X = Z 1_{B(x,a)}`. -/
def emptyDens (Z : Plane → ℝ) (x : Plane) (a t h η : ℝ) (m : ℕ) (y : Plane) : ℝ :=
  η⁻¹ * ((ball x a).indicator (fun _ => (∫ z in closedBall x (a - h * t), core Z x a z) *
      (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) y +
    (layerDens (core Z x a) x a (h * t) y).toReal)

/-- `U` vanishes off `B(x, a)`. -/
theorem emptyDens_eq_zero (Z : Plane → ℝ) {x : Plane} {a : ℝ} (t h η : ℝ) (m : ℕ) {y : Plane}
    (hy : y ∉ ball x a) : emptyDens Z x a t h η m y = 0 := by
  simp [emptyDens, Set.indicator_of_notMem hy, layerDens_eq_zero _ hy]

/-- **The count of lemma `empty`** (paper, lines 353–366). -/
theorem negCount_le_empty {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : IsPot g Z) {x : Plane}
    {a t h η β : ℝ} (m : ℕ) (ht1 : 1 ≤ t) (hta : t ≤ a) (hat : a ≤ 5 / 4 * t) (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) (hη : 0 < η)
    (hβ : ∀ k', 1 / t ≤ k' → k' ≤ 1 → ‖bsMul (core Z x a) k'‖ ≤ β)
    (hβη : β + ∫ y, core Z x a y ≤ 1 - η) (hXi : Integrable (core Z x a))
    (hU : IsPot g (emptyDens Z x a t h η m)) {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    negCount Z k ≤ negCount (rulePot ((ball x a)ᶜ.indicator Z) (emptyDens Z x a t h η m) 0) k +
      (m + m + 1 : ℕ) := by
  have ht : 0 < t := by linarith
  have hEm : MeasurableSet (ball x a) := measurableSet_ball
  have hY : IsPot g ((ball x a)ᶜ.indicator Z) := hZ.indicator hEm.compl
  refine negCount_le_of_modes hg hZ hU x a (a - h * t / 4) hk m hη (fun φ hneu => ?_)
    (fun φ hmodes => ?_)
  · have h1 := neutral_gap hg hZ (k₀ := 1 / t) (by positivity)
      (by rw [div_le_one ht]; exact ht1) (by rw [mul_one_div, div_le_iff₀ ht]; linarith) hXi hβ
      hk hk1 φ hneu
    have hN : 0 ≤ ∫ y, (ball x a).indicator φ y ^ 2 := integral_nonneg fun y => sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_right hβη hN)
  · set s : Plane → ℝ := fun z => √((ball x a)ᶜ.indicator Z z) *
      restrictL2 (ball x a)ᶜ measurableSet_ball.compl φ z with hs
    have hsm : MemLp s (ENNReal.ofReal (2 * (1 + g) / (2 + g))) volume :=
      memLp_sqrt_pot_mul hg hY (Lp.memLp _)
    have hr := one_lt_pot_exponent hg
    have hs0 : ∀ z ∈ ball x a, s z = 0 := fun z hz => by
      simp only [hs, Set.indicator_of_notMem (show z ∉ (ball x a)ᶜ from fun h => h hz),
        Real.sqrt_zero, zero_mul]
    obtain ⟨hψ, hΔ⟩ := contDiffOn_srcPot hk hr hsm isOpen_ball hs0
    have hc := continuous_srcPot hk hr hsm
    obtain ⟨M, hM⟩ := srcPot_bounded hk hr hsm
    have hX := isPot_core hZ x a
    have hXE : ∀ y, y ∉ ball x a → core Z x a y = 0 := fun y hy => Set.indicator_of_notMem hy Z
    have hd := integral_mul_sq_le_density hc hM ht hta hat hh hh2 hψ hΔ hmodes hX.measurable
      hX.nonneg hXi hXE
    have e : η * ∫ y, emptyDens Z x a t h η m y * srcPot k s y ^ 2 =
        ∫ y, ((ball x a).indicator (fun _ => (∫ z in closedBall x (a - h * t), core Z x a z) *
          (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) y +
          (layerDens (core Z x a) x a (h * t) y).toReal) * srcPot k s y ^ 2 := by
      rw [← integral_const_mul]
      congr 1
      funext y
      simp only [emptyDens]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
    rw [e]
    exact hd

/-- **The density is a potential**, with `∫ U^{1+g} ≤ 4 η^{-(1+g)} (c_D^{1+g} π a² +
4 (∫ X)^g B)` when `∫_Λ X(y) (1 - 2g) l(y)^{-2g} dy ≤ B`. -/
theorem isPot_emptyDens {g : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) {Z : Plane → ℝ} (hZ : IsPot g Z)
    {x : Plane} {a t h η B : ℝ} (m : ℕ) (ha : 0 ≤ a) (hh : 0 < h) (ht : 0 < t) (hη : 0 < η)
    (hXi : Integrable (core Z x a)) (hB : 0 ≤ B)
    (hJ : ∫⁻ y, ENNReal.ofReal ((layer x a (h * t)).indicator (core Z x a) y) *
        ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) ≤ ENNReal.ofReal B) :
    IsPot g (emptyDens Z x a t h η m) ∧
      ∫ y, emptyDens Z x a t h η m y ^ (1 + g) ≤
        4 * η⁻¹ ^ (1 + g) * (((∫ z in closedBall x (a - h * t), core Z x a z) *
          (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) ^ (1 + g) * (π * a ^ 2) +
          4 * (∫ y, core Z x a y) ^ g * B) := by
  have hX := isPot_core hZ x a
  set cD := (∫ z in closedBall x (a - h * t), core Z x a z) *
    (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5))) with hcD
  have hcD0 : 0 ≤ cD :=
    mul_nonneg (setIntegral_nonneg measurableSet_closedBall fun z _ => hX.nonneg z)
      (by positivity)
  obtain ⟨hULp, hULi⟩ := layerDens_rpow_le hX.measurable hX.nonneg hXi x hg hg4 hB hJ
  have hUDp : MemLp ((ball x a).indicator fun _ => cD) (ENNReal.ofReal (1 + g)) volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet cD
      (Or.inr measure_ball_lt_top.ne)
  have hUD0 : ∀ y, 0 ≤ (ball x a).indicator (fun _ => cD) y :=
    fun y => Set.indicator_nonneg (fun _ _ => hcD0) y
  have hUL0 : ∀ y, 0 ≤ (layerDens (core Z x a) x a (h * t) y).toReal :=
    fun y => ENNReal.toReal_nonneg
  have hUDm : Measurable ((ball x a).indicator fun _ => cD) :=
    measurable_const.indicator measurableSet_ball
  have hULm : Measurable fun y => (layerDens (core Z x a) x a (h * t) y).toReal :=
    (measurable_layerDens hX.measurable x a (h * t)).ennreal_toReal
  have hpot : IsPot g (emptyDens Z x a t h η m) :=
    ⟨measurable_const.mul (hUDm.add hULm),
      fun y => mul_nonneg (inv_nonneg.2 hη.le) (add_nonneg (hUD0 y) (hUL0 y)),
      (hUDp.add hULp).const_mul η⁻¹⟩
  refine ⟨hpot, ?_⟩
  have hUpi : Integrable fun y => emptyDens Z x a t h η m y ^ (1 + g) := by
    have := integrable_rpow_p hg hpot.nonneg hpot.memLp
    simpa [LTFixedRank.Exps.p] using this
  have hUDpi : Integrable fun y => (ball x a).indicator (fun _ => cD) y ^ (1 + g) := by
    have := integrable_rpow_p hg hUD0 hUDp
    simpa [LTFixedRank.Exps.p] using this
  have hULpi : Integrable fun y => (layerDens (core Z x a) x a (h * t) y).toReal ^ (1 + g) := by
    have := integrable_rpow_p hg hUL0 hULp
    simpa [LTFixedRank.Exps.p] using this
  have hpt : ∀ y, emptyDens Z x a t h η m y ^ (1 + g) ≤
      4 * η⁻¹ ^ (1 + g) * ((ball x a).indicator (fun _ => cD) y ^ (1 + g) +
        (layerDens (core Z x a) x a (h * t) y).toReal ^ (1 + g)) := by
    intro y
    simp only [emptyDens]
    rw [mul_rpow (inv_nonneg.2 hη.le) (add_nonneg (hUD0 y) (hUL0 y))]
    have h1 := add_rpow_le_four (hUD0 y) (hUL0 y) (by linarith : (0 : ℝ) ≤ 1 + g)
      (by linarith : 1 + g ≤ 2)
    have h0 : 0 ≤ η⁻¹ ^ (1 + g) := rpow_nonneg (inv_nonneg.2 hη.le) _
    nlinarith
  have hUDint : ∫ y, (ball x a).indicator (fun _ => cD) y ^ (1 + g) =
      cD ^ (1 + g) * (π * a ^ 2) := by
    have e : (fun y => (ball x a).indicator (fun _ => cD) y ^ (1 + g)) =
        (ball x a).indicator (fun _ => cD ^ (1 + g)) := by
      funext y
      by_cases hy : y ∈ ball x a
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
          zero_rpow (by linarith : (1 + g) ≠ 0)]
    rw [e, integral_indicator measurableSet_ball, setIntegral_const,
      volume_real_ball_eq_pi_mul_sq x ha, smul_eq_mul, mul_comm]
  calc ∫ y, emptyDens Z x a t h η m y ^ (1 + g)
      ≤ ∫ y, 4 * η⁻¹ ^ (1 + g) * ((ball x a).indicator (fun _ => cD) y ^ (1 + g) +
        (layerDens (core Z x a) x a (h * t) y).toReal ^ (1 + g)) :=
        integral_mono hUpi ((hUDpi.add hULpi).const_mul _) hpt
    _ = 4 * η⁻¹ ^ (1 + g) * ((∫ y, (ball x a).indicator (fun _ => cD) y ^ (1 + g)) +
        ∫ y, (layerDens (core Z x a) x a (h * t) y).toReal ^ (1 + g)) := by
        rw [integral_const_mul, integral_add hUDpi hULpi]
    _ ≤ 4 * η⁻¹ ^ (1 + g) * (cD ^ (1 + g) * (π * a ^ 2) +
          4 * (∫ y, core Z x a y) ^ g * B) := by
        rw [hUDint]
        have h0 : 0 ≤ η⁻¹ ^ (1 + g) := rpow_nonneg (inv_nonneg.2 hη.le) _
        gcongr

/-- **Centers near the disk miss `K`**: `‖B_{X 1_{B(y,g⁴)}}(1)‖ ≤ 1 - α` for `X = Z 1_{B(x,a)}`
when `B(x, 4t) ∩ K = ∅` and `a + g⁴ ≤ 4t`. -/
theorem norm_bsMul_core_ball_le {g : ℝ} (hg : 0 < g) (hα : alpha g ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {x : Plane} {a t : ℝ} (hat : a + g ^ 4 ≤ 4 * t)
    (hK : Disjoint (ball x (4 * t)) (wellSet g Z)) (y : Plane) :
    ‖bsMul ((ball y (g ^ 4)).indicator (core Z x a)) 1‖ ≤ 1 - alpha g := by
  by_cases hy : dist y x < 4 * t
  · have hyK : y ∉ wellSet g Z := Set.disjoint_left.1 hK (mem_ball.2 hy)
    have hlt : ‖bsMul (core Z y (g ^ 4)) 1‖ < 1 - alpha g := not_le.1 hyK
    refine (norm_bsMul_mono hg ((isPot_core hZ x a).indicator measurableSet_ball)
      (isPot_core hZ y (g ^ 4)) (fun z => ?_) one_pos).trans hlt.le
    simp only [core]
    by_cases hz : z ∈ ball y (g ^ 4)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      exact Set.indicator_le_self' (fun z _ => hZ.nonneg z) z
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  · have h0 : (ball y (g ^ 4)).indicator (core Z x a) = 0 := by
      funext z
      by_cases hz : z ∈ ball y (g ^ 4)
      · rw [Set.indicator_of_mem hz, core, Set.indicator_of_notMem]
        · rfl
        intro hzx
        apply hy
        have := dist_triangle y z x
        rw [mem_ball] at hz hzx
        rw [dist_comm] at hz
        linarith
      · rw [Set.indicator_of_notMem hz]
        rfl
    rw [h0, LTFixedRank.Cells.bsMul_eq_zero_of_ae (Filter.EventuallyEq.refl _ _), norm_zero]
    linarith

/-! ### The bookkeeping of the step -/

/-- The deep part: with `h = L^{-4}`, `m ≥ L^6`, `I ≤ N₀ L^{10} g` and `17 N₀ L^{22} g ≤ 1`,
`(I 17 h⁻³ t⁻² e^{-hm/5})^{1+g} π a² ≤ 85 · 12! · 5^{12} N₀ g / L²` for `t ≤ a ≤ 5t/4`. -/
theorem deep_term_le {N₀ g L h t a I : ℝ} {m : ℕ} (hN₀ : 0 < N₀) (hg : 0 < g) (hL1 : 1 ≤ L)
    (hh : h = 1 / L ^ 4) (hm : L ^ 6 ≤ m) (ht1 : 1 ≤ t) (hta : t ≤ a) (hat : a ≤ 5 / 4 * t)
    (hI0 : 0 ≤ I) (hI : I ≤ N₀ * (L ^ 10 * g)) (hsmall : 17 * N₀ * (L ^ 22 * g) ≤ 1) :
    (I * (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) ^ (1 + g) * (π * a ^ 2) ≤
      85 * (Nat.factorial 12 : ℝ) * 5 ^ 12 * N₀ * g / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  set E := Real.exp (-(h * m / 5)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hhm : L ^ 2 ≤ h * m := by
    rw [hh, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc (L ^ 2 * L ^ 4 : ℝ) = L ^ 6 := by ring
      _ ≤ (m : ℝ) := hm
  have hE1 : E ≤ (Nat.factorial 12 : ℝ) * 5 ^ 12 / L ^ 24 := by
    have h1 : E ≤ Real.exp (-(L ^ 2 / 5)) := Real.exp_le_exp.2 (by linarith)
    have h2 := exp_neg_le_pow (by positivity : 0 < L ^ 2 / 5)
    refine h1.trans (h2.trans (le_of_eq ?_))
    field_simp
  have hE1' : E ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ h * m := by rw [hh]; positivity
    linarith)
  have hh3 : 17 / (h ^ 3 * t ^ 2) = 17 * L ^ 12 / t ^ 2 := by
    rw [hh]
    field_simp
  set c := I * (17 / (h ^ 3 * t ^ 2) * E) with hc
  have hc0 : 0 ≤ c := by rw [hc, hh3]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, hh3]
    have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
    have h1 : 17 * L ^ 12 / t ^ 2 ≤ 17 * L ^ 12 := div_le_self (by positivity) ht2
    calc I * (17 * L ^ 12 / t ^ 2 * E) ≤ (N₀ * (L ^ 10 * g)) * (17 * L ^ 12 * 1) := by
          gcongr
      _ = 17 * N₀ * (L ^ 22 * g) := by ring
      _ ≤ 1 := hsmall
  have hcp : c ^ (1 + g) ≤ c := by
    rw [Real.rpow_add' hc0 (by linarith), Real.rpow_one]
    exact mul_le_of_le_one_right hc0 (Real.rpow_le_one hc0 hc1 hg.le)
  have ha2 : π * a ^ 2 ≤ 5 * t ^ 2 := by
    have h1 : a ^ 2 ≤ (5 / 4 * t) ^ 2 := pow_le_pow_left₀ (by linarith) hat 2
    have h2 := Real.pi_lt_d2
    nlinarith [sq_nonneg t]
  calc c ^ (1 + g) * (π * a ^ 2) ≤ c * (5 * t ^ 2) :=
        mul_le_mul hcp ha2 (by positivity) hc0
    _ = I * E * (85 * L ^ 12) := by
        rw [hc, hh3]
        field_simp
        ring
    _ ≤ (N₀ * (L ^ 10 * g)) * ((Nat.factorial 12 : ℝ) * 5 ^ 12 / L ^ 24) * (85 * L ^ 12) := by
        gcongr
    _ = 85 * (Nat.factorial 12 : ℝ) * 5 ^ 12 * N₀ * g / L ^ 2 := by
        field_simp

/-- The layer part: `4 X^g (4/t) (ht)^{1-2g} N₀ L^{10} g ≤ 144 N₀ L^6 g` for `h = L^{-4}`,
`L^4 ≤ 1/g`, `0 ≤ X ≤ 1`. -/
theorem layer_term_le {N₀ g L h t IX : ℝ} (hN₀ : 0 < N₀) (hg : 0 < g) (hL1 : 1 ≤ L)
    (hh : h = 1 / L ^ 4) (hLg : L ^ 4 ≤ 1 / g) (ht1 : 1 ≤ t) (hIX0 : 0 ≤ IX) (hIX1 : IX ≤ 1) :
    4 * IX ^ g * (4 / t * (h * t) ^ (1 - 2 * g) * (N₀ * (L ^ 10 * g))) ≤
      144 * N₀ * L ^ 6 * g := by
  have hL0 : 0 < L := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhg : 1 / h ≤ 1 / g := by rw [hh, one_div_one_div]; exact hLg
  have h1 := layer_scale_le hg hh0 hhg ht1
  have h2 : IX ^ g ≤ 1 := Real.rpow_le_one hIX0 hIX1 hg.le
  have h3 : 0 ≤ IX ^ g := Real.rpow_nonneg hIX0 _
  have h4 : 0 ≤ 4 / t * (h * t) ^ (1 - 2 * g) := by
    have : 0 < t := by linarith
    positivity
  calc 4 * IX ^ g * (4 / t * (h * t) ^ (1 - 2 * g) * (N₀ * (L ^ 10 * g)))
      ≤ 4 * 1 * (36 * h * (N₀ * (L ^ 10 * g))) := by gcongr
    _ = 144 * N₀ * L ^ 6 * g := by
        rw [hh]
        field_simp
        ring

/-- `(2L)^{1+g} ≤ 6 L` for `2 L ≤ 1/g`. -/
theorem two_mul_rpow_le {g L : ℝ} (hg : 0 < g) (hL : 0 < L) (hLg : 2 * L ≤ 1 / g) :
    (1 / (2 * L))⁻¹ ^ (1 + g) ≤ 6 * L := by
  rw [one_div, inv_inv, Real.rpow_add (by positivity), Real.rpow_one]
  have := rpow_le_three hg (by positivity) hLg
  nlinarith

/-- **The step of lemma `empty`** (paper, lines 345–369): for `N₀ > 0` and small `g`, if
`1 ≤ t ≤ R_*`, `B(x, 4t) ∩ K = ∅` and `∫_{B(x, 5t/4)} Z ≤ N₀ A' g`, then `∫_{B(x,t)} Z ≤ A' g`,
`A' = log(1/g)^{10}`. -/
theorem empty_step {N₀ : ℝ} (hN₀ : 0 < N₀) : ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ)
    (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ), LocalProblem g (n : ℕ∞) Cs lam ε Z →
      ε ≤ g ^ 10 → ∀ (x : Plane) (t : ℝ), 1 ≤ t → t ≤ Rstar g →
        Disjoint (ball x (4 * t)) (wellSet g Z) →
          ∫ z in ball x (5 / 4 * t), Z z ≤ N₀ * (Real.log (1 / g) ^ 10 * g) →
            ∫ z in ball x t, Z z ≤ Real.log (1 / g) ^ 10 * g := by
  obtain ⟨Cg, hCg, hgapC⟩ := norm_bsMul_le_log
  obtain ⟨Cu, hCu, hdisk⟩ := unit_disk
  obtain ⟨g₀, hg₀, -, hlam⟩ := lam_add_eps_le_crude
  obtain ⟨cl, hcl, hL1l⟩ := LTFixedRank.L1_lower
  obtain ⟨CL, hCL, hL1u⟩ := LTFixedRank.L1_upper_proof
  set Ke : ℝ := 2040 * (Nat.factorial 12 : ℝ) * 5 ^ 12 with hKe
  set K : ℝ := 5 + 96 * CL * N₀ * (Ke + 3456) with hKdef
  have hKe0 : 0 < Ke := by positivity
  have hCgu : 0 < Cg * Cu := mul_pos hCg hCu
  have ev0 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 (min g₀ (1 / 4)) :=
    Ioo_mem_nhdsGT (lt_min hg₀ (by norm_num))
  have ev1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), max 2 (672 * K / cl + 1) ≤ Real.log (1 / g) :=
    tendsto_log_one_div.eventually_ge_atTop _
  have ev2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.log (1 / g) ^ 11 * g ^ (78 / 100 : ℝ) ≤ 1 / (8 * N₀) :=
    (tendsto_log_pow_mul_rpow 11 (by norm_num)).eventually (eventually_le_nhds (by positivity))
  have ev3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.log (1 / g) ^ 1 * g ≤ 1 / (8 * (Cg * Cu)) :=
    (tendsto_log_pow_mul 1).eventually (eventually_le_nhds (by positivity))
  have ev4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.log (1 / g) ^ 2 * g ≤ 1 / (32 * (Cg * Cu)) :=
    (tendsto_log_pow_mul 2).eventually (eventually_le_nhds (by positivity))
  have ev5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.log (1 / g) ^ 11 * g ≤ 1 / (8 * N₀) :=
    (tendsto_log_pow_mul 11).eventually (eventually_le_nhds (by positivity))
  have ev6 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.log (1 / g) ^ 22 * g ≤ 1 / (17 * N₀) :=
    (tendsto_log_pow_mul 22).eventually (eventually_le_nhds (by positivity))
  have ev7 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.log (1 / g) ^ 4 * g ≤ 1 / 2 :=
    (tendsto_log_pow_mul 4).eventually (eventually_le_nhds (by norm_num))
  filter_upwards [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7] with g hgI hL hc2 hc3 hc4 hc5 hc6 hc7
    n Cs lam ε Z hZ hε x t ht1 htR hKw hcover
  obtain ⟨hg, hgmin⟩ := hgI
  have hg4 : g ≤ 1 / 4 := (hgmin.trans_le (min_le_right _ _)).le
  have hgg₀ : g ≤ g₀ := (hgmin.trans_le (min_le_left _ _)).le
  have hg1 : g ≤ 1 := by linarith
  set L := Real.log (1 / g) with hLdef
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLK : 672 * K / cl + 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  rw [pow_one] at hc3
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hlam1 := hZ.one_sub_le
  have hε0 := hZ.eps_nonneg
  have hg10 : g ^ 10 ≤ 1 / 8 := by
    have h1 : g ^ 10 ≤ (1 / 4) ^ 10 := pow_le_pow_left₀ hg.le hg4 10
    have h2 : ((1 : ℝ) / 4) ^ 10 ≤ 1 / 8 := by norm_num
    linarith
  have hε8 : ε ≤ 1 / 8 := hε.trans hg10
  have hlamb : lam + ε ≤ 48 := hlam hg hgg₀ hZ hε8
  obtain ⟨-, hU1⟩ := hdisk hg hg1 hZ hε8
  have ht : 0 < t := by linarith
  have hlogt : Real.log t ≤ g ^ (-(22 / 100 : ℝ)) := (Real.log_le_iff_le_exp ht).2 htR
  -- `L^4 g ≤ 1/2` gives `L^4 ≤ 1/g` and `2L ≤ 1/g`
  have hL4g : L ^ 4 ≤ 1 / g := by
    rw [le_div_iff₀ hg]
    linarith
  have h2Lg : 2 * L ≤ 1 / g := by
    have h1 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
    have h2 : L * g ≤ L ^ 4 * g := mul_le_mul_of_nonneg_right h1 hg.le
    rw [le_div_iff₀ hg]
    linarith
  by_contra hcon
  push Not at hcon
  set A := L ^ 10 with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hL1
  set h : ℝ := 1 / L ^ 4 with hhdef
  have hh : 0 < h := by positivity
  have hh2 : h ≤ 1 / 2 := by
    rw [hhdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    linarith
  set m : ℕ := ⌈L ^ 6⌉₊ with hmdef
  have hm6 : L ^ 6 ≤ m := Nat.le_ceil _
  have hm6' : (m : ℝ) < L ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  set η : ℝ := 1 / (2 * L) with hηdef
  have hη : 0 < η := by positivity
  -- the cut radius
  obtain ⟨a, ⟨hta, hat⟩, hJZ⟩ := exists_cut hZp.measurable x ht (mul_pos hh ht).le
    (by linarith : (0 : ℝ) < 1 - 2 * g)
  have ha0 : 0 < a := ht.trans_le hta
  have hZi54 : IntegrableOn Z (ball x (5 / 4 * t)) :=
    ((hZp.locallyIntegrable hg).integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hmass54 : ∫⁻ y in ball x (5 / 4 * t), ENNReal.ofReal (Z y) ≤
      ENNReal.ofReal (N₀ * (A * g)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZi54 (Filter.Eventually.of_forall hZp.nonneg)]
    exact ENNReal.ofReal_le_ofReal hcover
  set X := core Z x a with hXdef
  have hX : IsPot g X := isPot_core hZp x a
  have hXi : Integrable X :=
    (((hZp.locallyIntegrable hg).integrableOn_isCompact (isCompact_closedBall x a)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hXint : ∫ y, X y ≤ N₀ * (A * g) := by
    rw [hXdef, core, integral_indicator measurableSet_ball]
    exact (setIntegral_mono_set hZi54 (Filter.Eventually.of_forall hZp.nonneg)
      (Filter.Eventually.of_forall (ball_subset_ball hat))).trans hcover
  have hX0int : 0 ≤ ∫ y, X y := integral_nonneg hX.nonneg
  -- the layer bound for `X`
  set B : ℝ := 4 / t * (h * t) ^ (1 - 2 * g) * (N₀ * (A * g)) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hJX : ∫⁻ y, ENNReal.ofReal ((layer x a (h * t)).indicator X y) *
      ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) ≤ ENNReal.ofReal B := by
    have e : ∀ y, (layer x a (h * t)).indicator X y = (layer x a (h * t)).indicator Z y :=
      fun y => by
        by_cases hy : y ∈ layer x a (h * t)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hXdef, core,
            Set.indicator_of_mem (mem_ball.2 hy.2)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    simp_rw [e]
    refine hJZ.trans ?_
    rw [hBdef, ENNReal.ofReal_mul (p := 4 / t * (h * t) ^ (1 - 2 * g)) (by positivity)]
    gcongr
  obtain ⟨hUpot, hUint⟩ := isPot_emptyDens hg hg4 hZp m ha0.le hh ht hη hXi hB0 hJX
  -- the gap at momenta `k' ∈ [1/t, 1]`
  set β : ℝ := (1 - alpha g) + (2 * π)⁻¹ * g ^ (-(22 / 100 : ℝ)) * (N₀ * (A * g)) +
    Cg * (Cu * g) * (1 + 4 * L) with hβdef
  have hα : alpha g = 1 / L := rfl
  have hα1 : alpha g ≤ 1 := by rw [hα, div_le_one hL0]; exact hL1
  have hg4' : g ^ 4 ≤ 1 := pow_le_one₀ hg.le hg1
  have hS : ∀ y, ‖bsMul ((ball y (g ^ 4)).indicator X) 1‖ ≤ 1 - alpha g :=
    norm_bsMul_core_ball_le hg hα1 hZp (by linarith) hKw
  have hM : ∀ y, ∫ z in ball y 1, X z ≤ Cu * g := fun y => by
    refine le_trans ?_ (hU1 y)
    have hZi1 : IntegrableOn Z (ball y 1) :=
      ((hZp.locallyIntegrable hg).integrableOn_isCompact (isCompact_closedBall y 1)).mono_set
        ball_subset_closedBall
    exact setIntegral_mono_on hXi.integrableOn hZi1 measurableSet_ball
      (fun z _ => Set.indicator_le_self' (fun z _ => hZp.nonneg z) z)
  have hlog4 : Real.log (1 / g ^ 4) = 4 * L := by
    rw [hLdef, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hβ : ∀ k', 1 / t ≤ k' → k' ≤ 1 → ‖bsMul X k'‖ ≤ β := by
    intro k' hk't hk'1
    have hk'0 : 0 < k' := lt_of_lt_of_le (by positivity) hk't
    have h1 := hgapC hg hX hXi hk'0 hk'1 (by positivity : (0 : ℝ) < g ^ 4)
      (le_trans (pow_le_pow_left₀ hg.le hg4 4) (by norm_num)) hS hM
    rw [hlog4] at h1
    have hkt : 1 / k' ≤ t := (one_div_le hk'0 ht).2 hk't
    have hlogk : Real.log (1 / k') ≤ g ^ (-(22 / 100 : ℝ)) :=
      (Real.log_le_log (by positivity) hkt).trans hlogt
    have hlogk0 : 0 ≤ Real.log (1 / k') :=
      Real.log_nonneg (by rw [le_div_iff₀ hk'0]; linarith)
    have hπ : 0 ≤ (2 * π)⁻¹ := by positivity
    have h2 : (2 * π)⁻¹ * Real.log (1 / k') * ∫ z, X z ≤
        (2 * π)⁻¹ * g ^ (-(22 / 100 : ℝ)) * (N₀ * (A * g)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogk hπ) hXint hX0int (by positivity)
    rw [hβdef]
    linarith
  -- the gap budget: `β + ∫ X ≤ 1 - η`
  have e78 : g ^ (-(22 / 100 : ℝ)) * g = g ^ (78 / 100 : ℝ) := by
    rw [← rpow_add_one hg.ne']
    norm_num
  have hT1 : L * ((2 * π)⁻¹ * g ^ (-(22 / 100 : ℝ)) * (N₀ * (A * g))) ≤ 1 / 8 := by
    have e : L * ((2 * π)⁻¹ * g ^ (-(22 / 100 : ℝ)) * (N₀ * (A * g))) =
        (2 * π)⁻¹ * (N₀ * (L ^ 11 * g ^ (78 / 100 : ℝ))) := by
      rw [← e78, hA]
      ring
    rw [e]
    have h2π : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
    have h1 : N₀ * (L ^ 11 * g ^ (78 / 100 : ℝ)) ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hc2 hN₀.le
      rwa [show N₀ * (1 / (8 * N₀)) = 1 / 8 by field_simp] at this
    have hpos : 0 ≤ N₀ * (L ^ 11 * g ^ (78 / 100 : ℝ)) := by positivity
    calc (2 * π)⁻¹ * (N₀ * (L ^ 11 * g ^ (78 / 100 : ℝ)))
        ≤ 1 * (N₀ * (L ^ 11 * g ^ (78 / 100 : ℝ))) := mul_le_mul_of_nonneg_right h2π hpos
      _ ≤ 1 / 8 := by rw [one_mul]; exact h1
  have hT2 : L * (Cg * (Cu * g) * (1 + 4 * L)) ≤ 1 / 4 := by
    have e : L * (Cg * (Cu * g) * (1 + 4 * L)) =
        Cg * Cu * (L * g) + 4 * (Cg * Cu) * (L ^ 2 * g) := by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left hc3 hCgu.le
    have h4 := mul_le_mul_of_nonneg_left hc4 hCgu.le
    rw [show Cg * Cu * (1 / (8 * (Cg * Cu))) = 1 / 8 by field_simp] at h3
    rw [show Cg * Cu * (1 / (32 * (Cg * Cu))) = 1 / 32 by field_simp] at h4
    linarith
  have hT3 : L * (∫ y, X y) ≤ 1 / 8 := by
    have h1 : L * (∫ y, X y) ≤ L * (N₀ * (A * g)) := mul_le_mul_of_nonneg_left hXint hL0.le
    have h2 : L * (N₀ * (A * g)) = N₀ * (L ^ 11 * g) := by rw [hA]; ring
    have h3 := mul_le_mul_of_nonneg_left hc5 hN₀.le
    rw [show N₀ * (1 / (8 * N₀)) = 1 / 8 by field_simp] at h3
    linarith
  have hβη : β + ∫ y, X y ≤ 1 - η := by
    set S := (2 * π)⁻¹ * g ^ (-(22 / 100 : ℝ)) * (N₀ * (A * g)) +
      Cg * (Cu * g) * (1 + 4 * L) + ∫ y, X y with hSdef
    have hsum : L * S ≤ 1 / 2 := by
      rw [hSdef, mul_add, mul_add]
      linarith
    have hS2 : S ≤ 1 / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have e : S * (2 * L) = 2 * (L * S) := by ring
      linarith
    have e1 : β + ∫ y, X y = 1 - alpha g + S := by rw [hβdef, hSdef]; ring
    have e2 : alpha g = 1 / (2 * L) + 1 / (2 * L) := by rw [hα]; field_simp; ring
    rw [e1, e2, hηdef]
    linarith
  -- the count and the price step
  have hcount : ∀ k : ℝ, 0 < k → k < 1 → negCount Z k ≤
      negCount (rulePot ((ball x a)ᶜ.indicator Z) (emptyDens Z x a t h η m) 0) k +
        (m + m + 1 : ℕ) :=
    fun k hk hk1 => negCount_le_empty hg hZp m ht1 hta hat hh hh2 hη hβ hβη hXi hUpot hk hk1
  have hprice := price_le_empty hg hg1 hZ (by linarith) hUpot
    (fun y hy => emptyDens_eq_zero Z t h η m hy) hcount
  -- the price of `X` from below
  have hZpi : Integrable fun z => Z z ^ (1 + g) := by
    have := integrable_rpow_p hg hZp.nonneg hZp.memLp
    simpa [LTFixedRank.Exps.p] using this
  have hpl : A * g / 336 ≤ ∫ z in ball x t, Z z ^ (1 + g) :=
    integral_rpow_ge_of_mass hg hg1 hZp ht hA1 hlogt hcon
  have hmono : ∫ z in ball x t, Z z ^ (1 + g) ≤ ∫ z in ball x a, Z z ^ (1 + g) :=
    setIntegral_mono_set hZpi.integrableOn
      (Filter.Eventually.of_forall fun z => rpow_nonneg (hZp.nonneg z) _)
      (Filter.Eventually.of_forall (ball_subset_ball hta))
  have hL1g : cl / g ≤ L1 g := hL1l g hg hg1
  have hpriceX : cl * A / 336 ≤ price g X := by
    rw [hXdef, price_core_eq hg Z x a]
    calc cl * A / 336 = cl / g * (A * g / 336) := by field_simp
      _ ≤ L1 g * ∫ z in ball x a, Z z ^ (1 + g) :=
        mul_le_mul hL1g (hpl.trans hmono) (by positivity) (L1_nonneg g)
  -- the price of the density from above
  have hIX1 : ∫ y, X y ≤ 1 := by
    have h1 : N₀ * (A * g) ≤ N₀ * (L ^ 11 * g) := by
      rw [hA]
      have : L ^ 10 ≤ L ^ 11 := pow_le_pow_right₀ hL1 (by norm_num)
      gcongr
    have h3 := mul_le_mul_of_nonneg_left hc5 hN₀.le
    rw [show N₀ * (1 / (8 * N₀)) = 1 / 8 by field_simp] at h3
    linarith
  have hID : ∫ z in closedBall x (a - h * t), X z ≤ N₀ * (L ^ 10 * g) := by
    have := setIntegral_le_integral (s := closedBall x (a - h * t)) hXi
      (Filter.Eventually.of_forall hX.nonneg)
    rw [← hA]
    linarith
  have hID0 : 0 ≤ ∫ z in closedBall x (a - h * t), X z :=
    setIntegral_nonneg measurableSet_closedBall fun z _ => hX.nonneg z
  have hsmall : 17 * N₀ * (L ^ 22 * g) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hc6 (by positivity : (0 : ℝ) ≤ 17 * N₀)
    rwa [show 17 * N₀ * (1 / (17 * N₀)) = 1 by field_simp] at this
  have hdeep := deep_term_le hN₀ hg hL1 hhdef hm6 ht1 hta hat hID0 hID hsmall
  have hlay := layer_term_le hN₀ hg hL1 hhdef hL4g ht1 hX0int hIX1
  have hη6 : η⁻¹ ^ (1 + g) ≤ 6 * L := two_mul_rpow_le hg hL0 h2Lg
  have hUint' : ∫ y, emptyDens Z x a t h η m y ^ (1 + g) ≤ N₀ * g * (Ke + 3456 * L ^ 7) := by
    refine hUint.trans ?_
    have hP0 : 0 ≤ ((∫ z in closedBall x (a - h * t), core Z x a z) *
        (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) ^ (1 + g) * (π * a ^ 2) +
        4 * (∫ y, core Z x a y) ^ g * B := by
      have h1 : 0 ≤ (∫ z in closedBall x (a - h * t), core Z x a z) *
          (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5))) := by positivity
      have h2 : 0 ≤ (∫ y, core Z x a y) ^ g := rpow_nonneg hX0int _
      positivity
    have hη0 : 0 ≤ η⁻¹ ^ (1 + g) := rpow_nonneg (by positivity) _
    calc 4 * η⁻¹ ^ (1 + g) * (((∫ z in closedBall x (a - h * t), core Z x a z) *
          (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) ^ (1 + g) * (π * a ^ 2) +
          4 * (∫ y, core Z x a y) ^ g * B)
        ≤ 4 * (6 * L) * (85 * (Nat.factorial 12 : ℝ) * 5 ^ 12 * N₀ * g / L ^ 2 +
          144 * N₀ * L ^ 6 * g) := by
          gcongr
      _ = N₀ * g * (Ke / L + 3456 * L ^ 7) := by
          rw [hKe]
          field_simp
          ring
      _ ≤ N₀ * g * (Ke + 3456 * L ^ 7) := by
          gcongr
          exact div_le_self hKe0.le hL1
  have hL1u' : L1 g ≤ CL / g := hL1u g hg hg1
  have hUnn : 0 ≤ ∫ y, emptyDens Z x a t h η m y ^ (1 + g) :=
    integral_nonneg fun y => rpow_nonneg (hUpot.nonneg y) _
  have hcost : L1 g * ∫ y, emptyDens Z x a t h η m y ^ (1 + g) ≤
      CL * N₀ * (Ke + 3456 * L ^ 7) := by
    calc L1 g * ∫ y, emptyDens Z x a t h η m y ^ (1 + g)
        ≤ CL / g * (N₀ * g * (Ke + 3456 * L ^ 7)) :=
          mul_le_mul hL1u' hUint' hUnn (by positivity)
      _ = CL * N₀ * (Ke + 3456 * L ^ 7) := by field_simp
  have hcost0 : 0 ≤ L1 g * ∫ y, emptyDens Z x a t h η m y ^ (1 + g) :=
    mul_nonneg (L1_nonneg g) hUnn
  have hlamcost : (lam + ε) * (2 * (L1 g * ∫ y, emptyDens Z x a t h η m y ^ (1 + g))) ≤
      96 * (CL * N₀ * (Ke + 3456 * L ^ 7)) := by
    have h1 : (lam + ε) * (2 * (L1 g * ∫ y, emptyDens Z x a t h η m y ^ (1 + g))) ≤
        48 * (2 * (L1 g * ∫ y, emptyDens Z x a t h η m y ^ (1 + g))) :=
      mul_le_mul_of_nonneg_right hlamb (by positivity)
    linarith
  have hmcast : (((m + m + 1 : ℕ) : ℕ) : ℝ) ≤ 2 * L ^ 6 + 3 := by
    push_cast
    linarith
  -- the contradiction
  have hlow : cl * L ^ 10 / 672 ≤ (lam - ε) * price g X := by
    have h1 : 1 / 2 ≤ lam - ε := by linarith
    have h2 : 0 ≤ cl * A / 336 := by positivity
    calc cl * L ^ 10 / 672 = 1 / 2 * (cl * A / 336) := by rw [hA]; ring
      _ ≤ (lam - ε) * price g X := mul_le_mul h1 hpriceX h2 (by linarith)
  have hup : (lam - ε) * price g X ≤ K * L ^ 7 := by
    have h1 := hprice
    have hL7 : 1 ≤ L ^ 7 := one_le_pow₀ hL1
    have hL67 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
    have hC0 : 0 ≤ 96 * CL * N₀ * Ke := by positivity
    have e : K * L ^ 7 = 5 * L ^ 7 + 96 * CL * N₀ * Ke * L ^ 7 +
        96 * CL * N₀ * 3456 * L ^ 7 := by rw [hKdef]; ring
    have h2 : 96 * CL * N₀ * Ke ≤ 96 * CL * N₀ * Ke * L ^ 7 := le_mul_of_one_le_right hC0 hL7
    rw [e]
    linarith
  have hfin := pow_lt_of_large hcl hL1 hLK
  linarith

end LTSmallExp.Disks
