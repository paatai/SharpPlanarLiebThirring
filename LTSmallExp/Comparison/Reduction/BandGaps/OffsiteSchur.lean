import LTSmallExp.Comparison.Reduction.BandGaps.OffsiteForms

/-!
# Off-site interactions: Schur bounds through the free kernel

`pot k W y = ∫ W(y') G_k(y − y') dy' ∈ [0, ∞]` is the potential of a weight `W ≥ 0`, with the
kernel `G_k(z) = (2π)⁻¹ K₀(k|z|) ≥ 0` of the free resolvent.
* `ofReal_abs_inner_le_pot` (Schur test): if `|u| ≤ √P |φ|` and `|v| ≤ √Q |ψ|`, then
  `|⟪u, G v⟫| ≤ ∫ φ² pot(Q) + ∫ ψ² pot(P)`.
* `freeKernel_le_exp`: `G_k(z) ≤ e^{−|z|/2}` for `k ≥ 1/2`, `|z| ≥ 1`.
* `sum_pot_cores_le`: at a point of one core, the potential of the other cores, `r`-separated with
  masses `≤ m₀`, is at most `m₀ e^{1/2} e^{−r/4} corePackC` (packing of the cores);
  `sum_pot_coreWeight_le` adds the tails `Σ σ_b ≤ ε_σ`.
* `sum_abs_inner_core_le`: the off-diagonal pairings of the core parts
  `c_a = 1_{C_a ≠ 0} √(C_a + σ_a) f_a` of the sources are at most
  `2 (m₀ e^{1/2} e^{−r/4} corePackC + 4 ε_σ) Σ_a ‖f_a‖²`.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.Offsite

open LTFixedRank (L2 freeKernel)

/-! ### The Schur test -/

/-- The potential `∫ W(y') G_k(y − y') dy'` of a weight `W`, in `[0, ∞]`. -/
def pot (k : ℝ) (W : Plane → ℝ) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ y', ENNReal.ofReal (W y' * freeKernel k (y - y'))

theorem measurable_freeKernel_diff (k : ℝ) :
    Measurable fun p : Plane × Plane => freeKernel k (p.1 - p.2) :=
  (LTFixedRank.measurable_freeKernel k).comp (measurable_fst.sub measurable_snd)

theorem measurable_weight_freeKernel (k : ℝ) {W : Plane → ℝ} (hW : Measurable W) (y : Plane) :
    Measurable fun y' => ENNReal.ofReal (W y' * freeKernel k (y - y')) :=
  (hW.mul ((LTFixedRank.measurable_freeKernel k).comp
    (measurable_const.sub measurable_id))).ennreal_ofReal

theorem measurable_pot (k : ℝ) {W : Plane → ℝ} (hW : Measurable W) : Measurable (pot k W) :=
  Measurable.lintegral_prod_right'
    (f := fun p : Plane × Plane => ENNReal.ofReal (W p.2 * freeKernel k (p.1 - p.2)))
    ((hW.comp measurable_snd).mul (measurable_freeKernel_diff k)).ennreal_ofReal

/-- `|⟪u, G v⟫| ≤ ∫∫ |u(y)| G_k(y − y') |v(y')| dy' dy`. -/
theorem ofReal_abs_inner_resolvent_le {k : ℝ} (hk : 0 < k) (u v : L2) :
    ENNReal.ofReal |⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ| ≤
      ∫⁻ y, ‖u y‖ₑ * ∫⁻ y', ENNReal.ofReal (freeKernel k (y - y')) * ‖v y'‖ₑ := by
  rw [LTFixedRank.Repulsive.inner_L2_eq, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [resolvent_zero_ae_eq hk v] with y hy
  rw [eNorm_mul, hy]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y' => ?_))
  rw [eNorm_mul, Real.eNorm_of_nonneg (LTFixedRank.freeKernel_nonneg _ _)]

theorem mul_le_sq_add_sq_aux {p q x w κ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hκ : 0 ≤ κ) :
    √p * |x| * (κ * (√q * |w|)) ≤ x ^ 2 * (q * κ) + w ^ 2 * (p * κ) := by
  have hA : (|x| * √q) ^ 2 = x ^ 2 * q := by rw [mul_pow, sq_abs, Real.sq_sqrt hq]
  have hB : (|w| * √p) ^ 2 = w ^ 2 * p := by rw [mul_pow, sq_abs, Real.sq_sqrt hp]
  have hAB : 0 ≤ (|x| * √q) * (|w| * √p) := by positivity
  have h2 : (|x| * √q) * (|w| * √p) ≤ x ^ 2 * q + w ^ 2 * p := by
    nlinarith [sq_nonneg (|x| * √q - |w| * √p)]
  calc √p * |x| * (κ * (√q * |w|)) = ((|x| * √q) * (|w| * √p)) * κ := by ring
    _ ≤ (x ^ 2 * q + w ^ 2 * p) * κ := mul_le_mul_of_nonneg_right h2 hκ
    _ = _ := by ring

/-- `∫∫ ψ(y')² P(y) G_k(y − y') = ∫ ψ² pot(P)`. -/
theorem lintegral_swap_pot (k : ℝ) {P ψ : Plane → ℝ} (hPm : Measurable P) (hψm : Measurable ψ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal (ψ y' ^ 2) * ENNReal.ofReal (P y * freeKernel k (y - y')) =
      ∫⁻ y, ENNReal.ofReal (ψ y ^ 2) * pot k P y := by
  have hF : Measurable (Function.uncurry fun y y' : Plane =>
      ENNReal.ofReal (ψ y' ^ 2) * ENNReal.ofReal (P y * freeKernel k (y - y'))) :=
    ((hψm.comp measurable_snd).pow_const 2).ennreal_ofReal.mul
      (((hPm.comp measurable_fst).mul (measurable_freeKernel_diff k)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun y' => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, pot]
  refine congrArg (ENNReal.ofReal (ψ y' ^ 2) * ·) (lintegral_congr fun y => ?_)
  rw [← LTFixedRank.freeKernel_neg k (y - y'), neg_sub]

/-- **Schur test** for the free resolvent: if `|u| ≤ √P |φ|` and `|v| ≤ √Q |ψ|` a.e., then
`|⟪u, G v⟫| ≤ ∫ φ² pot(Q) + ∫ ψ² pot(P)`. -/
theorem ofReal_abs_inner_le_pot {k : ℝ} (hk : 0 < k) {u v : L2} {P Q φ ψ : Plane → ℝ}
    (hPm : Measurable P) (hQm : Measurable Q) (hφm : Measurable φ) (hψm : Measurable ψ)
    (hP0 : ∀ y, 0 ≤ P y) (hQ0 : ∀ y, 0 ≤ Q y)
    (hu : ∀ᵐ y, |u y| ≤ √(P y) * |φ y|) (hv : ∀ᵐ y, |v y| ≤ √(Q y) * |ψ y|) :
    ENNReal.ofReal |⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ| ≤
      (∫⁻ y, ENNReal.ofReal (φ y ^ 2) * pot k Q y) +
        ∫⁻ y, ENNReal.ofReal (ψ y ^ 2) * pot k P y := by
  have hF₁ : Measurable (Function.uncurry fun y y' : Plane =>
      ENNReal.ofReal (φ y ^ 2) * ENNReal.ofReal (Q y' * freeKernel k (y - y'))) :=
    ((hφm.comp measurable_fst).pow_const 2).ennreal_ofReal.mul
      (((hQm.comp measurable_snd).mul (measurable_freeKernel_diff k)).ennreal_ofReal)
  refine (ofReal_abs_inner_resolvent_le hk u v).trans ?_
  rw [← lintegral_swap_pot k hPm hψm]
  calc ∫⁻ y, ‖u y‖ₑ * ∫⁻ y', ENNReal.ofReal (freeKernel k (y - y')) * ‖v y'‖ₑ
      ≤ ∫⁻ y, ∫⁻ y', (ENNReal.ofReal (φ y ^ 2) * ENNReal.ofReal (Q y' * freeKernel k (y - y')) +
          ENNReal.ofReal (ψ y' ^ 2) * ENNReal.ofReal (P y * freeKernel k (y - y'))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hu] with y hy
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [hv] with y' hy'
        have hK0 := LTFixedRank.freeKernel_nonneg k (y - y')
        calc ‖u y‖ₑ * (ENNReal.ofReal (freeKernel k (y - y')) * ‖v y'‖ₑ)
            ≤ ENNReal.ofReal (√(P y) * |φ y|) * (ENNReal.ofReal (freeKernel k (y - y')) *
                ENNReal.ofReal (√(Q y') * |ψ y'|)) := by
              rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
              gcongr
          _ = ENNReal.ofReal (√(P y) * |φ y| * (freeKernel k (y - y') * (√(Q y') * |ψ y'|))) := by
              rw [ENNReal.ofReal_mul (show 0 ≤ √(P y) * |φ y| by positivity),
                ENNReal.ofReal_mul hK0]
          _ ≤ ENNReal.ofReal (φ y ^ 2 * (Q y' * freeKernel k (y - y')) +
                ψ y' ^ 2 * (P y * freeKernel k (y - y'))) :=
              ENNReal.ofReal_le_ofReal (mul_le_sq_add_sq_aux (hP0 y) (hQ0 y') hK0)
          _ = _ := by
              rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (mul_nonneg (hQ0 y') hK0))
                (mul_nonneg (sq_nonneg _) (mul_nonneg (hP0 y) hK0)),
                ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    _ = (∫⁻ y, ∫⁻ y', ENNReal.ofReal (φ y ^ 2) * ENNReal.ofReal (Q y' * freeKernel k (y - y'))) +
          ∫⁻ y, ∫⁻ y', ENNReal.ofReal (ψ y' ^ 2) *
            ENNReal.ofReal (P y * freeKernel k (y - y')) := by
        have hm : Measurable fun y => ∫⁻ y', ENNReal.ofReal (φ y ^ 2) *
            ENNReal.ofReal (Q y' * freeKernel k (y - y')) := hF₁.lintegral_prod_right
        rw [← lintegral_add_left hm]
        exact lintegral_congr fun y => lintegral_add_left (hF₁.comp measurable_prodMk_left) _
    _ = _ := congrArg (· + _)
        (lintegral_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-! ### Potentials -/

theorem pot_mono {k : ℝ} {W₁ W₂ : Plane → ℝ} (h : ∀ y, W₁ y ≤ W₂ y) (y : Plane) :
    pot k W₁ y ≤ pot k W₂ y :=
  lintegral_mono fun y' => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (h y') (LTFixedRank.freeKernel_nonneg _ _))

theorem pot_add {k : ℝ} {W₁ W₂ : Plane → ℝ} (h₁m : Measurable W₁) (h₁0 : ∀ y, 0 ≤ W₁ y)
    (h₂0 : ∀ y, 0 ≤ W₂ y) (y : Plane) :
    pot k (fun y' => W₁ y' + W₂ y') y = pot k W₁ y + pot k W₂ y := by
  simp only [pot]
  rw [← lintegral_add_left (measurable_weight_freeKernel k h₁m y)]
  refine lintegral_congr fun y' => ?_
  have hK := LTFixedRank.freeKernel_nonneg k (y - y')
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (h₁0 y') hK) (mul_nonneg (h₂0 y') hK)]

theorem pot_finset_sum {ι : Type*} (T : Finset ι) {k : ℝ} {W : ι → Plane → ℝ}
    (hWm : ∀ b, Measurable (W b)) (hW0 : ∀ b y, 0 ≤ W b y) (y : Plane) :
    pot k (fun y' => ∑ b ∈ T, W b y') y = ∑ b ∈ T, pot k (W b) y := by
  simp only [pot]
  rw [← lintegral_finsetSum T fun b _ => measurable_weight_freeKernel k (hWm b) y]
  refine lintegral_congr fun y' => ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun b _ =>
    mul_nonneg (hW0 b y') (LTFixedRank.freeKernel_nonneg _ _)]

/-- The potential of a constant: `pot(c) = c / k²`. -/
theorem pot_const {k : ℝ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) (y : Plane) :
    pot k (fun _ => c) y = ENNReal.ofReal (c / k ^ 2) := by
  have hint : Integrable fun y' => freeKernel k (y - y') :=
    (LTFixedRank.integrable_freeKernel hk).comp_sub_left y
  have h1 : ∫⁻ y', ENNReal.ofReal (freeKernel k (y - y')) = ENNReal.ofReal ((k ^ 2)⁻¹) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => LTFixedRank.freeKernel_nonneg _ _),
      integral_sub_left_eq_self (freeKernel k) volume y, LTFixedRank.integral_freeKernel hk]
  simp only [pot, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_mul hc,
    div_eq_mul_inv]

/-- **Kernel decay**: `G_k(z) ≤ e^{−|z|/2}` for `k ≥ 1/2` and `|z| ≥ 1`. -/
theorem freeKernel_le_exp {k : ℝ} (hk : 1 / 2 ≤ k) {z : Plane} (hz : 1 ≤ ‖z‖) :
    freeKernel k z ≤ Real.exp (-(‖z‖ / 2)) := by
  have hkz : 1 / 2 ≤ k * ‖z‖ := by nlinarith
  have hpos : 0 < k * ‖z‖ := by linarith
  have hpi := Real.pi_pos
  have hsq : √(Real.pi / (2 * (k * ‖z‖))) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_le_four]
  have hexp : Real.exp (-(k * ‖z‖)) ≤ Real.exp (-(‖z‖ / 2)) :=
    Real.exp_le_exp.2 (by nlinarith [norm_nonneg z])
  calc freeKernel k z = (2 * Real.pi)⁻¹ * LTFixedRank.besselK0 (k * ‖z‖) := rfl
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(‖z‖ / 2)) * 2) := by
        gcongr
        exact (LTFixedRank.besselK0_le_exp_sqrt hpos).trans
          (mul_le_mul hexp hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = Real.exp (-(‖z‖ / 2)) / Real.pi := by field_simp
    _ ≤ Real.exp (-(‖z‖ / 2)) :=
        div_le_self (Real.exp_pos _).le (by linarith [Real.pi_gt_three])

/-- The potential of a core `C ≥ 0` of mass `≤ m` at a point `y` from which every point of the
core is at distance `≥ 1` and at least `dist y p − 1`: `pot(C)(y) ≤ m e^{1/2} e^{−|y − p|/2}`. -/
theorem pot_core_le {k : ℝ} (hk : 1 / 2 ≤ k) {C : Plane → ℝ} {m : ℝ} (hC0 : ∀ y, 0 ≤ C y)
    (hCi : Integrable C) (hmass : ∫ y, C y ≤ m) {y p : Plane}
    (hfar : ∀ y', C y' ≠ 0 → 1 ≤ dist y y') (hp : ∀ y', C y' ≠ 0 → dist y p ≤ dist y y' + 1) :
    pot k C y ≤ ENNReal.ofReal (m * (Real.exp (1 / 2) * Real.exp (-(dist y p / 2)))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (1 / 2) * Real.exp (-(dist y p / 2)) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h1 : pot k C y ≤ ∫⁻ y', ENNReal.ofReal c * ENNReal.ofReal (C y') := by
    refine lintegral_mono fun y' => ?_
    rw [← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h : C y' = 0
    · rw [h]; simp
    · have hK := freeKernel_le_exp hk (z := y - y') (by rw [← dist_eq_norm]; exact hfar y' h)
      have hKc : Real.exp (-(‖y - y'‖ / 2)) ≤ c := by
        rw [hc, ← Real.exp_add, ← dist_eq_norm]
        exact Real.exp_le_exp.2 (by linarith [hp y' h])
      calc C y' * freeKernel k (y - y') ≤ C y' * c :=
            mul_le_mul_of_nonneg_left (hK.trans hKc) (hC0 y')
        _ = c * C y' := mul_comm _ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hCi (ae_of_all _ hC0), ← ENNReal.ofReal_mul hc0] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm m]
  exact mul_le_mul_of_nonneg_left hmass hc0

/-! ### Packing of the cores -/

/-- The packing constant of `sum_exp_le_of_sep` for points `1` apart and the rate `1/4`. -/
def corePackC : ℝ :=
  (1 + 2 / 1) ^ 2 * (32 * Real.exp ((1 / 4) / 4) / (1 / 4) ^ 2) /
    (1 - Real.exp (-(3 * (1 / 4) / 4)))

theorem corePackC_den_pos : 0 < 1 - Real.exp (-(3 * (1 / 4 : ℝ) / 4)) := by
  have : Real.exp (-(3 * (1 / 4 : ℝ) / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

theorem corePackC_pos : 0 < corePackC := by
  have := corePackC_den_pos
  unfold corePackC
  positivity

/-- `Σ_i e^{−|y − x_i|/4} ≤ corePackC` for points `x_i` that are `r ≥ 1` apart. -/
theorem sum_exp_le_packC {ι : Type*} (S : Finset ι) (x : ι → Plane) (y : Plane) {r : ℝ}
    (hr : 1 ≤ r) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ dist (x i) (x j)) :
    ∑ i ∈ S, Real.exp (-(dist y (x i) / 4)) ≤ corePackC := by
  have h := sum_exp_le_of_sep S x y (lam := 1) (σ := r) (b := 1 / 4) one_pos (by linarith)
    (by norm_num) (by simpa using hsep)
  have hr' : (1 + 2 / r) ^ 2 ≤ (1 + 2 / 1) ^ 2 := by
    have h1 : 2 / r ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos hr
    have h0 : 0 ≤ 2 / r := div_nonneg (by norm_num) (by linarith)
    nlinarith
  calc ∑ i ∈ S, Real.exp (-(dist y (x i) / 4))
      = ∑ i ∈ S, Real.exp (-(1 / 4 * (1 * dist y (x i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; ring
    _ ≤ _ := h
    _ ≤ corePackC :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr' (by positivity))
          corePackC_den_pos.le

/-- At a point `y` of the core of `a`, the potential of the other cores (`r`-separated, masses
`≤ m₀`) is at most `m₀ e^{1/2} e^{−r/4} corePackC`. -/
theorem sum_pot_cores_le {ι : Type*} [DecidableEq ι] (S : Finset ι) {Cc : ι → Plane → ℝ}
    {k r m₀ : ℝ} (hk : 1 / 2 ≤ k) (hr : 1 ≤ r) (hm₀ : 0 ≤ m₀) (hC0 : ∀ a y, 0 ≤ Cc a y)
    (hCi : ∀ a, Integrable (Cc a))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ y y', Cc a y ≠ 0 → Cc b y' ≠ 0 → r ≤ dist y y')
    (hmass : ∀ a ∈ S, ∫ y, Cc a y ≤ m₀) {a : ι} (ha : a ∈ S) {y : Plane} (hy : Cc a y ≠ 0) :
    ∑ b ∈ S.erase a, pot k (Cc b) y ≤
      ENNReal.ofReal (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * corePackC) := by
  classical
  have hex : ∀ b, (∃ y', Cc b y' ≠ 0) →
      ∃ p, Cc b p ≠ 0 ∧ ∀ y', Cc b y' ≠ 0 → dist y p ≤ dist y y' + 1 := by
    rintro b ⟨y₀, hy₀⟩
    have hs : ({y' | Cc b y' ≠ 0} : Set Plane).Nonempty := ⟨y₀, hy₀⟩
    obtain ⟨p, hps, hp⟩ := (Metric.infDist_lt_iff hs).1
      (lt_add_one (Metric.infDist y {y' | Cc b y' ≠ 0}))
    refine ⟨p, hps, fun y' hy' => ?_⟩
    have := Metric.infDist_le_dist_of_mem (x := y) (show y' ∈ {y' | Cc b y' ≠ 0} from hy')
    linarith
  choose! p hpC hp using hex
  have hzero : ∀ b ∈ S.erase a, pot k (Cc b) y ≠ 0 → ∃ y', Cc b y' ≠ 0 := by
    intro b _ hb
    by_contra hcon
    have hC : ∀ y', Cc b y' = 0 := fun y' => by_contra fun h => hcon ⟨y', h⟩
    exact hb (by simp [pot, hC])
  rw [← Finset.sum_filter_of_ne hzero]
  set S' := (S.erase a).filter fun b => ∃ y', Cc b y' ≠ 0
  have hc0 : 0 ≤ m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) :=
    mul_nonneg (mul_nonneg hm₀ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hterm : ∀ b ∈ S', pot k (Cc b) y ≤ ENNReal.ofReal
      (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * Real.exp (-(dist y (p b) / 4))) := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    have hbS : b ∈ S := Finset.mem_of_mem_erase hb1
    have hab : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb1)
    have hd : r ≤ dist y (p b) := hsep a ha b hbS hab y (p b) hy (hpC b hb2)
    refine (pot_core_le hk (hC0 b) (hCi b) (hmass b hbS)
      (fun y' hy' => hr.trans (hsep a ha b hbS hab y y' hy hy')) (hp b hb2)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have he : Real.exp (-(dist y (p b) / 2)) ≤
        Real.exp (-(r / 4)) * Real.exp (-(dist y (p b) / 4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc m₀ * (Real.exp (1 / 2) * Real.exp (-(dist y (p b) / 2)))
        ≤ m₀ * (Real.exp (1 / 2) * (Real.exp (-(r / 4)) * Real.exp (-(dist y (p b) / 4)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) hm₀
      _ = _ := by ring
  have hsepS' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → r ≤ dist (p i) (p j) := by
    intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    exact hsep i (Finset.mem_of_mem_erase hi1) j (Finset.mem_of_mem_erase hj1) hij _ _
      (hpC i hi2) (hpC j hj2)
  calc ∑ b ∈ S', pot k (Cc b) y
      ≤ ∑ b ∈ S', ENNReal.ofReal (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) *
          Real.exp (-(dist y (p b) / 4))) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) *
          ∑ b ∈ S', Real.exp (-(dist y (p b) / 4))) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun b _ =>
          mul_nonneg hc0 (Real.exp_pos _).le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sum_exp_le_packC S' p y hr hsepS') hc0)

/-! ### The core parts of the sources -/

/-- The multiplier `1_{C ≠ 0} √(C + σ)` of the core part of a source. -/
def coreMul (C σ : Plane → ℝ) (y : Plane) : ℝ := if C y = 0 then 0 else √(C y + σ y)

/-- The multiplier `1_{C = 0} √(C + σ)` of the tail part of a source. -/
def tailMul (C σ : Plane → ℝ) (y : Plane) : ℝ := if C y = 0 then √(C y + σ y) else 0

/-- The weight `1_{C ≠ 0} (C + σ)` of the core part of a source. -/
def coreWeight (C σ : Plane → ℝ) (y : Plane) : ℝ := if C y = 0 then 0 else C y + σ y

/-- The restriction `1_{C ≠ 0} f` of a function to the core. -/
def coreRestrict (C f : Plane → ℝ) (y : Plane) : ℝ := if C y = 0 then 0 else f y

section Multipliers

variable {C σ : Plane → ℝ}

theorem measurable_coreMul (hC : Measurable C) (hσ : Measurable σ) :
    Measurable (coreMul C σ) := by
  unfold coreMul
  exact Measurable.ite (measurableSet_eq_fun hC measurable_const) measurable_const
    (hC.add hσ).sqrt

theorem measurable_tailMul (hC : Measurable C) (hσ : Measurable σ) :
    Measurable (tailMul C σ) := by
  unfold tailMul
  exact Measurable.ite (measurableSet_eq_fun hC measurable_const) (hC.add hσ).sqrt
    measurable_const

theorem measurable_coreWeight (hC : Measurable C) (hσ : Measurable σ) :
    Measurable (coreWeight C σ) := by
  unfold coreWeight
  exact Measurable.ite (measurableSet_eq_fun hC measurable_const) measurable_const (hC.add hσ)

theorem measurable_coreRestrict {f : Plane → ℝ} (hC : Measurable C) (hf : Measurable f) :
    Measurable (coreRestrict C f) := by
  unfold coreRestrict
  exact Measurable.ite (measurableSet_eq_fun hC measurable_const) measurable_const hf

theorem bdd_sqrt_add (hC : ∃ B, ∀ y, C y ≤ B) (hσ : ∃ B, ∀ y, σ y ≤ B) :
    ∃ b, ∀ y, |√(C y + σ y)| ≤ b := by
  obtain ⟨B₁, hB₁⟩ := hC
  obtain ⟨B₂, hB₂⟩ := hσ
  exact ⟨√(B₁ + B₂), fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add (hB₁ y) (hB₂ y))⟩

theorem bdd_coreMul (hC : ∃ B, ∀ y, C y ≤ B) (hσ : ∃ B, ∀ y, σ y ≤ B) :
    ∃ b, ∀ y, |coreMul C σ y| ≤ b := by
  obtain ⟨b, hb⟩ := bdd_sqrt_add hC hσ
  refine ⟨b, fun y => ?_⟩
  unfold coreMul
  split_ifs
  · rw [abs_zero]; exact (abs_nonneg _).trans (hb y)
  · exact hb y

theorem bdd_tailMul (hC : ∃ B, ∀ y, C y ≤ B) (hσ : ∃ B, ∀ y, σ y ≤ B) :
    ∃ b, ∀ y, |tailMul C σ y| ≤ b := by
  obtain ⟨b, hb⟩ := bdd_sqrt_add hC hσ
  refine ⟨b, fun y => ?_⟩
  unfold tailMul
  split_ifs
  · exact hb y
  · rw [abs_zero]; exact (abs_nonneg _).trans (hb y)

theorem coreWeight_nonneg (hC0 : ∀ y, 0 ≤ C y) (hσ0 : ∀ y, 0 ≤ σ y) (y : Plane) :
    0 ≤ coreWeight C σ y := by
  unfold coreWeight
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hC0 y) (hσ0 y)

/-- `|1_{C ≠ 0} √(C + σ) f| = √(1_{C ≠ 0} (C + σ)) |1_{C ≠ 0} f|`. -/
theorem abs_coreMul_mul (f : Plane → ℝ) (y : Plane) :
    |coreMul C σ y * f y| = √(coreWeight C σ y) * |coreRestrict C f y| := by
  unfold coreMul coreWeight coreRestrict
  split_ifs <;> simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `(1_{C = 0} √(C + σ))² ≤ σ`. -/
theorem tailMul_sq_le (hC0 : ∀ y, 0 ≤ C y) (hσ0 : ∀ y, 0 ≤ σ y) (y : Plane) :
    tailMul C σ y ^ 2 ≤ σ y := by
  unfold tailMul
  split_ifs with h
  · rw [Real.sq_sqrt (add_nonneg (hC0 y) (hσ0 y)), h, zero_add]
  · simpa using hσ0 y

theorem coreMul_add_tailMul (y : Plane) : √(C y + σ y) = coreMul C σ y + tailMul C σ y := by
  unfold coreMul tailMul
  split_ifs <;> ring

end Multipliers

/-- At a point `y` of the core of `a`, the potential of the weights `1_{C_b ≠ 0}(C_b + σ_b)` of
the other sources is at most `m₀ e^{1/2} e^{−r/4} corePackC + 4 ε_σ`. -/
theorem sum_pot_coreWeight_le {ι : Type*} [DecidableEq ι] (S : Finset ι) {Cc σ : ι → Plane → ℝ}
    {k r m₀ εσ : ℝ} (hk : 1 / 2 ≤ k) (hr : 1 ≤ r) (hm₀ : 0 ≤ m₀) (hCm : ∀ a, Measurable (Cc a))
    (hC0 : ∀ a y, 0 ≤ Cc a y) (hCi : ∀ a, Integrable (Cc a)) (hσm : ∀ a, Measurable (σ a))
    (hσ0 : ∀ a y, 0 ≤ σ a y)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ y y', Cc a y ≠ 0 → Cc b y' ≠ 0 → r ≤ dist y y')
    (hmass : ∀ a ∈ S, ∫ y, Cc a y ≤ m₀) (hεσ : ∀ y, ∑ a ∈ S, σ a y ≤ εσ) {a : ι} (ha : a ∈ S)
    {y : Plane} (hy : Cc a y ≠ 0) :
    ∑ b ∈ S.erase a, pot k (coreWeight (Cc b) (σ b)) y ≤
      ENNReal.ofReal (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * corePackC + 4 * εσ) := by
  have hk0 : 0 < k := by linarith
  have hεσ0 : 0 ≤ εσ := (Finset.sum_nonneg fun b _ => hσ0 b y).trans (hεσ y)
  have hc0 : 0 ≤ m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * corePackC :=
    mul_nonneg (mul_nonneg (mul_nonneg hm₀ (Real.exp_pos _).le) (Real.exp_pos _).le)
      corePackC_pos.le
  calc ∑ b ∈ S.erase a, pot k (coreWeight (Cc b) (σ b)) y
      ≤ ∑ b ∈ S.erase a, (pot k (Cc b) y + pot k (σ b) y) := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine (pot_mono (W₂ := fun y' => Cc b y' + σ b y') (fun y' => ?_) y).trans
          (pot_add (hCm b) (hC0 b) (hσ0 b) y).le
        unfold coreWeight
        split_ifs
        · exact add_nonneg (hC0 b y') (hσ0 b y')
        · exact le_rfl
    _ = ∑ b ∈ S.erase a, pot k (Cc b) y + pot k (fun y' => ∑ b ∈ S.erase a, σ b y') y := by
        rw [Finset.sum_add_distrib, pot_finset_sum _ hσm hσ0]
    _ ≤ ENNReal.ofReal (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * corePackC) +
          ENNReal.ofReal (4 * εσ) := by
        gcongr
        · exact sum_pot_cores_le S hk hr hm₀ hC0 hCi hsep hmass ha hy
        · refine (pot_mono (W₂ := fun _ => εσ) (fun y' => ?_) y).trans ?_
          · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a S)
              fun b _ _ => hσ0 b y').trans (hεσ y')
          · rw [pot_const hk0 hεσ0]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hεσ0 (show 0 ≤ 4 * k ^ 2 - 1 by nlinarith)]
    _ = _ := (ENNReal.ofReal_add hc0 (by positivity)).symm

/-- **Core–core couplings** (Schur test with the weights `1_{C_a ≠ 0} (C_a + σ_a)`): for
`r`-separated cores of masses `≤ m₀` and tails `Σ_a σ_a ≤ ε_σ`,
`Σ_{a ≠ b} |⟪c_a, G c_b⟫| ≤ 2 (m₀ e^{1/2} e^{−r/4} corePackC + 4 ε_σ) Σ_a ‖f_a‖²`,
`c_a = 1_{C_a ≠ 0} √(C_a + σ_a) f_a`. -/
theorem sum_abs_inner_core_le {ι : Type*} [DecidableEq ι] (S : Finset ι) {Cc σ : ι → Plane → ℝ}
    {k r m₀ εσ : ℝ} (hk : 1 / 2 ≤ k) (hr : 1 ≤ r) (hm₀ : 0 ≤ m₀) (hCm : ∀ a, Measurable (Cc a))
    (hC0 : ∀ a y, 0 ≤ Cc a y) (hCb : ∀ a, ∃ B, ∀ y, Cc a y ≤ B) (hCi : ∀ a, Integrable (Cc a))
    (hσm : ∀ a, Measurable (σ a)) (hσ0 : ∀ a y, 0 ≤ σ a y) (hσb : ∀ a, ∃ B, ∀ y, σ a y ≤ B)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ y y', Cc a y ≠ 0 → Cc b y' ≠ 0 → r ≤ dist y y')
    (hmass : ∀ a ∈ S, ∫ y, Cc a y ≤ m₀) (hεσ : ∀ y, ∑ a ∈ S, σ a y ≤ εσ) (f : ι → L2) :
    ∑ a ∈ S, ∑ b ∈ S.erase a,
      |⟪bddMulL2 (coreMul (Cc a) (σ a)) (f a),
        LTFixedRank.resolvent 0 k (bddMulL2 (coreMul (Cc b) (σ b)) (f b))⟫_ℝ| ≤
      2 * (m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * corePackC + 4 * εσ) *
        ∑ a ∈ S, ‖f a‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  set M := m₀ * Real.exp (1 / 2) * Real.exp (-(r / 4)) * corePackC + 4 * εσ with hM
  have hεσ0 : 0 ≤ εσ := by
    have := hεσ 0
    exact (Finset.sum_nonneg fun b _ => hσ0 b 0).trans this
  have hM0 : 0 ≤ M :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm₀ (Real.exp_pos _).le)
      (Real.exp_pos _).le) corePackC_pos.le) (by positivity)
  have hφm : ∀ a, Measurable (coreRestrict (Cc a) (f a)) := fun a =>
    measurable_coreRestrict (hCm a) (Lp.stronglyMeasurable (f a)).measurable
  have hPm : ∀ a, Measurable (coreWeight (Cc a) (σ a)) := fun a =>
    measurable_coreWeight (hCm a) (hσm a)
  have hP0 : ∀ a y, 0 ≤ coreWeight (Cc a) (σ a) y := fun a =>
    coreWeight_nonneg (hC0 a) (hσ0 a)
  have hcoe : ∀ a, ∀ᵐ y, |(bddMulL2 (coreMul (Cc a) (σ a)) (f a) : Plane → ℝ) y| ≤
      √(coreWeight (Cc a) (σ a) y) * |coreRestrict (Cc a) (f a) y| := by
    intro a
    filter_upwards [coeFn_bddMulL2 (measurable_coreMul (hCm a) (hσm a))
      (bdd_coreMul (hCb a) (hσb a)) (f a)] with y hy
    rw [hy, abs_coreMul_mul]
  set X : ι → ι → ℝ≥0∞ := fun a b =>
    ∫⁻ y, ENNReal.ofReal (coreRestrict (Cc a) (f a) y ^ 2) * pot k (coreWeight (Cc b) (σ b)) y
    with hX
  have hpair : ∀ a b, ENNReal.ofReal |⟪bddMulL2 (coreMul (Cc a) (σ a)) (f a),
      LTFixedRank.resolvent 0 k (bddMulL2 (coreMul (Cc b) (σ b)) (f b))⟫_ℝ| ≤ X a b + X b a :=
    fun a b => ofReal_abs_inner_le_pot hk0 (hPm a) (hPm b) (hφm a) (hφm b) (hP0 a) (hP0 b)
      (hcoe a) (hcoe b)
  have hrow : ∀ a ∈ S, ∑ b ∈ S.erase a, X a b ≤
      ENNReal.ofReal M * ENNReal.ofReal (‖f a‖ ^ 2) := by
    intro a ha
    have hmeas : ∀ b ∈ S.erase a, Measurable fun y =>
        ENNReal.ofReal (coreRestrict (Cc a) (f a) y ^ 2) * pot k (coreWeight (Cc b) (σ b)) y :=
      fun b _ => ((hφm a).pow_const 2).ennreal_ofReal.mul (measurable_pot k (hPm b))
    calc ∑ b ∈ S.erase a, X a b = ∫⁻ y, ∑ b ∈ S.erase a,
          ENNReal.ofReal (coreRestrict (Cc a) (f a) y ^ 2) * pot k (coreWeight (Cc b) (σ b)) y :=
          (lintegral_finsetSum _ hmeas).symm
      _ = ∫⁻ y, ENNReal.ofReal (coreRestrict (Cc a) (f a) y ^ 2) *
          ∑ b ∈ S.erase a, pot k (coreWeight (Cc b) (σ b)) y := by
          refine lintegral_congr fun y => ?_
          rw [Finset.mul_sum]
      _ ≤ ∫⁻ y, ENNReal.ofReal M * ENNReal.ofReal ((f a : Plane → ℝ) y ^ 2) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : Cc a y = 0
          · simp [coreRestrict, hy]
          · have h1 := sum_pot_coreWeight_le S hk hr hm₀ hCm hC0 hCi hσm hσ0 hsep hmass hεσ ha hy
            rw [coreRestrict, ite_eq_right hy, mul_comm (ENNReal.ofReal M)]
            exact mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal M * ENNReal.ofReal (‖f a‖ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, norm_sq_eq_integral_sq,
            ofReal_integral_eq_lintegral_ofReal (Lp.memLp (f a)).integrable_sq
              (ae_of_all _ fun y => sq_nonneg _)]
  have hswap : ∑ a ∈ S, ∑ b ∈ S.erase a, X b a = ∑ a ∈ S, ∑ b ∈ S.erase a, X a b := by
    refine Finset.sum_comm' fun a b => ?_
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨Ne.symm h2, h1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, Ne.symm h1, h3⟩
  have hsum : ∑ a ∈ S, ∑ b ∈ S.erase a, ENNReal.ofReal |⟪bddMulL2 (coreMul (Cc a) (σ a)) (f a),
      LTFixedRank.resolvent 0 k (bddMulL2 (coreMul (Cc b) (σ b)) (f b))⟫_ℝ| ≤
      ENNReal.ofReal (2 * M * ∑ a ∈ S, ‖f a‖ ^ 2) := by
    calc _ ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, (X a b + X b a) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
      _ = 2 * ∑ a ∈ S, ∑ b ∈ S.erase a, X a b := by
          simp_rw [Finset.sum_add_distrib]
          rw [hswap, two_mul]
      _ ≤ 2 * ∑ a ∈ S, ENNReal.ofReal M * ENNReal.ofReal (‖f a‖ ^ 2) := by
          gcongr with a ha
          exact hrow a ha
      _ = ENNReal.ofReal (2 * M * ∑ a ∈ S, ‖f a‖ ^ 2) := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg _),
            ← ENNReal.ofReal_mul hM0, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          simp
  have hF0 : 0 ≤ ∑ a ∈ S, ‖f a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) hM0) hF0),
    ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun b _ => abs_nonneg _]
  exact hsum

end LTSmallExp.Comparison.BandGaps.Offsite
