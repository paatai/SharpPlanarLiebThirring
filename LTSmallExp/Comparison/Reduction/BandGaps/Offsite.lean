import LTSmallExp.Comparison.Reduction.BandGaps.OffsiteSchur

/-!
# Off-site interactions of complementary sources

For wells `Y_a = C_a + σ_a` (`a ∈ S`) whose cores have `r`-separated supports, total core mass at
most `m₀` each and tails summing pointwise to at most `ε_σ`, and a nonnegative bounded piece `D`
with the form bound `∫ D w² ≤ ε_D ‖w‖²_{H¹}`, the interactions between the sources `√Y_a f_a` and
`√D f_M` under `G = (−Δ + k²)⁻¹` are small:
`⟪ν, G ν⟫ ≤ Σ_a ⟪s_a, G s_a⟫ + ⟪s_M, G s_M⟫ + C₀(m₀ e^{−r/8} + √ε_σ + √ε_D)(Σ_a ‖f_a‖² + ‖f_M‖²)`,
`ν = Σ_a s_a + s_M`. The `D`-piece alone has `⟪s_M, G s_M⟫ ≤ 4 ε_D ‖f_M‖²`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.Offsite

open LTFixedRank (L2 H1 toL2 innerU)

/-- **The `D`-piece** : `⟪√D f, G √D f⟫ ≤ 4 ε_D ‖f‖²` for `k ≥ 1/2`. -/
theorem mid_le {D : Plane → ℝ} {k εD : ℝ} (hk : 1 / 2 ≤ k) (hεD0 : 0 ≤ εD)
    (hDm : Measurable D) (hD0 : ∀ y, 0 ≤ D y) (hDb : ∃ B, ∀ y, D y ≤ B)
    (hεD : ∀ w : H1, ∫ y, D y * toL2 w y ^ 2 ≤ εD * ‖w‖ ^ 2) (f : L2) :
    ⟪bddMulL2 (fun y => Real.sqrt (D y)) f,
      LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (D y)) f)⟫_ℝ ≤
      4 * εD * ‖f‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  obtain ⟨B, hB⟩ := hDb
  have hTm : Measurable fun y => Real.sqrt (D y) := hDm.sqrt
  have hTb : ∃ b, ∀ y, |Real.sqrt (D y)| ≤ b := ⟨Real.sqrt B, fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hB y)⟩
  obtain ⟨w, hw, hweak⟩ := exists_weak_free hk0 (bddMulL2 (fun y => Real.sqrt (D y)) f)
  have hX0 := inner_resolvent_self_nonneg hk0 (bddMulL2 (fun y => Real.sqrt (D y)) f)
  have hXw := inner_resolvent_eq_innerU hweak hw
  have hXf : ⟪bddMulL2 (fun y => Real.sqrt (D y)) f,
      LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (D y)) f)⟫_ℝ =
      ⟪f, bddMulL2 (fun y => Real.sqrt (D y)) (toL2 w)⟫_ℝ := by
    rw [← hw, inner_bddMulL2_comm hTm hTb]
  have hDw : ‖bddMulL2 (fun y => Real.sqrt (D y)) (toL2 w)‖ ^ 2 ≤ εD * ‖w‖ ^ 2 := by
    rw [norm_bddMulL2_sq hTm hTb]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans_le (hεD w)
    simp only [Real.sq_sqrt (hD0 y)]
  have hw4 : ‖w‖ ^ 2 ≤ 4 * innerU k w w := by
    have hmin : 1 / 4 ≤ min 1 (k ^ 2) := le_min (by norm_num) (by nlinarith)
    nlinarith [LTFixedRank.innerU_self_ge k w, sq_nonneg ‖w‖]
  set X := ⟪bddMulL2 (fun y => Real.sqrt (D y)) f,
      LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (D y)) f)⟫_ℝ
  have hXle : X ≤ ‖f‖ * ‖bddMulL2 (fun y => Real.sqrt (D y)) (toL2 w)‖ := by
    rw [hXf]; exact real_inner_le_norm _ _
  have hw4' : ‖w‖ ^ 2 ≤ 4 * X := by rw [hXw]; exact hw4
  have hsq : X ^ 2 ≤ ‖f‖ ^ 2 * (4 * εD * X) := by
    calc X ^ 2 ≤ (‖f‖ * ‖bddMulL2 (fun y => Real.sqrt (D y)) (toL2 w)‖) ^ 2 :=
          pow_le_pow_left₀ hX0 hXle 2
      _ = ‖f‖ ^ 2 * ‖bddMulL2 (fun y => Real.sqrt (D y)) (toL2 w)‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖f‖ ^ 2 * (εD * (4 * X)) :=
          mul_le_mul_of_nonneg_left (hDw.trans (mul_le_mul_of_nonneg_left hw4' hεD0))
            (sq_nonneg _)
      _ = ‖f‖ ^ 2 * (4 * εD * X) := by ring
  rcases hX0.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; positivity

/-- The constant `4√2 + 12 + 2 e^{1/2} corePackC` of the core–core couplings. -/
def coreCoupC : ℝ := 4 * Real.sqrt 2 + 12 + 2 * (Real.exp (1 / 2) * corePackC)

theorem coreCoupC_pos : 0 < coreCoupC := by
  have := corePackC_pos
  unfold coreCoupC
  positivity

/-- The constant `coreCoupC + 4 √(2 + 2 coreCoupC) + 4` of the well sum. -/
def wellSumC : ℝ := coreCoupC + 4 * Real.sqrt (2 + 2 * coreCoupC) + 4

theorem wellSumC_pos : 0 < wellSumC := by
  have := coreCoupC_pos
  unfold wellSumC
  positivity

/-- `|⟪u, G v⟫| ≤ a b F` when `⟪u, G u⟫ ≤ a² F` and `⟪v, G v⟫ ≤ b² F`. -/
theorem abs_inner_resolvent_le_mul {k a b F : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : 0 ≤ F) {u v : L2} (hu : ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ ≤ a ^ 2 * F)
    (hv : ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ ≤ b ^ 2 * F) :
    |⟪u, LTFixedRank.resolvent 0 k v⟫_ℝ| ≤ a * b * F := by
  have h := abs_inner_resolvent_le hk (mul_nonneg ha (Real.sqrt_nonneg F))
    (mul_nonneg hb (Real.sqrt_nonneg F)) (by rwa [mul_pow, Real.sq_sqrt hF])
    (by rwa [mul_pow, Real.sq_sqrt hF])
  calc _ ≤ a * Real.sqrt F * (b * Real.sqrt F) := h
    _ = a * b * (Real.sqrt F * Real.sqrt F) := by ring
    _ = a * b * F := by rw [Real.mul_self_sqrt hF]

/-- **Assembly of the well sources** from a core/tail split `s_a = c_a + τ_a`: if
`⟪s_a, G s_a⟫ ≤ 2 g_a²`, `⟪τ_a, G τ_a⟫ ≤ 4 e² g_a²`, `⟪Σ τ_a, G Σ τ_a⟫ ≤ 4 e² F` and
`Σ_{a ≠ b} |⟪c_a, G c_b⟫| ≤ 2 (e^{1/2} corePackC μ + 4 e²) F`, where `F = Σ g_a²` and
`e, μ ∈ [0, 1]`, then `⟪Σ s_a, G Σ s_a⟫ ≤ Σ ⟪s_a, G s_a⟫ + wellSumC (μ + e) F`. -/
theorem inner_resolvent_sum_le_of_split {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {k e μ : ℝ} (hk : 0 < k) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {s c τ : ι → L2} {g : ι → ℝ} (hsct : ∀ a, s a = c a + τ a)
    (hs : ∀ a ∈ S, ⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ ≤ 2 * g a ^ 2)
    (hτ : ∀ a ∈ S, ⟪τ a, LTFixedRank.resolvent 0 k (τ a)⟫_ℝ ≤ 4 * e ^ 2 * g a ^ 2)
    (hτS : ⟪∑ a ∈ S, τ a, LTFixedRank.resolvent 0 k (∑ a ∈ S, τ a)⟫_ℝ ≤
      4 * e ^ 2 * ∑ a ∈ S, g a ^ 2)
    (hcc : ∑ a ∈ S, ∑ b ∈ S.erase a, |⟪c a, LTFixedRank.resolvent 0 k (c b)⟫_ℝ| ≤
      2 * (Real.exp (1 / 2) * corePackC * μ + 4 * e ^ 2) * ∑ a ∈ S, g a ^ 2) :
    ⟪∑ a ∈ S, s a, LTFixedRank.resolvent 0 k (∑ a ∈ S, s a)⟫_ℝ ≤
      ∑ a ∈ S, ⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ +
        wellSumC * (μ + e) * ∑ a ∈ S, g a ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ a ∈ S, g a ^ 2 := ⟨_, rfl⟩
  rw [← hF] at hτS hcc ⊢
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun a _ => sq_nonneg (g a)
  have hK : 0 ≤ Real.exp (1 / 2) * corePackC := mul_nonneg (Real.exp_pos _).le corePackC_pos.le
  have hcc0 := coreCoupC_pos
  have hee : e ^ 2 ≤ e := by nlinarith
  have hQS : ∑ a ∈ S, ⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ ≤ 2 * F := by
    rw [hF, Finset.mul_sum]; exact Finset.sum_le_sum hs
  have hQc : ∀ a ∈ S, ⟪c a, LTFixedRank.resolvent 0 k (c a)⟫_ℝ ≤
      ⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ + (4 * Real.sqrt 2 * e + 4 * e ^ 2) * g a ^ 2 := by
    intro a ha
    have e1 := inner_resolvent_add_self hk (c a) (τ a)
    have e2 : ⟪c a + τ a, LTFixedRank.resolvent 0 k (τ a)⟫_ℝ =
        ⟪c a, LTFixedRank.resolvent 0 k (τ a)⟫_ℝ + ⟪τ a, LTFixedRank.resolvent 0 k (τ a)⟫_ℝ :=
      inner_add_left _ _ _
    rw [← hsct a] at e1 e2
    have hB := abs_le.1 (abs_inner_resolvent_le_mul hk (Real.sqrt_nonneg 2)
      (by positivity : 0 ≤ 2 * e) (sq_nonneg (g a))
      ((hs a ha).trans_eq (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]))
      ((hτ a ha).trans_eq (by ring)))
    linarith [hB.1, hτ a ha]
  have hQcS : ⟪∑ a ∈ S, c a, LTFixedRank.resolvent 0 k (∑ a ∈ S, c a)⟫_ℝ ≤
      ∑ a ∈ S, ⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ + coreCoupC * (μ + e) * F := by
    rw [inner_resolvent_sum_self k S c]
    have h1 : ∑ a ∈ S, (⟪c a, LTFixedRank.resolvent 0 k (c a)⟫_ℝ +
          ∑ b ∈ S.erase a, ⟪c a, LTFixedRank.resolvent 0 k (c b)⟫_ℝ) ≤
        ∑ a ∈ S, (⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ +
          (4 * Real.sqrt 2 * e + 4 * e ^ 2) * g a ^ 2) +
          ∑ a ∈ S, ∑ b ∈ S.erase a, |⟪c a, LTFixedRank.resolvent 0 k (c b)⟫_ℝ| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a ha =>
        add_le_add (hQc a ha) (Finset.sum_le_sum fun b _ => le_abs_self _)
    have h2 : ∑ a ∈ S, (⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ +
          (4 * Real.sqrt 2 * e + 4 * e ^ 2) * g a ^ 2) =
        ∑ a ∈ S, ⟪s a, LTFixedRank.resolvent 0 k (s a)⟫_ℝ +
          (4 * Real.sqrt 2 * e + 4 * e ^ 2) * F := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hF]
    have h3 : 4 * Real.sqrt 2 * e + 4 * e ^ 2 + 2 * (Real.exp (1 / 2) * corePackC * μ + 4 * e ^ 2)
        ≤ coreCoupC * (μ + e) := by
      unfold coreCoupC
      linarith [mul_nonneg (Real.sqrt_nonneg 2) hμ0, mul_nonneg hK he0]
    linarith [mul_le_mul_of_nonneg_right h3 hF0]
  have hQcS' : ⟪∑ a ∈ S, c a, LTFixedRank.resolvent 0 k (∑ a ∈ S, c a)⟫_ℝ ≤
      Real.sqrt (2 + 2 * coreCoupC) ^ 2 * F := by
    rw [Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show μ + e ≤ 2 by linarith) hcc0.le) hF0
    linarith
  have hsum : ∑ a ∈ S, s a = ∑ a ∈ S, c a + ∑ a ∈ S, τ a := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => hsct a
  rw [hsum, inner_resolvent_add_self hk]
  have hB := abs_le.1 (abs_inner_resolvent_le_mul hk (Real.sqrt_nonneg _)
    (by positivity : 0 ≤ 2 * e) hF0 hQcS' (hτS.trans_eq (by ring)))
  have h5 : coreCoupC * (μ + e) + 4 * Real.sqrt (2 + 2 * coreCoupC) * e + 4 * e ^ 2 ≤
      wellSumC * (μ + e) := by
    unfold wellSumC
    linarith [mul_nonneg (Real.sqrt_nonneg (2 + 2 * coreCoupC)) hμ0]
  linarith [hB.2, mul_le_mul_of_nonneg_right h5 hF0]

/-- **The well sum**: for cores with `r`-separated supports and masses `≤ m₀ ≤ 1`, tails
`Σ_a σ_a ≤ ε_σ ≤ 1` and `⟪s_a, G s_a⟫ ≤ 2 ‖f_a‖²`,
`⟪Σ_a s_a, G Σ_a s_a⟫ ≤ Σ_a ⟪s_a, G s_a⟫ + wellSumC (m₀ e^{−r/4} + √ε_σ) Σ_a ‖f_a‖²`,
`s_a = √(C_a + σ_a) f_a`. -/
theorem well_sum_le {ι : Type*} [DecidableEq ι] (S : Finset ι) {Cc σ : ι → Plane → ℝ}
    {k r m₀ εσ : ℝ} (hk : 1 / 2 ≤ k) (hr : 1 ≤ r) (hm₀ : 0 ≤ m₀) (hm₁ : m₀ ≤ 1)
    (hεσ0 : 0 ≤ εσ) (hεσ1 : εσ ≤ 1) (hCm : ∀ a, Measurable (Cc a)) (hC0 : ∀ a y, 0 ≤ Cc a y)
    (hCb : ∀ a, ∃ B, ∀ y, Cc a y ≤ B) (hCi : ∀ a, Integrable (Cc a))
    (hσm : ∀ a, Measurable (σ a)) (hσ0 : ∀ a y, 0 ≤ σ a y) (hσb : ∀ a, ∃ B, ∀ y, σ a y ≤ B)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ y y', Cc a y ≠ 0 → Cc b y' ≠ 0 → r ≤ dist y y')
    (hmass : ∀ a ∈ S, ∫ y, Cc a y ≤ m₀) (hεσ : ∀ y, ∑ a ∈ S, σ a y ≤ εσ)
    (hsite : ∀ a ∈ S, ∀ h : L2,
      ⟪bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) h,
        LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) h)⟫_ℝ ≤
        2 * ‖h‖ ^ 2) (f : ι → L2) :
    ⟪∑ a ∈ S, bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a),
      LTFixedRank.resolvent 0 k
        (∑ a ∈ S, bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a))⟫_ℝ ≤
      ∑ a ∈ S, ⟪bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a),
        LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a))⟫_ℝ +
      wellSumC * (m₀ * Real.exp (-(r / 4)) + Real.sqrt εσ) * ∑ a ∈ S, ‖f a‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  have he : Real.sqrt εσ ^ 2 = εσ := Real.sq_sqrt hεσ0
  have hμ1 : m₀ * Real.exp (-(r / 4)) ≤ 1 := by
    have : Real.exp (-(r / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-(r / 4))]
  have hYm : ∀ a, Measurable fun y => Real.sqrt (Cc a y + σ a y) := fun a =>
    ((hCm a).add (hσm a)).sqrt
  have htm := fun a => measurable_tailMul (hCm a) (hσm a)
  have htb := fun a => bdd_tailMul (hCb a) (hσb a)
  have htσ : ∀ a y, tailMul (Cc a) (σ a) y ^ 2 ≤ σ a y := fun a =>
    tailMul_sq_le (hC0 a) (hσ0 a)
  refine inner_resolvent_sum_le_of_split S hk0 (Real.sqrt_nonneg εσ) (Real.sqrt_le_one.2 hεσ1)
    (mul_nonneg hm₀ (Real.exp_pos _).le) hμ1
    (s := fun a => bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a))
    (c := fun a => bddMulL2 (coreMul (Cc a) (σ a)) (f a))
    (τ := fun a => bddMulL2 (tailMul (Cc a) (σ a)) (f a)) (g := fun a => ‖f a‖)
    (fun a => bddMulL2_eq_add (hYm a) (bdd_sqrt_add (hCb a) (hσb a))
      (measurable_coreMul (hCm a) (hσm a)) (bdd_coreMul (hCb a) (hσb a)) (htm a) (htb a)
      (fun y => coreMul_add_tailMul y) (f a))
    (fun a ha => hsite a ha (f a)) (fun a ha => ?_) ?_ ?_
  · beta_reduce
    have hy : ∀ y, ∑ b ∈ ({a} : Finset ι), tailMul (Cc b) (σ b) y ^ 2 ≤ εσ := fun y => by
      rw [Finset.sum_singleton]
      exact (htσ a y).trans ((Finset.single_le_sum (fun b _ => hσ0 b y) ha).trans (hεσ y))
    have h := norm_sum_bddMulL2_sq_le {a} htm htb hy f
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    calc _ ≤ 4 * ‖bddMulL2 (tailMul (Cc a) (σ a)) (f a)‖ ^ 2 := inner_resolvent_self_le hk _
      _ ≤ 4 * (εσ * ‖f a‖ ^ 2) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 * Real.sqrt εσ ^ 2 * ‖f a‖ ^ 2 := by rw [he]; ring
  · beta_reduce
    have h := norm_sum_bddMulL2_sq_le S htm htb
      (fun y => (Finset.sum_le_sum fun a _ => htσ a y).trans (hεσ y)) f
    calc _ ≤ 4 * ‖∑ a ∈ S, bddMulL2 (tailMul (Cc a) (σ a)) (f a)‖ ^ 2 :=
          inner_resolvent_self_le hk _
      _ ≤ 4 * (εσ * ∑ a ∈ S, ‖f a‖ ^ 2) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 * Real.sqrt εσ ^ 2 * ∑ a ∈ S, ‖f a‖ ^ 2 := by rw [he]; ring
  · beta_reduce
    refine (sum_abs_inner_core_le S hk hr hm₀ hCm hC0 hCb hCi hσm hσ0 hσb hsep hmass hεσ
      f).trans_eq ?_
    rw [he]; ring

/-- **Off-site interactions** of complementary sources. -/
theorem offsite_le : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {ι : Type} (S : Finset ι) (Cc σ : ι → Plane → ℝ) (D : Plane → ℝ) (k r m₀ εσ εD : ℝ),
    1 / 2 ≤ k → k ≤ 2 → 1 ≤ r → 0 ≤ m₀ → m₀ ≤ 1 → 0 ≤ εσ → εσ ≤ 1 → 0 ≤ εD → εD ≤ 1 →
    (∀ a, Measurable (Cc a)) → (∀ a y, 0 ≤ Cc a y) → (∀ a, ∃ B, ∀ y, Cc a y ≤ B) →
    (∀ a, Integrable (Cc a)) →
    (∀ a, Measurable (σ a)) → (∀ a y, 0 ≤ σ a y) → (∀ a, ∃ B, ∀ y, σ a y ≤ B) →
    Measurable D → (∀ y, 0 ≤ D y) → (∃ B, ∀ y, D y ≤ B) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ y y', Cc a y ≠ 0 → Cc b y' ≠ 0 → r ≤ dist y y') →
    (∀ a ∈ S, ∫ y, Cc a y ≤ m₀) →
    (∀ y, ∑ a ∈ S, σ a y ≤ εσ) →
    (∀ a ∈ S, ∀ h : L2,
      ⟪bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) h,
        LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) h)⟫_ℝ ≤
        2 * ‖h‖ ^ 2) →
    (∀ w : H1, ∫ y, D y * toL2 w y ^ 2 ≤ εD * ‖w‖ ^ 2) →
    ∀ (f : ι → L2) (fM : L2),
      ⟪∑ a ∈ S, bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a) +
          bddMulL2 (fun y => Real.sqrt (D y)) fM,
        LTFixedRank.resolvent 0 k
          (∑ a ∈ S, bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a) +
            bddMulL2 (fun y => Real.sqrt (D y)) fM)⟫_ℝ ≤
        ∑ a ∈ S, ⟪bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a),
          LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a))⟫_ℝ +
        ⟪bddMulL2 (fun y => Real.sqrt (D y)) fM,
          LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (D y)) fM)⟫_ℝ +
        C₀ * (m₀ * Real.exp (-(r / 8)) + Real.sqrt εσ + Real.sqrt εD) *
          (∑ a ∈ S, ‖f a‖ ^ 2 + ‖fM‖ ^ 2) := by
  refine ⟨wellSumC + 2 * Real.sqrt (2 + 2 * wellSumC), by have := wellSumC_pos; positivity, ?_⟩
  intro ι S Cc σ D k r m₀ εσ εD hk hk2 hr hm₀ hm₁ hεσ0 hεσ1 hεD0 hεD1 hCm hC0 hCb hCi hσm hσ0
    hσb hDm hD0 hDb hsep hmass hεσ hsite hεD f fM
  classical
  have hk0 : 0 < k := by linarith
  have hws := wellSumC_pos
  have hwell := well_sum_le S hk hr hm₀ hm₁ hεσ0 hεσ1 hCm hC0 hCb hCi hσm hσ0 hσb hsep hmass
    hεσ hsite f
  have hmid := mid_le hk hεD0 hDm hD0 hDb hεD fM
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ a ∈ S, ‖f a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ a ∈ S, bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = bddMulL2 (fun y => Real.sqrt (D y)) fM := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ a ∈ S, ⟪bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a),
      LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Cc a y + σ a y)) (f a))⟫_ℝ :=
    ⟨_, rfl⟩
  have hq2 : q ≤ 2 * F := by
    rw [hq, hF, Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => hsite a ha (f a)
  rw [← hF, ← hu, ← hq] at hwell
  rw [← hv] at hmid
  rw [← hF, ← hu, ← hv, ← hq, inner_resolvent_add_self hk0]
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun a _ => sq_nonneg _
  have hZ0 : 0 ≤ F + ‖fM‖ ^ 2 := add_nonneg hF0 (sq_nonneg _)
  have hμ8 : m₀ * Real.exp (-(r / 4)) ≤ m₀ * Real.exp (-(r / 8)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm₀
  have hE8 : 0 ≤ m₀ * Real.exp (-(r / 8)) := mul_nonneg hm₀ (Real.exp_pos _).le
  have hE1 : m₀ * Real.exp (-(r / 4)) + Real.sqrt εσ ≤
      m₀ * Real.exp (-(r / 8)) + Real.sqrt εσ + Real.sqrt εD := by
    linarith [Real.sqrt_nonneg εD]
  have hE2 : Real.sqrt εD ≤ m₀ * Real.exp (-(r / 8)) + Real.sqrt εσ + Real.sqrt εD := by
    linarith [Real.sqrt_nonneg εσ]
  have hE0 : 0 ≤ m₀ * Real.exp (-(r / 8)) + Real.sqrt εσ + Real.sqrt εD :=
    (Real.sqrt_nonneg εD).trans hE2
  have hμ1 : m₀ * Real.exp (-(r / 4)) ≤ 1 := by
    have : Real.exp (-(r / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-(r / 4))]
  have hQu : ⟪u, LTFixedRank.resolvent 0 k u⟫_ℝ ≤ Real.sqrt (2 + 2 * wellSumC) ^ 2 * F := by
    rw [Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show m₀ * Real.exp (-(r / 4)) + Real.sqrt εσ ≤ 2 by
        linarith [Real.sqrt_le_one.2 hεσ1]) hws.le) hF0
    linarith
  have hQv : ⟪v, LTFixedRank.resolvent 0 k v⟫_ℝ ≤ (2 * Real.sqrt εD * ‖fM‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hεD0]; linarith
  have hB := abs_le.1 (abs_inner_resolvent_le hk0
    (mul_nonneg (Real.sqrt_nonneg (2 + 2 * wellSumC)) (Real.sqrt_nonneg F)) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt hF0]; exact hQu) hQv)
  have hamgm : 2 * (Real.sqrt F * ‖fM‖) ≤ F + ‖fM‖ ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt F - ‖fM‖), Real.sq_sqrt hF0]
  have hc0 : 0 ≤ Real.sqrt (2 + 2 * wellSumC) := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hamgm (mul_nonneg hc0 (Real.sqrt_nonneg εD))
  have h2 := mul_le_mul_of_nonneg_right hE2 (mul_nonneg hc0 hZ0)
  have h3 : wellSumC * (m₀ * Real.exp (-(r / 4)) + Real.sqrt εσ) * F ≤
      wellSumC * (m₀ * Real.exp (-(r / 8)) + Real.sqrt εσ + Real.sqrt εD) * (F + ‖fM‖ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hE1 hws.le) (by linarith [sq_nonneg ‖fM‖]) hF0
      (mul_nonneg hws.le hE0)
  linarith [hB.2]

end LTSmallExp.Comparison.BandGaps.Offsite
