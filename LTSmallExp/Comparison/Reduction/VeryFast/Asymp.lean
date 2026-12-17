import LTSmallExp.Comparison.Reduction.VeryFast.Osc
import LTSmallExp.Selection.Extract.Core

/-!
# Very fast sites: the bookkeeping of constants (paper, Section 9, lines 1508–1529)

* For `γ ≤ 1` the scales satisfy `1 ≤ K ≤ γ^{-1}`, `T₀ ≤ γ^{-1}`, `d ≤ 1`.
* `mass_factor_le`: for `γ ≤ 1/3`, `L₁ ≥ c_L` and `E ≤ c_L`,
  `(E/L₁)^{1/p} S^{1/Q} ≤ (E/c_L)^{3/4} (1 + S)`; with `E = e^{-cJ}` the factor `(E/c_L)^{3/4}`
  is `e^{-cJ/2} e^{-cJ/4} / c_L^{3/4}` (`exp_div_rpow_eq`), and the factor `e^{-cJ/4}` absorbs
  every polynomial loss in `γ^{-1}` (`le_of_master`, `eventually_master`).
* `site_osc_arith`: the arithmetic of the oscillation terms of one site.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q)

/-! ### Scales for `γ ≤ 1` -/

theorem K_le_inv {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.K g ≤ g⁻¹ := by
  unfold Scales.K
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

theorem T₀_le_inv {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.T₀ g ≤ g⁻¹ := by
  unfold Scales.T₀
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

theorem one_le_K {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.K g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

theorem d₀'_le_one {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.d₀' g ≤ 1 :=
  Real.rpow_le_one hg.le hg1 (by norm_num)

/-! ### The mass factor -/

theorem mass_factor_le {g E L₁ cL S : ℝ} (hg : 0 < g) (hg3 : g ≤ 1 / 3) (hE : 0 < E)
    (hcL : 0 < cL) (hL₁ : cL ≤ L₁) (hEc : E ≤ cL) (hS : 0 ≤ S) :
    (E / L₁) ^ (1 / p g) * S ^ (1 / Q g) ≤ (E / cL) ^ ((3 : ℝ) / 4) * (1 + S) := by
  have hL₁0 : 0 < L₁ := hcL.trans_le hL₁
  have h1 : E / L₁ ≤ E / cL := div_le_div_of_nonneg_left hE.le hcL hL₁
  have h2 : E / cL ≤ 1 := (div_le_one hcL).2 hEc
  have hp : 3 / 4 ≤ 1 / p g := by
    rw [le_div_iff₀ (LTFixedRank.Exps.p_pos hg)]; simp only [LTFixedRank.Exps.p]; linarith
  have hQ0 : 0 ≤ 1 / Q g := (one_div_pos.2 (LTFixedRank.Exps.Q_pos hg)).le
  have hQ1 : 1 / Q g ≤ 1 := by
    rw [div_le_one (LTFixedRank.Exps.Q_pos hg)]; exact (LTFixedRank.Exps.one_lt_Q hg).le
  refine mul_le_mul ?_ (rpow_le_one_add hS hQ0 hQ1) (Real.rpow_nonneg hS _) (by positivity)
  calc (E / L₁) ^ (1 / p g) ≤ (E / L₁) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hE hL₁0) (h1.trans h2) hp
    _ ≤ (E / cL) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (div_pos hE hL₁0).le h1 (by norm_num)

theorem exp_div_rpow_eq {c J cL : ℝ} (hcL : 0 < cL) :
    (Real.exp (-(c * J)) / cL) ^ ((3 : ℝ) / 4) =
      Real.exp (-(c / 2 * J)) * Real.exp (-(c / 4 * J)) / cL ^ ((3 : ℝ) / 4) := by
  rw [Real.div_rpow (Real.exp_pos _).le hcL.le, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

theorem le_of_master {X e2 e4 cLq P B : ℝ} (hX : X = e2 * e4 / cLq) (hcLq : 0 < cLq)
    (he2 : 0 ≤ e2) (he4 : 0 ≤ e4) (hP : P ≤ B) (hm : e4 * B ≤ cLq) : X * P ≤ e2 := by
  rw [hX, div_mul_eq_mul_div, div_le_iff₀ hcLq, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hP he4).trans hm) he2

theorem eventually_master {c A cLq N : ℝ} (hc : 0 < c) (hA : 0 < A) (hcLq : 0 < cLq) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c / 4 * Scales.J g)) * (A * g ^ (-N)) ≤ cLq := by
  filter_upwards [Selection.Extract.eventually_exp_neg_J_le (c := c / 4) (C := cLq / A) (N := N)
    (by positivity) (by positivity), self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have hgN : 0 < g ^ N := Real.rpow_pos_of_pos hg0 N
  calc Real.exp (-(c / 4 * Scales.J g)) * (A * g ^ (-N))
      ≤ cLq / A * g ^ N * (A * g ^ (-N)) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = cLq := by rw [Real.rpow_neg hg0.le]; field_simp

/-- For `γ ≤ 1`: `γ^{-a} ≤ γ^{-b}` if `a ≤ b`. -/
theorem rpow_neg_le_rpow_neg {g a b : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hab : a ≤ b) :
    g ^ (-a) ≤ g ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)

theorem one_le_rpow_neg {g a : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ha : 0 ≤ a) : 1 ≤ g ^ (-a) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)

/-! ### Polynomial losses -/

theorem rpow_neg_N_eq {g C₁ C₃ : ℝ} (hg : 0 < g) :
    g ^ (-(4 + 2 * C₁ + C₃)) = g⁻¹ ^ 4 * g ^ (-C₁) * g ^ (-C₁) * g ^ (-C₃) := by
  rw [show -(4 + 2 * C₁ + C₃) = ((-(4 : ℝ) + -C₁) + -C₁) + -C₃ by ring,
    Real.rpow_add hg, Real.rpow_add hg, Real.rpow_add hg, Real.rpow_neg hg.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

theorem loss₁_le {g K C₃ : ℝ} (hK1 : 1 ≤ K) (hKg : K ≤ g⁻¹) (hC₃ : 0 ≤ C₃) :
    16 * K ^ 2 * (5 + 1280 * K ^ 2 * C₃) ≤ 16 * (5 + 1280 * C₃) * g⁻¹ ^ 4 := by
  have h1 : K ^ 2 ≤ K ^ 4 := by
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith [mul_le_mul_of_nonneg_left hK2 (sq_nonneg K)]
  have h2 : K ^ 4 ≤ g⁻¹ ^ 4 := pow_le_pow_left₀ (by linarith) hKg 4
  calc 16 * K ^ 2 * (5 + 1280 * K ^ 2 * C₃) = 80 * K ^ 2 + 20480 * C₃ * K ^ 4 := by ring
    _ ≤ 80 * K ^ 4 + 20480 * C₃ * K ^ 4 := by linarith
    _ = 16 * (5 + 1280 * C₃) * K ^ 4 := by ring
    _ ≤ 16 * (5 + 1280 * C₃) * g⁻¹ ^ 4 := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem loss₂_le {g K M C₁ C₃ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hK1 : 1 ≤ K) (hKg : K ≤ g⁻¹)
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) :
    5 * (16 * K ^ 2 * (250 * M * K ^ 2) + 1000 * K ^ 2) * C₁ * g ^ (-C₁) * (8 * K) ^ C₁ +
        20 * (8 * K) ^ 2 * C₃ * (1 + M) * g ^ (-C₃) * (16 * K ^ 2) ≤
      (5 * (4000 * M + 1000) * C₁ * 8 ^ C₁ + 20480 * C₃ * (1 + M)) *
        (g⁻¹ ^ 4 * g ^ (-C₁) * g ^ (-C₁) * g ^ (-C₃)) := by
  have hK0 : 0 ≤ K := by linarith
  have h1 : K ^ 2 ≤ K ^ 4 := by
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith [mul_le_mul_of_nonneg_left hK2 (sq_nonneg K)]
  have h2 : K ^ 4 ≤ g⁻¹ ^ 4 := pow_le_pow_left₀ hK0 hKg 4
  set a := g ^ (-C₁) with ha
  set b := g ^ (-C₃) with hb
  set y := g⁻¹ with hy
  have ha1 : 1 ≤ a := one_le_rpow_neg hg hg1 hC₁
  have hb1 : 1 ≤ b := one_le_rpow_neg hg hg1 hC₃
  have h8 : (8 * K) ^ C₁ ≤ 8 ^ C₁ * a := by
    calc (8 * K) ^ C₁ ≤ (8 * y) ^ C₁ := Real.rpow_le_rpow (by positivity) (by linarith) hC₁
      _ = 8 ^ C₁ * a := by
        rw [Real.mul_rpow (by norm_num) (by positivity), hy, Real.inv_rpow hg.le,
          ← Real.rpow_neg hg.le]
  have e1 : 16 * K ^ 2 * (250 * M * K ^ 2) + 1000 * K ^ 2 ≤ (4000 * M + 1000) * y ^ 4 := by
    have : 16 * K ^ 2 * (250 * M * K ^ 2) = 4000 * M * K ^ 4 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4000 * M)]
  have hfirst : 5 * (16 * K ^ 2 * (250 * M * K ^ 2) + 1000 * K ^ 2) * C₁ * a * (8 * K) ^ C₁ ≤
      5 * (4000 * M + 1000) * C₁ * 8 ^ C₁ * (y ^ 4 * a * a * b) := by
    calc 5 * (16 * K ^ 2 * (250 * M * K ^ 2) + 1000 * K ^ 2) * C₁ * a * (8 * K) ^ C₁
        ≤ 5 * ((4000 * M + 1000) * y ^ 4) * C₁ * a * (8 ^ C₁ * a) := by
          gcongr
      _ ≤ 5 * ((4000 * M + 1000) * y ^ 4) * C₁ * a * (8 ^ C₁ * a) * b :=
          le_mul_of_one_le_right (by positivity) hb1
      _ = 5 * (4000 * M + 1000) * C₁ * 8 ^ C₁ * (y ^ 4 * a * a * b) := by ring
  have hsecond : 20 * (8 * K) ^ 2 * C₃ * (1 + M) * b * (16 * K ^ 2) ≤
      20480 * C₃ * (1 + M) * (y ^ 4 * a * a * b) := by
    have haa : 1 ≤ a * a := one_le_mul_of_one_le_of_one_le ha1 ha1
    calc 20 * (8 * K) ^ 2 * C₃ * (1 + M) * b * (16 * K ^ 2)
        = 20480 * C₃ * (1 + M) * (K ^ 4 * b) := by ring
      _ ≤ 20480 * C₃ * (1 + M) * (y ^ 4 * b) := by gcongr
      _ ≤ 20480 * C₃ * (1 + M) * (y ^ 4 * b * (a * a)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) haa) (by positivity)
      _ = 20480 * C₃ * (1 + M) * (y ^ 4 * a * a * b) := by ring
  calc _ ≤ 5 * (4000 * M + 1000) * C₁ * 8 ^ C₁ * (y ^ 4 * a * a * b) +
        20480 * C₃ * (1 + M) * (y ^ 4 * a * a * b) := add_le_add hfirst hsecond
    _ = _ := by ring

theorem loss₄_le {g K T c₀ cL₀ C₃ Cf : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hK0 : 0 ≤ K)
    (hKg : K ≤ g⁻¹) (hT0 : 0 ≤ T) (hTg : T ≤ g⁻¹) (hc₀ : 0 ≤ c₀) (hcL₀ : 0 < cL₀)
    (hC₃ : 0 ≤ C₃) :
    16 * K ^ 2 * (320 + 81920 * C₃) * Cf ^ 2 *
        (2 * (1 + Real.pi * T ^ 2) * (1 + 1 / cL₀) * Real.exp (c₀ * K * g)) ≤
      160 * (320 + 81920 * C₃) * Cf ^ 2 * (1 + 1 / cL₀) * Real.exp c₀ * g⁻¹ ^ 4 := by
  have hy1 : 1 ≤ g⁻¹ := one_le_inv₀ hg |>.2 hg1
  have hKg' : K * g ≤ 1 := by
    calc K * g ≤ g⁻¹ * g := mul_le_mul_of_nonneg_right hKg hg.le
      _ = 1 := inv_mul_cancel₀ hg.ne'
  have hexp : Real.exp (c₀ * K * g) ≤ Real.exp c₀ := by
    refine Real.exp_le_exp.2 ?_
    calc c₀ * K * g = c₀ * (K * g) := by ring
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hKg' hc₀
      _ = c₀ := mul_one c₀
  have hT : 1 + Real.pi * T ^ 2 ≤ 5 * g⁻¹ ^ 2 := by
    have h1 : T ^ 2 ≤ g⁻¹ ^ 2 := pow_le_pow_left₀ hT0 hTg 2
    have h2 : 1 ≤ g⁻¹ ^ 2 := one_le_pow₀ hy1
    have h3 : Real.pi * T ^ 2 ≤ 4 * g⁻¹ ^ 2 :=
      mul_le_mul Real.pi_le_four h1 (sq_nonneg T) (by norm_num)
    linarith
  have hK : K ^ 2 ≤ g⁻¹ ^ 2 := pow_le_pow_left₀ hK0 hKg 2
  calc 16 * K ^ 2 * (320 + 81920 * C₃) * Cf ^ 2 *
        (2 * (1 + Real.pi * T ^ 2) * (1 + 1 / cL₀) * Real.exp (c₀ * K * g))
      ≤ 16 * g⁻¹ ^ 2 * (320 + 81920 * C₃) * Cf ^ 2 *
        (2 * (5 * g⁻¹ ^ 2) * (1 + 1 / cL₀) * Real.exp c₀) := by gcongr
    _ = 160 * (320 + 81920 * C₃) * Cf ^ 2 * (1 + 1 / cL₀) * Real.exp c₀ * g⁻¹ ^ 4 := by ring

/-- The factor `‖μ_j⁰‖_p |LB_j|^{1/Q}` with `L = 8K`, `R ≤ 1/a` and `‖μ_j⁰‖_p ≤ M a^{2/Q}`. -/
theorem core_norm_mul_volume_le {g M a R K I : ℝ} (hg : 0 < g) (hM : 0 ≤ M) (ha : 0 < a)
    (hR : 0 < R) (hRa : R ≤ 1 / a) (hK1 : 1 ≤ K) (hI : I ≤ M * a ^ (2 / Q g))
    (x : Plane) :
    I * (volume (Metric.ball x (8 * K * R))).toReal ^ (1 / Q g) ≤ 250 * M * K ^ 2 := by
  have hQ := LTFixedRank.Exps.Q_pos hg
  have hQ0 : 0 ≤ 1 / Q g := (one_div_pos.2 hQ).le
  have hQ1 : 1 / Q g ≤ 1 := by
    rw [div_le_one hQ]; exact (LTFixedRank.Exps.one_lt_Q hg).le
  have hK0 : 0 < K := by linarith
  rw [AffineApprox.volume_ball_toReal x (by positivity)]
  have hv : Real.pi * (8 * K * R) ^ 2 ≤ 64 * Real.pi * K ^ 2 / a ^ 2 := by
    have hR2 : R ^ 2 ≤ (1 / a) ^ 2 := pow_le_pow_left₀ hR.le hRa 2
    calc Real.pi * (8 * K * R) ^ 2 = 64 * Real.pi * K ^ 2 * R ^ 2 := by ring
      _ ≤ 64 * Real.pi * K ^ 2 * (1 / a) ^ 2 := mul_le_mul_of_nonneg_left hR2 (by positivity)
      _ = 64 * Real.pi * K ^ 2 / a ^ 2 := by ring
  have hsplit : (64 * Real.pi * K ^ 2 / a ^ 2) ^ (1 / Q g) =
      (64 * Real.pi * K ^ 2) ^ (1 / Q g) / a ^ (2 / Q g) := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast a,
      ← Real.rpow_mul ha.le]
    congr 2
    push_cast
    ring
  have hpi : 1 + 64 * Real.pi * K ^ 2 ≤ 250 * K ^ 2 := by
    have := Real.pi_lt_d2
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith
  have haQ : 0 < a ^ (2 / Q g) := Real.rpow_pos_of_pos ha _
  calc I * (Real.pi * (8 * K * R) ^ 2) ^ (1 / Q g)
      ≤ M * a ^ (2 / Q g) * (64 * Real.pi * K ^ 2 / a ^ 2) ^ (1 / Q g) :=
        mul_le_mul hI (Real.rpow_le_rpow (by positivity) hv hQ0) (by positivity) (by positivity)
    _ = M * (64 * Real.pi * K ^ 2) ^ (1 / Q g) := by rw [hsplit]; field_simp
    _ ≤ M * (1 + 64 * Real.pi * K ^ 2) :=
        mul_le_mul_of_nonneg_left (rpow_le_one_add (by positivity) hQ0 hQ1) hM
    _ ≤ M * (250 * K ^ 2) := mul_le_mul_of_nonneg_left hpi hM
    _ = 250 * M * K ^ 2 := by ring

/-! ### The oscillation terms of one site -/

theorem site_osc_arith {m E Λ t Lap K C₃ Cf Am H : ℝ} (hm : 0 ≤ m) (hE : 0 ≤ E) (ht : 0 < t)
    (hLap : 0 < Lap) (hC₃ : 0 ≤ C₃)
    (hΛ : Λ ^ 2 ≤ 2 * Cf ^ 2 * (t / Lap) ^ 2 * (Real.pi * Am + H))
    (hm1 : m * (10 + 2560 * K ^ 2 * C₃) ≤ 1) :
    m * (5 * (√E + Λ * (4 * K / t)) ^ 2 + 20 * (8 * K) ^ 2 * C₃ * (√E + Λ * (4 / t)) ^ 2) ≤
      E + Real.pi * (320 + 81920 * C₃) * Cf ^ 2 * ((K / Lap) ^ 2 * m * Am) +
        m * (320 + 81920 * C₃) * Cf ^ 2 * (K / Lap) ^ 2 * H := by
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have hE2 : √E ^ 2 = E := Real.sq_sqrt hE
  set W := Λ ^ 2 / t ^ 2 with hWdef
  have hW : W ≤ 2 * Cf ^ 2 * (Real.pi * Am + H) / Lap ^ 2 := by
    rw [hWdef, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Λ ^ 2 * Lap ^ 2 ≤ 2 * Cf ^ 2 * (t / Lap) ^ 2 * (Real.pi * Am + H) * Lap ^ 2 :=
          mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = 2 * Cf ^ 2 * (Real.pi * Am + H) * t ^ 2 := by field_simp
  have h1 : (√E + Λ * (4 * K / t)) ^ 2 ≤ 2 * E + 32 * K ^ 2 * W := by
    have := hsq (√E) (Λ * (4 * K / t))
    rw [hE2] at this
    calc _ ≤ _ := this
      _ = 2 * E + 32 * K ^ 2 * W := by rw [hWdef]; field_simp; ring
  have h2 : (√E + Λ * (4 / t)) ^ 2 ≤ 2 * E + 32 * W := by
    have := hsq (√E) (Λ * (4 / t))
    rw [hE2] at this
    calc _ ≤ _ := this
      _ = 2 * E + 32 * W := by rw [hWdef]; field_simp; ring
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hW0 : 0 ≤ W := by positivity
  have step1 : m * (5 * (√E + Λ * (4 * K / t)) ^ 2 + 20 * (8 * K) ^ 2 * C₃ * (√E + Λ * (4 / t)) ^ 2)
      ≤ m * (5 * (2 * E + 32 * K ^ 2 * W) + 1280 * K ^ 2 * C₃ * (2 * E + 32 * W)) := by
    refine mul_le_mul_of_nonneg_left ?_ hm
    have e : 20 * (8 * K) ^ 2 * C₃ = 1280 * K ^ 2 * C₃ := by ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have step2 : m * (5 * (2 * E + 32 * K ^ 2 * W) + 1280 * K ^ 2 * C₃ * (2 * E + 32 * W)) =
      m * (10 + 2560 * K ^ 2 * C₃) * E + m * (160 + 40960 * C₃) * K ^ 2 * W := by ring
  have step3 : m * (160 + 40960 * C₃) * K ^ 2 * W ≤
      m * (160 + 40960 * C₃) * K ^ 2 * (2 * Cf ^ 2 * (Real.pi * Am + H) / Lap ^ 2) :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  have step4 : m * (160 + 40960 * C₃) * K ^ 2 * (2 * Cf ^ 2 * (Real.pi * Am + H) / Lap ^ 2) =
      Real.pi * (320 + 81920 * C₃) * Cf ^ 2 * ((K / Lap) ^ 2 * m * Am) +
        m * (320 + 81920 * C₃) * Cf ^ 2 * (K / Lap) ^ 2 * H := by
    field_simp; ring
  have step5 : m * (10 + 2560 * K ^ 2 * C₃) * E ≤ E := by
    calc m * (10 + 2560 * K ^ 2 * C₃) * E ≤ 1 * E := mul_le_mul_of_nonneg_right hm1 hE
      _ = E := one_mul E
  linarith

end LTSmallExp.Comparison.VeryFast
