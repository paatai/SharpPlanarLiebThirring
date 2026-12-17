import LTSmallExp.Comparison.Cubes.BqPiece
import LTSmallExp.Comparison.Cubes.BqCompMul

/-!
# The second competitor of a piece

(paper, lines 1410–1414.) Let `U, P` have the column bounds `ColBounds g a a' B x U P`, with
`p = 2 + g`, `0 < g ≤ 1`, `1 ≤ B`, `9/10 ≤ a ≤ 11/10`, `a' ≤ 11/10`, and let the pole field be
`P(y) = u(y/κ)`, with `e = E_κ(u) = respEnergy κ q_F u` for a weight `q_F` that is measurable,
nonnegative, bounded and integrable, `u` measurable and bounded. Let `0 ≤ q ≤ q̂_F` (band units).
For the piece `f_m = χ_m U` (`pieceFn`) and every `ε > 0` there is a Lipschitz competitor `w` with
compact support, vanishing off the annulus `ann x m`, of cost
`‖w‖² + Σ_j ‖∂_j w‖² + ∫ q |f_m − w|² ≤ K₀ B⁸ g^{−2} (m + 1)⁶ e^{2m/5} (e + ε)`,
with an absolute constant `K₀`.

Construction. `ε_m = L(a'(m + 1))/(2B)`. On the annulus (`|y − x| ≤ m + 1`)
`P ≥ B⁻¹ L(a'|y − x|) ≥ 2ε_m` (`P_ge`, `Lfun` antitone). Put `ψ = χ_m / max(P, ε_m)`
(Lipschitz: `lipschitzWith_inv_max`), `F = ψ U` (`compMul`, `Cubes.BqCompMul`), and `w = F φ`
with `φ` from `exists_test_bandEnergy_le` (for `κ, q_F, u, ε`).

* `|ψ| ≤ (2ε_m)⁻¹`, so `|F| ≤ S := (2ε_m)⁻¹ u_m`, `u_m = B e^{−a(m − 1/2)} ≥ |U|` on the annulus.
* `f_m − w = F (P − φ)` everywhere (`max(P, ε_m) = P` on the annulus, `χ_m = 0` off it), so
  `∫ q |f_m − w|² ≤ S² ∫ q̂_F (P − φ)²`.
* Almost everywhere `|∇F| ≤ 1_{ann} ((2ε_m)⁻¹(|∇U| + 4|U|) + (4ε_m²)⁻¹ |U| |∇P|)` (Rademacher;
  near a point of the annulus `max(P, ε_m) = P`, `∇(1/P) = −∇P/P²`, `P ≥ 2ε_m`; off the annulus
  `∇F = 0`). With `(α + β)^p ≤ 2^p (α^p + β^p)` and the bounds on unit squares summed over the
  annulus (`lintegral_annulus_le`, `r = m − 1/2`):
  `T = ∫ |∇F|^p ≤ 2^p (2m + 5)² (c₁^p + c₂^p)`, `c₁ = 5 (2ε_m)⁻¹ B e^{−a(m − 5/2)}`,
  `c₂ = (4ε_m²)⁻¹ u_m B e^{−a'(m − 5/2)}`.
* `norm_sq_mul_test_le`: `‖w‖² + Σ_j ‖∂_j w‖² ≤ (4S² + A g^{−2} T^{2/p})(‖φ‖² + ‖∇φ‖²)`. With
  the `q`-term `S² ∫ q̂_F (P − φ)²` and `S² ≤ 4S² + A g^{−2} T^{2/p}`, the cost is at most
  `(4S² + A g^{−2} T^{2/p})(‖φ‖² + ‖∇φ‖² + ∫ q̂_F (P − φ)²) ≤ (4S² + A g^{−2} T^{2/p})(e + ε)`
  (`cost_combine`).
* Numbers (`e ≤ 3`): `(2ε_m)⁻¹ = B e^{a'(m+1)} √(1 + a'(m+1)) ≤ 27 B (m + 1) e^{a'm}`,
  `u_m ≤ 3B e^{−am}`, `e^{5a/2}, e^{5a'/2} ≤ 27`; so `S ≤ 81 B² (m+1) e^{(a'−a)m}`,
  `c₁ ≤ 3645 B² (m+1) e^{(a'−a)m}`, `c₂ ≤ 59049 B⁴ (m+1)² e^{(a'−a)m}`,
  `T^{2/p} ≤ 4 (2m + 5)² (c₁² + c₂²)` (`(x + y)^{2/p} ≤ x^{2/p} + y^{2/p}`), and `a' − a ≤ 1/5`;
  `K₀ = 26244 + 4·10¹¹ A` will do.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

/-- **The second competitor of a piece** (paper, lines 1410–1414): a Lipschitz competitor with
compact support on the annulus, of cost `K₀ B⁸ g^{−2} (m + 1)⁶ e^{2m/5} (E_κ(u) + ε)`. -/
theorem exists_competitor₂ : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ {g a a' B : ℝ} {x : Plane} {U : Plane → ℂ} {P : Plane → ℝ},
      ColBounds g a a' B x U P → 0 < g → g ≤ 1 → 1 ≤ B → 9 / 10 ≤ a → a ≤ 11 / 10 →
      a' ≤ 11 / 10 → ∀ {κ : ℝ} {qF u q : Plane → ℝ}, 0 < κ → Measurable qF →
      (∀ y, 0 ≤ qF y) → BddAbove (Set.range qF) → Integrable qF → Measurable u →
      (∃ b, ∀ y, |u y| ≤ b) → (∀ y, P y = u (κ⁻¹ • y)) → (∀ y, 0 ≤ q y) →
      (∀ y, q y ≤ Config.bandScale κ qF y) → ∀ (m : ℕ) {ε : ℝ}, 0 < ε →
      ∃ w : Plane → ℂ, (∃ K, LipschitzWith K w) ∧ HasCompactSupport w ∧
        (∀ y, y ∉ ann x m → w y = 0) ∧
        (∫ y, ‖w y‖ ^ 2) + (∑ j : Fin 2, ∫ y, ‖pd w j y‖ ^ 2) +
            ∫ y, q y * ‖pieceFn x U m y - w y‖ ^ 2 ≤
          K₀ * B ^ 8 * g ^ (-2 : ℝ) * ((m : ℝ) + 1) ^ 6 * Real.exp (2 / 5 * m) *
            (respEnergy κ qF u + ε) := by
  obtain ⟨A, hA0, hA⟩ := norm_sq_mul_test_le
  refine ⟨26244 + 4 * 10 ^ 11 * A, by positivity, ?_⟩
  intro g a a' B x U P hC hg hg1 hB1 ha1 ha2 ha'2 κ qF u q hκ hqFm hqF0 hqFb hqFi hum hub hPu
    hq0 hqle m ε hε
  have hB0 : 0 < B := hC.B_pos
  have ha'0 := hC.rate'_nonneg
  set εm := Lfun (a' * ((m : ℝ) + 1)) / (2 * B) with hεm
  have hεm0 : 0 < εm := div_pos (Lfun_pos (by positivity)) (by positivity)
  have hP2 : ∀ y ∈ ann x m, 2 * εm ≤ P y := fun y hy => by
    have hL := Lfun_le_of_le (mul_nonneg ha'0 dist_nonneg)
      (mul_le_mul_of_nonneg_left (show dist y x ≤ (m : ℝ) + 1 from hy.2) ha'0)
    calc 2 * εm = B⁻¹ * Lfun (a' * ((m : ℝ) + 1)) := by rw [hεm]; field_simp
      _ ≤ B⁻¹ * Lfun (a' * dist y x) := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 hB0.le)
      _ ≤ P y := hC.P_ge y
  set um := B * Real.exp (-(a * ((m : ℝ) - 1 / 2))) with hum_def
  have hum0 : 0 ≤ um := by positivity
  have hUm : ∀ y ∈ ann x m, ‖U y‖ ≤ um := fun y hy => hC.norm_U_le_exp hy.1
  set F := compMul x m P εm U with hF_def
  set S := (2 * εm)⁻¹ * um with hS_def
  have hS0 : 0 ≤ S := by positivity
  have hFS : ∀ y, ‖F y‖ ≤ S := norm_compMul_le hεm0 hP2 hum0 hUm
  obtain ⟨KU, hKU⟩ := hC.lip_U
  obtain ⟨KP, hKP⟩ := hC.lip_P
  obtain ⟨KF, hKF⟩ := lipschitz_compMul (x := x) (m := m) hεm0 hKP hKU hC.norm_U_le
  have hFc : HasCompactSupport F := hasCompactSupport_compMul
  obtain ⟨φ, hφ, hφE⟩ := exists_test_bandEnergy_le hκ hqFm hqF0 hqFb hqFi hum hub hε
  obtain ⟨Kφ, hKφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2 hφ.1 (by simp)
  obtain ⟨Cφ, hCφ⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hφb : ∀ y, ‖((φ y : ℝ) : ℂ)‖ ≤ Cφ := fun y => by
    rw [Complex.norm_real]
    exact hCφ y
  refine ⟨fun y => F y * (φ y : ℂ),
    ⟨_, lipschitzWith_mul_of_bdd hKF (lipschitzWith_ofReal hKφ) hFS hφb⟩,
    hFc.mul_right, fun y hy => by simp only [F, compMul_eq_zero hy, zero_mul], ?_⟩
  show (∫ y, ‖F y * (φ y : ℂ)‖ ^ 2) + (∑ j : Fin 2,
      ∫ y, ‖fderiv ℝ (fun y' => F y' * (φ y' : ℂ)) y (EuclideanSpace.single j 1)‖ ^ 2) +
      ∫ y, q y * ‖pieceFn x U m y - F y * (φ y : ℂ)‖ ^ 2 ≤ _
  have hmult := hA g hg hg1 F KF hKF hFc S hFS φ hφ
  have hq3 : ∫ y, q y * ‖pieceFn x U m y - F y * (φ y : ℂ)‖ ^ 2 ≤
      S ^ 2 * ∫ y, Config.bandScale κ qF y * (u (κ⁻¹ • y) - φ y) ^ 2 := by
    obtain ⟨b, hb⟩ := hub
    have hbsi : Integrable (Config.bandScale κ qF) :=
      (hqFi.comp_smul (inv_ne_zero hκ.ne')).const_mul ((κ ^ 2)⁻¹)
    have hRi : Integrable fun y => Config.bandScale κ qF y * (u (κ⁻¹ • y) - φ y) ^ 2 :=
      hbsi.mul_bdd ((((hum.comp (measurable_const_smul κ⁻¹)).sub
        hφ.1.continuous.measurable).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |u (κ⁻¹ • y) - φ y| ≤ b + Cφ :=
            (abs_sub _ _).trans (add_le_add (hb _) (by simpa [Real.norm_eq_abs] using hCφ y))
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun y => mul_nonneg (hq0 y) (sq_nonneg _)) (hRi.const_mul _)
      (Eventually.of_forall fun y => ?_)
    show q y * ‖pieceFn x U m y - F y * (φ y : ℂ)‖ ^ 2 ≤
      S ^ 2 * (Config.bandScale κ qF y * (u (κ⁻¹ • y) - φ y) ^ 2)
    rw [pieceFn_sub_compMul_mul hεm0 hP2 φ y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, hPu y]
    have h1 : ‖F y‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hFS y) 2
    have h2 := mul_le_mul (hqle y) h1 (sq_nonneg _) ((hq0 y).trans (hqle y))
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (u (κ⁻¹ • y) - φ y))]
  have hT0 : 0 ≤ ∫ y, ‖fderiv ℝ F y‖ ^ (2 + g) :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hTb := integral_norm_fderiv_compMul_rpow_le hC hg hεm0 hP2
  have hD := inv_two_epsm_le m hB0 ha'0 ha'2
  obtain ⟨hK1, hK2, hK3⟩ := competitor_consts m hB0 ha1 ha2 ha'2 (by positivity) hD
  rw [inv_pow] at hK3
  have hN1 : (1 : ℝ) ≤ ((2 * (m + 2) + 1) ^ 2 : ℕ) := by
    have : 1 ≤ (2 * (m + 2) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hTp := rpow_two_div_le (by linarith) hT0 hN1 (by positivity) (by positivity) hTb
  have hN : (((2 * (m + 2) + 1) ^ 2 : ℕ) : ℝ) ≤ 25 * ((m : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG : 1 ≤ g ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have hQ := competitor_final hA0 hB1 (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hG hS0
    (by positivity) (by positivity) hK1 hK2 hK3 hN hTp
  have hE : Real.exp (2 / 5 * m) = Real.exp ((m : ℝ) / 5) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hE]
  have he0 := respEnergy_nonneg (k := κ) hqF0 u
  have hR0 : 0 ≤ ∫ y, Config.bandScale κ qF y * (u (κ⁻¹ • y) - φ y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg κ)) (hqF0 _))
      (sq_nonneg _)
  have hM0 : 0 ≤ (∫ y, φ y ^ 2) + ∫ y, ‖fderiv ℝ φ y‖ ^ 2 :=
    add_nonneg (integral_nonneg fun y => sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)
  have hAT : 0 ≤ A * g ^ (-2 : ℝ) * (∫ y, ‖fderiv ℝ F y‖ ^ (2 + g)) ^ (2 / (2 + g)) := by
    positivity
  have hφE' : (∫ y, φ y ^ 2) + (∫ y, ‖fderiv ℝ φ y‖ ^ 2) +
      ∫ y, Config.bandScale κ qF y * (u (κ⁻¹ • y) - φ y) ^ 2 ≤ respEnergy κ qF u + ε := by
    linarith only [hφE]
  have hSQ : S ^ 2 ≤ 4 * S ^ 2 +
      A * g ^ (-2 : ℝ) * (∫ y, ‖fderiv ℝ F y‖ ^ (2 + g)) ^ (2 / (2 + g)) := by
    linarith only [sq_nonneg S, hAT]
  exact cost_combine hmult hq3 hSQ hR0 hφE' hQ (by linarith only [he0, hε])

end LTSmallExp.Comparison.CubesBq
