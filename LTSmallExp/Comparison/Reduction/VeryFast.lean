import LTSmallExp.Comparison.Reduction.Residual
import LTSmallExp.Comparison.Fields.Affine
import LTSmallExp.Variation.Far
import LTSmallExp.Comparison.Reduction.VeryFast.Test
import LTSmallExp.Comparison.Reduction.VeryFast.Density

/-!
# Reduction to the active sites: the very fast inner sources (paper, Section 9, lines 1508–1529)

(Blueprint: `docs/blueprint/comparison.md`, §5.5.) In the band `κ_n = e^{dn}` (`bandMom`) a site
`j` is very fast if `a_j = p_j/κ_n > 100K`. For a real test `f_R ∈ L²`, `u = G_k s_R`
(`resField`), `h₀ ∈ H¹` and `w = h₀ + u`, the inner sources of the very fast sites satisfy

  `Σ_{a_j>100K} ∫ D_j |w|² ≤ e^{-cJ} (‖∇h₀‖²_{L²(Ω_*)} + Σ_{fast} |A_j w|²)
      + C γ^{-C} δ^{1/p} Σ_j F_j + C_very Σ_{a_j>100K} (K/L_j)² m'_j [u]_j²`      (very)

(lines 1510–1514), where `A_j w = ∫ w dμ_j⁰` with the core measure `μ_j⁰ = C_j/∫C_j`
(`Config.coreMean`), `Ω_* = ⋃_{a_j>100K} B(x_j, 30K/a_j)` (line 1255, `Config.veryFastRegion`),
`F_j = ∫_{V_j} w_j(R)|f_R|²` (`resWeight`), `[u]_j² = ⨍_{V_j}|u|²` (`apMeanSq`), `m'_j = ∫D_j`
(`mp`) and `L_j` is the aperture.

## Formal readings
* Units. Physical, as in `Residual.lean`: `k` is the physical momentum, with
  `κ_n e^{-d} ≤ k ≤ κ_n e^{d}` for the band parameter `|z| ≤ d`; `a_j = p_j/κ_n`, so the disks of
  `Ω_*` have physical radius `30K/p_j`. Every term of (very) is invariant under the band
  rescaling `X ↦ κ^{-2} X(·/κ)`, `f ↦ κ^{-1} f(·/κ)`, `h₀ ↦ h₀(·/κ)`.
* `h₀` is any element of `H¹`, entering through `toL2 h₀` and `grad h₀`; in (realform) the
  paper takes `h₀ = U + V' − v` (line 1547).
* Constants. `C_very` is absolute and is fixed before all parameters, since (realform) takes
  `C_Z ≥ 4 C_very` (line 1552). The constant `C` of the `δ`-term is absolute as well. The decay
  `e^{-cJ}` is stated with the rate `c/2`, where `c` is the constant of the hypotheses (i)–(iii):
  the masses `m'_j` are only `≤ C K^{2γ} e^{-cJ/(1+γ)}` (Hölder on `2U_j`), and polynomial
  losses in `γ` and `K` are absorbed by halving the rate. The parameters `c, β > 0`,
  `0 < ν ≤ 1/2` (core masses `≥ 2πγ`) and `c₀ > 0` are fixed before `γ` is taken small.
* The sums `Σ_j F_j` and `Σ_{fast}|A_j w|²` run over all sites and over the fast sites of the
  band (`Config.fast`), as in the paper; only very fast sites contribute in the proof.

## Proof outline
* Disks. For a very fast site put `m_j = ⌊log₂ p_j⌋` and `R_j = 2^{-m_j-1} ∈ (1/(2p_j), 1/p_j]`
  (the dyadic groups of Section 8 with `h = log 2`, in physical units). By (i) (`sep_center`,
  `pole_close`) the disks `B_j = B(x_j, R_j)` of one group are disjoint, the core supports
  (radius `e^{-β/γ}/t_j`) lie in `B_j`, and `supp D_j ⊂ B(x_j, 2K/t_j) ⊂ LB_j` for `L = 8K`;
  `Ω = ⋃_j (L+1) B_j ⊂ Ω_*` since `(8K+1) R_j ≤ 30K/p_j`.
* Pointwise on `LB_j` (line 1518): with the affine approximation `P_j h₀` of `affineApprox`,
  `r_j h₀ = h₀ − P_j h₀` and `b_j = R_j|∇P_j h₀|`,
  `|w| ≤ |A_j w| + |A_j r_j h₀| + |r_j h₀| + 2L b_j + osc_{LB_j} u`.
* Masses. From (ii) (`inner_price`, `inner_support`) and Hölder on `2U_j`:
  `m'_j ≤ C K^{2γ} e^{-cJ/(1+γ)}` and
  `∫ D_j |r_j h₀|² ≤ C K^{2γ} e^{-cJ/(1+γ)} (⨍_{LB_j} |r_j h₀|^{2Q})^{1/Q}`; `|A_j r_j h₀|` by
  Hölder with `‖μ_j⁰‖_p ≤ C γ^{-1} R_j^{-2/Q}` from the template bounds.
* (A1) (`affine_A1`) for the `r_j h₀` terms, (A3) (`affine_A3`) with the weights `m'_j` and
  `d_j = osc_{B_j} u` for the slope term `4L² Σ m'_j b_j²`.
* Oscillation (lines 1519–1524). `LB_j ⊂ B(x_j, L_j/(4t_j))` since `L_j ≥ cJ ≥ 64K`. There
  `osc u_j ≤ I'_j = osc_{V_j} u_j`, and by (far) (`far_lipschitz` for the source `s_R` and the
  disk `V_j`) the field `u − u_j` is Lipschitz with constant
  `C t_j L_j^{-1} ([u]_j + ∫_{V_j} |s_R|)`. The weighted Cauchy–Schwarz inequality gives
  `(∫_{V_j} |s_R|)² ≤ (∫_{V_j} R/w_j(R)) F_j`, and `∫_{V_j} R/w_j(R) ≤ C δ^{1/p}` by Hölder from
  (iii) (`R_aperture`). Hence `osc_{LB_j} u ≤ I'_j + C (K/L_j)([u]_j + δ^{1/(2p)} F_j^{1/2})`,
  and the same with `L = 1` on `B_j`. The factor `L²` of the slope bound multiplies only the
  oscillation on `B_j`, which gives the coefficient `C_very (K/L_j)² m'_j [u]_j²`.
* (osc) (`OscStatement`) bounds `I'_j²` by `C γ^{-C} δ^{1/p} F_j`, and
  `C γ^{-C} K^C e^{-cJ/(1+γ)} ≤ e^{-cJ/2}` for small `γ`.
* For `h₀ ∈ H¹` both sides are continuous in `h₀`, and test functions are dense in `H¹`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (H1 toL2 grad)
open LTFixedRank.Exps (p)

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

open Classical in
/-- The very fast sites of the band `κ`: `a_j = p_j/κ > 100K` (paper, line 1508). -/
def veryFast (κ : ℝ) : Finset ι :=
  Finset.univ.filter fun j => 100 * Scales.K g < cfg.pl g j / κ

/-- `Ω_* = ⋃_{a_j>100K} B(x_j, 30K/a_j)` in physical units, `B(x_j, 30K/p_j)` (paper,
line 1255). -/
def veryFastRegion (κ : ℝ) : Set Plane :=
  ⋃ j ∈ cfg.veryFast g κ, Metric.ball (cfg.x j) (30 * Scales.K g / cfg.pl g j)

/-- `A_j w = ∫ w dμ_j⁰`, the mean against the core measure `μ_j⁰ = C_j/∫C_j` (paper,
line 1251). -/
def coreMean (j : ι) (w : Plane → ℝ) : ℝ :=
  ∫ y, w y * dens (cfg.C g j) y

end Config

/-- **(very)** (paper, lines 1508–1529): there are absolute constants `C_very, C` such that for
the parameters `c, β > 0`, `0 < ν ≤ 1/2`, `c₀ > 0`, eventually in `γ`, in the band
`κ_n = e^{dn}` at a physical momentum `κ_n e^{-d} ≤ k ≤ κ_n e^{d}`, for every real test
`f_R ∈ L²` and every `h₀ ∈ H¹`, with `u = G_k s_R` and `w = h₀ + u`,
`Σ_{a_j>100K} ∫ D_j w² ≤ e^{-cJ/2} (∫_{Ω_*} |∇h₀|² + Σ_{fast} (A_j w)²)
+ C γ^{-C} δ^{1/p} Σ_j F_j + C_very Σ_{a_j>100K} (K/L_j)² m'_j [u]_j²`. -/
def VeryFastStatement : Prop :=
  ∃ Cv : ℝ, 0 < Cv ∧ ∃ C : ℝ, 0 < C ∧
    ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (n : ℤ) (k : ℝ), bandMom g n * Real.exp (-Scales.d₀' g) ≤ k →
        k ≤ bandMom g n * Real.exp (Scales.d₀' g) → ∀ f : Plane → ℝ, MemLp f 2 → ∀ h₀ : H1,
          ∑ j ∈ cfg.veryFast g (bandMom g n),
              ∫ y, cfg.D g j y * (toL2 h₀ y + cfg.resField g k f y) ^ 2 ≤
            Real.exp (-(c / 2 * Scales.J g)) *
                ((∫ y in cfg.veryFastRegion g (bandMom g n), ‖grad h₀ y‖ ^ 2) +
                  ∑ j ∈ cfg.fast g (bandMom g n),
                    cfg.coreMean g j (fun y => toL2 h₀ y + cfg.resField g k f y) ^ 2) +
              C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * ∑ j, cfg.resWeight g f j +
              Cv * ∑ j ∈ cfg.veryFast g (bandMom g n),
                (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j (cfg.resField g k f)

/-- **(very)** from **(osc)**: the bound for test functions (`VeryFast.test_bound`) for the
very fast sites, extended to `h₀ ∈ H¹` by density (`VeryFast.lintegral_shift_le_of_test`); the
very fast sites are fast. -/
theorem veryFast_of_osc (hosc : OscStatement) : VeryFastStatement := by
  obtain ⟨Cv, hCv, C, hC, htest⟩ := VeryFast.test_bound hosc
  refine ⟨Cv, hCv, C, hC, fun c β ν c₀ hc hβ hν hν2 hc₀ => ?_⟩
  filter_upwards [htest c β ν c₀ hc hβ hν hν2 hc₀, Ioc_mem_nhdsGT (zero_lt_one' ℝ),
    Scales.tendsto_K.eventually_ge_atTop 1] with g htest_g hgI hK1
  obtain ⟨hg0, hg1⟩ := hgI
  intro ι _ cfg hb hh n k hk1 hk2 f hf h₀
  set κ := bandMom g n with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  have hk : 0 < k := lt_of_lt_of_le (mul_pos hκ (Real.exp_pos _)) hk1
  have hK0 : 0 < Scales.K g := by linarith
  set S := cfg.veryFast g κ with hSdef
  have hS : ∀ j ∈ S, 100 * Scales.K g < cfg.pl g j / κ := fun j hj => (Finset.mem_filter.1 hj).2
  have hSpos : ∀ j ∈ S, 0 < cfg.pl g j := fun j hj =>
    (div_pos_iff_of_pos_right hκ).1 ((by positivity : (0 : ℝ) < 100 * Scales.K g).trans (hS j hj))
  have hSfast : S ⊆ cfg.fast g κ := by
    intro j hj
    simp only [Config.fast, Finset.mem_filter, Finset.mem_univ, true_and]
    show 2 * Scales.d₀' g < Real.log (cfg.pl g j / κ)
    have h1 : Real.log (100 * Scales.K g) < Real.log (cfg.pl g j / κ) :=
      Real.log_lt_log (by positivity) (hS j hj)
    have h2 : 2 ≤ Real.log (100 * Scales.K g) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : Real.exp 2 ≤ 9 := by
        have := Real.exp_one_lt_d9
        calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          _ ≤ 3 * 3 := by gcongr <;> linarith
          _ = 9 := by norm_num
      linarith
    have h3 : Scales.d₀' g ≤ 1 := VeryFast.d₀'_le_one hg0 hg1
    linarith
  set u := cfg.resField g k f with hudef
  have hu : Continuous u := continuous_srcPot hk one_lt_two
    (by rw [ENNReal.ofReal_ofNat]; exact cfg.memLp_resSrc hb hf)
  have hV0 := hb.V_nonneg
  obtain ⟨r₀, hr₀⟩ := hb.V_compact.isBounded.subset_closedBall (0 : Plane)
  have hVsupp : ∀ F : Plane → ℝ, (∀ y, 0 ≤ F y) → (∀ y, F y ≤ cfg.V y) → ∀ y, F y ≠ 0 →
      y ∈ Metric.closedBall (0 : Plane) r₀ := fun F hF0 hFV y hy =>
    hr₀ (subset_tsupport _ ((lt_of_le_of_ne (hF0 y) (Ne.symm hy)).trans_le (hFV y)).ne')
  set ρ : ι → Plane → ℝ := fun j => dens (cfg.C g j) with hρdef
  have hCmem : ∀ j q, MemLp (cfg.C g j) q volume := fun j q =>
    VeryFast.memLp_of_le_V hb (cfg.measurable_C g hb j) (cfg.C_nonneg g j)
      (VeryFast.C_le_V cfg g hV0 j) q
  have hρmem : ∀ j q, MemLp (ρ j) q volume := fun j q => by
    have e : ρ j = fun y => (mass (cfg.C g j))⁻¹ * cfg.C g j y := funext fun y => by
      simp only [hρdef, dens, div_eq_inv_mul]
    rw [e]
    exact (hCmem j q).const_mul _
  have hρvan : ∀ j y, ρ j y ≠ 0 → y ∈ Metric.closedBall (0 : Plane) r₀ := fun j y hy => by
    have : cfg.C g j y ≠ 0 := fun h => hy (by simp [hρdef, dens, h])
    exact hVsupp _ (cfg.C_nonneg g j) (VeryFast.C_le_V cfg g hV0 j) y this
  have huρ : ∀ j, Integrable fun y => u y * ρ j y := fun j =>
    VeryFast.integrable_mul_of_vanish hu (memLp_one_iff_integrable.1 (hρmem j 1)) (hρvan j)
  have hDmem : ∀ j q, MemLp (cfg.D g j) q volume := fun j q =>
    VeryFast.memLp_of_le_V hb (cfg.measurable_D g hb j) (cfg.D_nonneg g j) (cfg.D_le_V g hV0 j) q
  have hDvan : ∀ j y, cfg.D g j y ≠ 0 → y ∈ Metric.closedBall (0 : Plane) r₀ := fun j =>
    hVsupp _ (cfg.D_nonneg g j) (cfg.D_le_V g hV0 j)
  /- The right side as a continuous function on `H¹`. -/
  set e2 := Real.exp (-(c / 2 * Scales.J g)) with he2def
  have he20 : 0 ≤ e2 := (Real.exp_pos _).le
  set Ω := cfg.veryFastRegion g κ with hΩdef
  set Rest := C * g ^ (-C) * Scales.δ c₀ g ^ (1 / p g) * ∑ j, cfg.resWeight g f j +
    Cv * ∑ j ∈ S, (Scales.K g / cfg.aper j) ^ 2 * cfg.mp g j * cfg.apMeanSq j u with hRest
  set Φ : H1 → ℝ := fun h => e2 * ((∫ y in Ω, ‖grad h y‖ ^ 2) +
    ∑ j ∈ S, ((∫ y, toL2 h y * ρ j y) + ∫ y, u y * ρ j y) ^ 2) + Rest with hΦdef
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun h : H1 => ∫ y in Ω, ‖grad h y‖ ^ 2 :=
      VeryFast.continuous_setIntegral_norm_grad_sq Ω
    have h2 : ∀ j, Continuous fun h : H1 => ((∫ y, toL2 h y * ρ j y) + ∫ y, u y * ρ j y) ^ 2 :=
      fun j => ((VeryFast.continuous_integral_toL2_mul (hρmem j 2)).fun_add continuous_const).fun_pow 2
    have h3 : Continuous fun h : H1 => ∑ j ∈ S, ((∫ y, toL2 h y * ρ j y) + ∫ y, u y * ρ j y) ^ 2 :=
      continuous_finsetSum S fun j _ => h2 j
    exact (continuous_const.fun_mul (h1.fun_add h3)).fun_add continuous_const
  have hRest0 : 0 ≤ Rest := by
    have hδ : 0 ≤ Scales.δ c₀ g ^ (1 / p g) := Real.rpow_nonneg (Real.exp_pos _).le _
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hg0.le _)) hδ)
      (Finset.sum_nonneg fun j _ => integral_nonneg fun y =>
        mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _))) (mul_nonneg hCv.le
      (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (sq_nonneg _) (cfg.mp_nonneg j))
        (average_nonneg fun y => sq_nonneg _)))
  /- Weights. -/
  set W : Plane → ℝ≥0∞ := fun y => ∑ j ∈ S, ENNReal.ofReal (cfg.D g j y) with hWdef
  have hW : Measurable W :=
    Finset.measurable_sum _ fun j _ => (cfg.measurable_D g hb j).ennreal_ofReal
  have hWtop : ∀ y, W y ≠ ⊤ := fun y => ENNReal.sum_ne_top.2 fun j _ => ENNReal.ofReal_ne_top
  have hWsum : ∀ F : Plane → ℝ, AEStronglyMeasurable F volume →
      ∫⁻ y, W y * ENNReal.ofReal (F y ^ 2) =
        ∑ j ∈ S, ∫⁻ y, ENNReal.ofReal (cfg.D g j y * F y ^ 2) := fun F hF => by
    simp_rw [hWdef, Finset.sum_mul]
    rw [lintegral_finsetSum' S]
    · refine Finset.sum_congr rfl fun j _ => lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (cfg.D_nonneg g j y)]
    · intro j _
      exact (cfg.measurable_D g hb j).ennreal_ofReal.aemeasurable.mul
        (hF.aemeasurable.pow_const 2).ennreal_ofReal
  /- Test functions. -/
  have htestW : ∀ φ : LTFixedRank.testFunctions,
      ∫⁻ y, W y * ENNReal.ofReal (((φ : Plane → ℝ) y + u y) ^ 2) ≤
        ENNReal.ofReal (Φ (LTFixedRank.ofTest φ)) := by
    intro φ
    have hφc : Continuous (φ : Plane → ℝ) := φ.2.1.continuous
    have hb' := htest_g ι cfg hb hh S hSpos k hk f hf φ φ.2
    rw [← hudef] at hb'
    have hint : ∀ j, Integrable fun y => cfg.D g j y * ((φ : Plane → ℝ) y + u y) ^ 2 := fun j => by
      have h := VeryFast.integrable_mul_of_vanish (F := fun y => ((φ : Plane → ℝ) y + u y) ^ 2)
        ((hφc.fun_add hu).fun_pow 2) (memLp_one_iff_integrable.1 (hDmem j 1)) (hDvan j)
      exact h.congr (Eventually.of_forall fun y => mul_comm _ _)
    have hgrad : ∫ y in Ω, ‖grad (LTFixedRank.ofTest φ) y‖ ^ 2 =
        ∫ y in ⋃ j ∈ S, Metric.ball (cfg.x j) (30 * Scales.K g / cfg.pl g j),
          ‖fderiv ℝ (φ : Plane → ℝ) y‖ ^ 2 := by
      rw [LTFixedRank.grad_ofTest]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_gradient φ.2 2)] with y hy
      rw [hy, LTFixedRank.norm_gradient]
    have hmean : ∀ j, (∫ y, toL2 (LTFixedRank.ofTest φ) y * ρ j y) + ∫ y, u y * ρ j y =
        ∫ y, ((φ : Plane → ℝ) y + u y) * dens (cfg.C g j) y := fun j => by
      have hi1 : Integrable (fun y => toL2 (LTFixedRank.ofTest φ) y * ρ j y) :=
        (Lp.memLp (toL2 (LTFixedRank.ofTest φ))).integrable_mul (hρmem j 2)
      rw [← integral_add hi1 (huρ j)]
      refine integral_congr_ae ?_
      rw [LTFixedRank.toL2_ofTest]
      filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem φ.2 2)] with y hy
      rw [hy]
      simp only [hρdef]
      ring
    have hΦφ : Φ (LTFixedRank.ofTest φ) = e2 * ((∫ y in ⋃ j ∈ S,
        Metric.ball (cfg.x j) (30 * Scales.K g / cfg.pl g j), ‖fderiv ℝ (φ : Plane → ℝ) y‖ ^ 2) +
        ∑ j ∈ S, (∫ y, ((φ : Plane → ℝ) y + u y) * dens (cfg.C g j) y) ^ 2) + Rest := by
      show e2 * ((∫ y in Ω, ‖grad (LTFixedRank.ofTest φ) y‖ ^ 2) +
        ∑ j ∈ S, ((∫ y, toL2 (LTFixedRank.ofTest φ) y * ρ j y) + ∫ y, u y * ρ j y) ^ 2) + Rest = _
      rw [hgrad, Finset.sum_congr rfl fun j _ => by rw [hmean j]]
    rw [hWsum (fun y => (φ : Plane → ℝ) y + u y) (hφc.add hu).aestronglyMeasurable]
    have e1 : ∑ j ∈ S, ∫⁻ y, ENNReal.ofReal (cfg.D g j y * ((φ : Plane → ℝ) y + u y) ^ 2) =
        ENNReal.ofReal (∑ j ∈ S, ∫ y, cfg.D g j y * ((φ : Plane → ℝ) y + u y) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
        integral_nonneg fun y => mul_nonneg (cfg.D_nonneg g j y) (sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hint j)
        (Eventually.of_forall fun y => mul_nonneg (cfg.D_nonneg g j y) (sq_nonneg _))]
    rw [e1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ j ∈ S, ∫ y, cfg.D g j y * ((φ : Plane → ℝ) y + u y) ^ 2 ≤ _ := hb'
      _ = Φ (LTFixedRank.ofTest φ) := by rw [hΦφ, hRest]; ring
  /- Density. -/
  have hlin := VeryFast.lintegral_shift_le_of_test hW hWtop hu.measurable hΦc htestW h₀
  have hF : AEStronglyMeasurable (fun y => toL2 h₀ y + u y) volume :=
    (Lp.aestronglyMeasurable _).add hu.aestronglyMeasurable
  rw [hWsum _ hF] at hlin
  have hfin : ∀ j ∈ S, ∫⁻ y, ENNReal.ofReal (cfg.D g j y * (toL2 h₀ y + u y) ^ 2) ≠ ⊤ :=
    fun j hj => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun i _ => zero_le) hj).trans hlin)
  have hΦ0 : 0 ≤ Φ h₀ := by
    show 0 ≤ e2 * ((∫ y in Ω, ‖grad h₀ y‖ ^ 2) +
      ∑ j ∈ S, ((∫ y, toL2 h₀ y * ρ j y) + ∫ y, u y * ρ j y) ^ 2) + Rest
    exact add_nonneg (mul_nonneg he20 (add_nonneg (integral_nonneg fun y => sq_nonneg _)
      (Finset.sum_nonneg fun j _ => sq_nonneg _))) hRest0
  have hsum_le : ∑ j ∈ S, ∫ y, cfg.D g j y * (toL2 h₀ y + u y) ^ 2 ≤ Φ h₀ := by
    have e : ∀ j ∈ S, ∫ y, cfg.D g j y * (toL2 h₀ y + u y) ^ 2 =
        (∫⁻ y, ENNReal.ofReal (cfg.D g j y * (toL2 h₀ y + u y) ^ 2)).toReal := fun j _ =>
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun y => mul_nonneg (cfg.D_nonneg g j y) (sq_nonneg _))
        ((cfg.measurable_D g hb j).aestronglyMeasurable.mul (hF.pow 2))
    rw [Finset.sum_congr rfl e, ← ENNReal.toReal_sum hfin]
    calc _ ≤ (ENNReal.ofReal (Φ h₀)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      _ = Φ h₀ := ENNReal.toReal_ofReal hΦ0
  have hcore : ∀ j, (∫ y, toL2 h₀ y * ρ j y) + ∫ y, u y * ρ j y =
      cfg.coreMean g j (fun y => toL2 h₀ y + u y) := fun j => by
    simp only [Config.coreMean]
    have hi1 : Integrable (fun y => toL2 h₀ y * ρ j y) :=
      (Lp.memLp (toL2 h₀)).integrable_mul (hρmem j 2)
    rw [← integral_add hi1 (huρ j)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hρdef]
    ring
  have hS2 : ∑ j ∈ S, ((∫ y, toL2 h₀ y * ρ j y) + ∫ y, u y * ρ j y) ^ 2 =
      ∑ j ∈ S, cfg.coreMean g j (fun y => toL2 h₀ y + u y) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hcore j]
  calc ∑ j ∈ S, ∫ y, cfg.D g j y * (toL2 h₀ y + u y) ^ 2 ≤ Φ h₀ := hsum_le
    _ ≤ e2 * ((∫ y in Ω, ‖grad h₀ y‖ ^ 2) +
          ∑ j ∈ cfg.fast g κ, cfg.coreMean g j (fun y => toL2 h₀ y + u y) ^ 2) + Rest := by
        show e2 * ((∫ y in Ω, ‖grad h₀ y‖ ^ 2) +
          ∑ j ∈ S, ((∫ y, toL2 h₀ y * ρ j y) + ∫ y, u y * ρ j y) ^ 2) + Rest ≤ _
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) he20) (le_refl _)
        rw [hS2]
        exact Finset.sum_le_sum_of_subset_of_nonneg hSfast fun i _ _ => sq_nonneg _
    _ = _ := by rw [hRest]; ring

/-- **(very)** (paper, lines 1508–1529). -/
theorem veryFast : VeryFastStatement :=
  veryFast_of_osc osc

end LTSmallExp.Comparison
