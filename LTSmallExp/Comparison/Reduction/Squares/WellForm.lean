import LTSmallExp.Comparison.Reduction.Nonfast
import LTSmallExp.Comparison.TraceExp.ElimDefs

/-!
# The nonfast cores per unit square and their form bound (paper, Section 9, lines 1434–1448)

(Blueprint: `docs/blueprint/comparison.md`, §5.2.) In the band `n` (momentum `κ = κ_n = e^{dn}`,
`bandMom`) the cores `C_j` of the sites which are not fast (`log(p_j/κ) ≤ 2d`, `Config.fast`)
have bounded price per unit square in band units; hence `∫ Σ_j (C_j)_κ |w|² ≤ C γ^{-1} ‖w‖²_{H¹}`
by the form bound by unit squares, which uses (B3) (lines 1209–1211). The argument is that of
`Reduction/NonfastPack.lean` for `D_m`, with the template bounds of (i) in place of (ii):

* the cores are pairwise disjoint (`Config.Basic`), so `(Σ_j C_j)^p = Σ_j C_j^p`;
* `𝒫(C_j) ≤ 3 t_j^r` (`Config.price_C_le`): in units of `t_j` about `x_j` the price of `C_j` is at
  most three, and `𝒫(rescale t x X) = t^{-r} 𝒫(X)`;
* `C_j` is supported in `B̄(x_j, e^{-β/γ}/t_j) ⊆ B̄(x_j, 2K/t_j)` and the centres are separated
  by (i), so the packing by dyadic classes (`Nonfast.sum_rpow_le_of_sep`) applies verbatim;
* a site which is not fast has `t_j ≤ e p_j ≤ e^{1 + 2d} κ ≤ 300Kκ`
  (`Config.t_le_of_notMem_fast`).

## Statements
* `Config.integral_rescale_sum_C_rpow_le`: if every site of `F` has `t_j ≤ 300Kκ`, then on every
  lattice unit square `Q` the dilation `(Σ_{j∈F} C_j)_κ = κ^{-2} Σ_{j∈F} C_j(·/κ)` satisfies
  `∫_Q (Σ_{j∈F} C_j)_κ^p ≤ 4 · 2409² (300K)^{2γ} · 3 / (γ L₁)`.
* `NonfastCorePriceStatement`: an absolute bound `‖Σ_{j∈F} (C_j)_{κ_n}‖_{L^p(Q)} ≤ A`,
  `p = 1 + γ`, for every set `F` of sites which are not fast in the band `n`, uniformly over the
  bands and the lattice unit squares `Q` in band units.
* `NonfastCoreFormStatement`, the form bound for the nonfast cores:
  `∫ Σ_{j nonfast} (C_j)_{κ_n} |w|² ≤ C γ^{-1} ‖w‖²_{H¹}` for every `w ∈ H¹`, uniformly over the
  bands.

## Proof of the uniform bounds
`(300K)^{2γ} = 300^{2γ} e^{-0.078 γ log γ} ≤ 300² e` since `|γ log γ| < 1`, and `γ L₁ ≥ c_L`, so
the bound on one square is an absolute constant `A₀`, and `A₀ ≤ (A₀ + 1)^p`. The form bound by unit
squares (`form_bound`) with `q = p` and `ε = A₀ + 1` gives the factor `p/(p - 1) = (1 + γ)/γ`,
which is at most `2/γ`.

## Formal readings
* Units. The band units `Config.bandScale κ X = κ^{-2} X(·/κ)` (line 1201) are the dilation
  `rescale κ 0 X` (lines 151–152), and a sum of band-unit cores
  is the dilation of the sum (`Config.sum_bandScale_eq_rescale`). The unit squares and `H¹` are
  in band units.
* The constants `A` and `C` are absolute. Of the conditions on the parameters only `c > 0`
  (through `|log(p_j/t_j)| ≤ e^{-cJ} ≤ 1`) and `β ≥ 0` (through `e^{-β/γ} ≤ 1`) are used, and
  "small `γ`" only means `γ < 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale H1 toL2 L1)
open LTFixedRank.Exps (p r)

namespace Nonfast

/-- `(300K)^{2γ} ≤ 300² e` for `0 < γ ≤ 1`: `300^{2γ} ≤ 300²` and `K^{2γ} = e^{-0.078 γ log γ}`
with `|γ log γ| < 1`. -/
theorem rpow_three_hundred_K_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    (300 * Scales.K g) ^ (2 * g) ≤ 300 ^ 2 * Real.exp 1 := by
  have hK := Scales.K_pos hg
  rw [Real.mul_rpow (by norm_num) hK.le]
  have h1 : (300 : ℝ) ^ (2 * g) ≤ 300 ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h2 : Scales.K g ^ (2 * g) ≤ Real.exp 1 := by
    rw [Scales.K, ← Real.rpow_mul hg.le, Real.rpow_def_of_pos hg]
    refine Real.exp_le_exp.2 ?_
    have h3 : -(Real.log g * g) < 1 := (neg_le_abs _).trans_lt (Real.abs_log_mul_self_lt g hg hg1)
    linarith
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hK.le _) (by positivity)

end Nonfast

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

omit [Fintype ι] in
/-- A sum of potentials in band units is the dilation of the sum. -/
theorem sum_bandScale_eq_rescale (κ : ℝ) (F : Finset ι) (X : ι → Plane → ℝ) (y : Plane) :
    ∑ j ∈ F, bandScale κ (X j) y = rescale κ 0 (fun z => ∑ j ∈ F, X j z) y := by
  simp only [bandScale, rescale, zero_add, inv_pow, Finset.mul_sum]

omit [Fintype ι] in
/-- **The price of a core** (hypothesis (i)): `𝒫(C_i) ≤ 3 t_i^r`, since in units of momentum
`t_i` about `x_i` the core has price at most three and `𝒫(rescale t x X) = t^{-r} 𝒫(X)`. -/
theorem price_C_le {c β ν c₀ : ℝ} (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (i : ι) :
    price g (cfg.C g i) ≤ 3 * cfg.t i ^ r g := by
  have ht := hb.t_pos i
  have h1 := (h.template i).price_le
  rw [price_rescale ht (cfg.x i) (cfg.C_nonneg g i), Real.rpow_neg ht.le,
    inv_mul_le_iff₀ (by positivity)] at h1
  linarith

omit [Fintype ι] in
/-- **One unit square for the cores**: if every site of `F` has `t_j ≤ 300Kκ`, then on every
lattice unit square `Q` the dilation `(Σ_{j∈F} C_j)_κ = κ^{-2} Σ_{j∈F} C_j(·/κ)` satisfies
`∫_Q (Σ_{j∈F} C_j)_κ^p ≤ 4 · 2409² (300K)^{2γ} · 3 / (γ L₁)`. As for `D_j`
(`integral_rescale_sum_D_rpow_le`), with the template bounds of (i): the cores are disjoint, have
price at most `3 t_j^r` and lie in `B̄(x_j, e^{-β/γ}/t_j) ⊆ B̄(x_j, 2K/t_j)`. -/
theorem integral_rescale_sum_C_rpow_le {c β ν c₀ κ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hβ : 0 ≤ β)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hκ : 0 < κ) (F : Finset ι)
    (hF : ∀ j ∈ F, cfg.t j ≤ 300 * Scales.K g * κ) (m : Fin 2 → ℤ) :
    IntegrableOn (fun y => rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g) (unitSquare m) ∧
      ∫ y in unitSquare m, rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g ≤
        4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * 3 / (g * L1 g) := by
  classical
  have hK := Scales.K_pos hg
  have hK1 : 1 ≤ Scales.K g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have hL := L1_pos hg hg1
  have hp0 : 0 < p g := by show 0 < 1 + g; linarith
  have hκi : κ⁻¹ ≠ 0 := inv_ne_zero hκ.ne'
  -- (i) the core `C_j` lies in `B̄(x_j, e^{-β/γ}/t_j) ⊆ B̄(x_j, 2K/t_j)`
  have hsupp : ∀ j z, cfg.C g j z ≠ 0 → dist z (cfg.x j) ≤ 2 * Scales.K g / cfg.t j := by
    intro j z hz
    have ht := hb.t_pos j
    have hmem : cfg.t j • (z - cfg.x j) ∈ Metric.closedBall (0 : Plane) (Real.exp (-β / g)) := by
      refine (h.template j).support_subset (Function.mem_support.2 ?_)
      simp only [rescale]
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ht.ne')) hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm] at hmem
    have he : Real.exp (-β / g) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      rw [neg_div]
      exact neg_nonpos.2 (div_nonneg hβ hg.le)
    rw [le_div_iff₀ ht]
    linarith
  set T : ι → Plane → ℝ := fun j y => κ⁻¹ ^ 2 * cfg.C g j (κ⁻¹ • y) with hT
  have hT0 : ∀ j y, 0 ≤ T j y := fun j y => mul_nonneg (by positivity) (cfg.C_nonneg g j _)
  have hTC : ∀ j y, T j y ≠ 0 → cfg.C g j (κ⁻¹ • y) ≠ 0 := fun j y hne h0 =>
    hne (by simp only [hT, h0, mul_zero])
  have hCin : ∀ j y, T j y ≠ 0 → κ⁻¹ • y ∈ cfg.core j := fun j y hne => by
    by_contra hy
    exact hTC j y hne (Set.indicator_of_notMem hy _)
  -- `(Σ C_j)^p = Σ C_j^p` by disjointness of the cores
  have hpow : ∀ y, rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g =
      ∑ j ∈ F, T j y ^ p g := by
    intro y
    have hYT : rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y = ∑ j ∈ F, T j y := by
      simp only [rescale, zero_add, hT, Finset.mul_sum]
    rw [hYT]
    refine Nonfast.sum_rpow_of_unique F (fun j => T j y) hp0 fun i _ j _ hi hj => ?_
    by_contra hij
    exact Set.disjoint_left.1 (hb.core_disj hij) (hCin i y hi) (hCin j y hj)
  have hTp : ∀ j, Integrable fun y => T j y ^ p g := by
    intro j
    have hC := integrable_rpow_p hg (cfg.C_nonneg g j)
      (BandPole.admissible_of_templateBounds hg (hb.t_pos j) (h.template j)).2.2.1
    have e : (fun y => T j y ^ p g) =
        fun y => (κ⁻¹ ^ 2) ^ p g * cfg.C g j (κ⁻¹ • y) ^ p g := by
      funext y
      exact Real.mul_rpow (by positivity) (cfg.C_nonneg g j _)
    rw [e]
    exact (hC.comp_smul hκi).const_mul _
  have hTint : ∀ j, ∫ y, T j y ^ p g = κ ^ (-(2 * g)) * ∫ x, cfg.C g j x ^ p g := by
    intro j
    have := LTFixedRank.Cells.potInt_rescale (γ := g) hκ 0 (cfg.C_nonneg g j)
    simp only [LTFixedRank.potInt, setIntegral_univ, rescale, zero_add] at this
    exact this
  -- (i) per site: the price of `C_j` is at most `3 t_j^r`
  have hsite : ∀ j, ∫ x, cfg.C g j x ^ p g ≤ 3 * cfg.t j ^ (2 * g) / L1 g := by
    intro j
    have := cfg.price_C_le hb h j
    rw [price_eq] at this
    rw [le_div_iff₀ hL, mul_comm _ (L1 g)]
    exact this
  -- only the sites whose support meets `Q` contribute
  set S := F.filter (fun j => ∃ y ∈ unitSquare m, T j y ≠ 0) with hS
  have hpowQ : ∀ y ∈ unitSquare m,
      rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g = ∑ j ∈ S, T j y ^ p g := by
    intro y hy
    rw [hpow y, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · have h0 : T j y = 0 := by
        by_contra hne
        exact hj ⟨y, hy, hne⟩
      rw [h0, Real.zero_rpow hp0.ne']
  -- packing of the contributing centres `κ x_j` in band units
  have hpack : ∑ j ∈ S, (cfg.t j / κ) ^ (2 * g) ≤
      4 * (300 * Scales.K g) ^ (2 * g) * (1 + 4 * (602 * Scales.K g) / Scales.K g) ^ 2 / g := by
    rcases S.eq_empty_or_nonempty with hS0 | ⟨j₁, hj₁⟩
    · rw [hS0, Finset.sum_empty]
      positivity
    obtain ⟨y₁, hy₁, -⟩ := (Finset.mem_filter.1 hj₁).2
    have hbpos : ∀ j, 0 < cfg.t j / κ := fun j => div_pos (hb.t_pos j) hκ
    have hbB : ∀ j ∈ S, cfg.t j / κ ≤ 300 * Scales.K g := fun j hj =>
      (div_le_iff₀ hκ).2 (hF j (Finset.mem_filter.1 hj).1)
    refine Nonfast.sum_rpow_le_of_sep S (fun j => κ • cfg.x j) (fun j => cfg.t j / κ) y₁
      (by positivity) hK (by positivity) hg hg1 (fun j _ => hbpos j) hbB ?_ ?_
    · intro j hj
      show dist y₁ (κ • cfg.x j) ≤ 602 * Scales.K g / (cfg.t j / κ)
      obtain ⟨yj, hyj, hTj⟩ := (Finset.mem_filter.1 hj).2
      have hs := hsupp j (κ⁻¹ • yj) (hTC j yj hTj)
      have hd : dist yj (κ • cfg.x j) = κ * dist (κ⁻¹ • yj) (cfg.x j) := by
        calc dist yj (κ • cfg.x j) = dist (κ • κ⁻¹ • yj) (κ • cfg.x j) := by
              rw [smul_inv_smul₀ hκ.ne']
          _ = ‖κ‖ * dist (κ⁻¹ • yj) (cfg.x j) := dist_smul₀ _ _ _
          _ = κ * dist (κ⁻¹ • yj) (cfg.x j) := by rw [Real.norm_of_nonneg hκ.le]
      have h1 := Nonfast.dist_le_two_of_mem_unitSquare hy₁ hyj
      have h2 : dist yj (κ • cfg.x j) ≤ 2 * Scales.K g / (cfg.t j / κ) := by
        rw [hd, div_div_eq_mul_div, mul_comm (2 * Scales.K g) κ, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hs hκ.le
      have h3 := hbB j hj
      have hbj := hbpos j
      calc dist y₁ (κ • cfg.x j) ≤ dist y₁ yj + dist yj (κ • cfg.x j) := dist_triangle _ _ _
        _ ≤ 2 + 2 * Scales.K g / (cfg.t j / κ) := add_le_add h1 h2
        _ ≤ 602 * Scales.K g / (cfg.t j / κ) := by
          rw [le_div_iff₀ hbj, add_mul, div_mul_cancel₀ _ hbj.ne']
          linarith
    · intro i _ j _ hij hle
      show Scales.K g / (cfg.t j / κ) ≤ dist (κ • cfg.x i) (κ • cfg.x j)
      have htle : cfg.t i ≤ cfg.t j := (div_le_div_iff_of_pos_right hκ).1 hle
      have hs := h.sep_center i j hij htle
      rw [dist_smul₀, Real.norm_of_nonneg hκ.le, div_div_eq_mul_div, mul_comm (Scales.K g) κ,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hs hκ.le
  have hint : Integrable fun y => rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g :=
    (integrable_finsetSum F fun j _ => hTp j).congr (Eventually.of_forall fun y => (hpow y).symm)
  refine ⟨hint.integrableOn, ?_⟩
  have hE : 0 ≤ 3 / L1 g := by positivity
  have h2408 : 4 * (602 * Scales.K g) / Scales.K g = 2408 := by
    rw [mul_div_assoc, mul_div_assoc, div_self hK.ne']
    norm_num
  calc ∫ y in unitSquare m, rescale κ 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g
      = ∫ y in unitSquare m, ∑ j ∈ S, T j y ^ p g :=
        setIntegral_congr_fun (measurableSet_unitSquare m) hpowQ
    _ ≤ ∫ y, ∑ j ∈ S, T j y ^ p g :=
        setIntegral_le_integral (integrable_finsetSum S fun j _ => hTp j)
          (Eventually.of_forall fun y => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hT0 j y) _)
    _ = ∑ j ∈ S, ∫ y, T j y ^ p g := integral_finsetSum S fun j _ => hTp j
    _ = ∑ j ∈ S, κ ^ (-(2 * g)) * ∫ x, cfg.C g j x ^ p g := Finset.sum_congr rfl fun j _ => hTint j
    _ ≤ ∑ j ∈ S, κ ^ (-(2 * g)) * (3 * cfg.t j ^ (2 * g) / L1 g) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsite j) (by positivity)
    _ = 3 / L1 g * ∑ j ∈ S, (cfg.t j / κ) ^ (2 * g) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.div_rpow (hb.t_pos j).le hκ.le, Real.rpow_neg hκ.le]
        ring
    _ ≤ 3 / L1 g *
          (4 * (300 * Scales.K g) ^ (2 * g) * (1 + 4 * (602 * Scales.K g) / Scales.K g) ^ 2 / g) :=
        mul_le_mul_of_nonneg_left hpack hE
    _ = 4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * 3 / (g * L1 g) := by
        rw [h2408]
        ring

/-- **Nonfast sites** (paper, line 1204): a site which is not fast in the band `κ`
(`log(p_j/κ) ≤ 2d`) has `t_j ≤ e p_j ≤ e^{1 + 2d} κ ≤ 300Kκ`, by (i) and `d = γ^{.03} ≤ 1`. -/
theorem t_le_of_notMem_fast {c β ν c₀ κ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hκ : 0 < κ) {j : ι} (hj : j ∉ cfg.fast g κ) :
    cfg.t j ≤ 300 * Scales.K g * κ := by
  have hpos := cfg.pl_pos hg hb h j
  have hnf : cfg.mark g κ j ≤ 2 * Scales.d₀' g := by
    simp only [Config.fast, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact not_lt.1 hj
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have hpl : cfg.pl g j ≤ Real.exp 2 * κ := by
    have h1 : Real.log (cfg.pl g j / κ) ≤ 2 := hnf.trans (by linarith)
    have h2 := (Real.log_le_iff_le_exp (div_pos hpos hκ)).1 h1
    rwa [div_le_iff₀ hκ] at h2
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : Real.exp 2 ≤ 9 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith [Real.exp_pos 1]
  have hK1 : 1 ≤ Scales.K g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have hKκ := mul_le_mul_of_nonneg_right hK1 hκ.le
  calc cfg.t j ≤ Real.exp 1 * cfg.pl g j := cfg.t_le_pl hg hc hb h hpos
    _ ≤ 3 * (9 * κ) :=
        mul_le_mul he (hpl.trans (mul_le_mul_of_nonneg_right he2 hκ.le)) hpos.le (by norm_num)
    _ ≤ 300 * Scales.K g * κ := by linarith

end Config

/-- **The nonfast cores per unit square**: there is an absolute `A > 0` such that, if `c > 0` and
`β > 0`, then for small `γ`, in every band `n`, for every set `F` of sites which are not fast in
the band and on every lattice unit square `Q` in band units, `‖Σ_{j∈F} (C_j)_{κ_n}‖_{L^p(Q)} ≤ A`,
`p = 1 + γ`. -/
def NonfastCorePriceStatement : Prop := ∃ A : ℝ, 0 < A ∧ ∀ c β ν c₀ : ℝ, 0 < c → 0 < β →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (F : Finset ι), (∀ j ∈ F, j ∉ cfg.fast g (bandMom g n)) →
        ∀ m : Fin 2 → ℤ,
          eLpNorm (fun y => ∑ j ∈ F, Config.bandScale (bandMom g n) (cfg.C g j) y)
            (ENNReal.ofReal (p g)) (volume.restrict (unitSquare m)) ≤ ENNReal.ofReal A

/-- **The nonfast cores per unit square.** The sites of `F` have `t_j ≤ 300Kκ_n`
(`Config.t_le_of_notMem_fast`), so the bound of `Config.integral_rescale_sum_C_rpow_le` applies;
it is at most `A₀ = 4 · 2409² · 300² e · 3 / c_L`, since `(300K)^{2γ} ≤ 300² e` and
`γ L₁ ≥ c_L`, and `A = A₀ + 1` works since `A₀ ≤ A^p`. -/
theorem nonfastCore_price : NonfastCorePriceStatement := by
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  have hA₀ : 0 ≤ 4 * 2409 ^ 2 * (300 ^ 2 * Real.exp 1) * 3 / cL := by positivity
  refine ⟨4 * 2409 ^ 2 * (300 ^ 2 * Real.exp 1) * 3 / cL + 1, by positivity,
    fun c β ν c₀ hc hβ => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with g hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h n F hF m
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hp0 : 0 < p g := by show 0 < 1 + g; linarith
  have hp1 : 1 ≤ p g := by show 1 ≤ 1 + g; linarith
  have hA1 : 1 ≤ 4 * 2409 ^ 2 * (300 ^ 2 * Real.exp 1) * 3 / cL + 1 := by linarith
  have hFt : ∀ j ∈ F, cfg.t j ≤ 300 * Scales.K g * bandMom g n := fun j hj =>
    cfg.t_le_of_notMem_fast hg0 hg1.le hc hb h hκ (hF j hj)
  have hYr : (fun y => ∑ j ∈ F, Config.bandScale (bandMom g n) (cfg.C g j) y) =
      rescale (bandMom g n) 0 (fun z => ∑ j ∈ F, cfg.C g j z) :=
    funext fun y => Config.sum_bandScale_eq_rescale (bandMom g n) F (fun j => cfg.C g j) y
  rw [hYr]
  obtain ⟨hint, hle⟩ := cfg.integral_rescale_sum_C_rpow_le hg0 hg1.le hβ.le hb h hκ F hFt m
  have hY0 : ∀ y, 0 ≤ rescale (bandMom g n) 0 (fun z => ∑ j ∈ F, cfg.C g j z) y := fun y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => cfg.C_nonneg g j _)
  have hYm : Measurable (rescale (bandMom g n) 0 (fun z => ∑ j ∈ F, cfg.C g j z)) := by
    have hX : Measurable (fun z => ∑ j ∈ F, cfg.C g j z) :=
      Finset.measurable_sum _ fun j _ => cfg.measurable_C g hb j
    have hs : Measurable fun y : Plane => (0 : Plane) + (bandMom g n)⁻¹ • y := by fun_prop
    exact (hX.comp hs).const_mul _
  have hfun : (fun y => |rescale (bandMom g n) 0 (fun z => ∑ j ∈ F, cfg.C g j z) y| ^ p g) =
      fun y => rescale (bandMom g n) 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g :=
    funext fun y => congrArg (· ^ p g) (abs_of_nonneg (hY0 y))
  have h300 := Nonfast.rpow_three_hundred_K_le hg0 hg1.le
  have hL : cL ≤ g * L1 g := by
    have := hL1 g hg0 hg1.le
    rwa [div_le_iff₀ hg0, mul_comm] at this
  refine eLpNorm_restrict_le_of_integral hp0 (by linarith) hYm.aestronglyMeasurable ?_ ?_
  · rw [hfun]
    exact hint
  · rw [hfun]
    calc ∫ y in unitSquare m, rescale (bandMom g n) 0 (fun z => ∑ j ∈ F, cfg.C g j z) y ^ p g
        ≤ 4 * 2409 ^ 2 * (300 * Scales.K g) ^ (2 * g) * 3 / (g * L1 g) := hle
      _ ≤ 4 * 2409 ^ 2 * (300 ^ 2 * Real.exp 1) * 3 / cL := by gcongr
      _ ≤ 4 * 2409 ^ 2 * (300 ^ 2 * Real.exp 1) * 3 / cL + 1 := by linarith
      _ ≤ (4 * 2409 ^ 2 * (300 ^ 2 * Real.exp 1) * 3 / cL + 1) ^ p g :=
          Real.self_le_rpow_of_one_le hA1 hp1

open Classical in
/-- **Form bound for the nonfast cores in band units**: there is `C > 0` such that for small `γ`,
in every band `n` and for every `w ∈ H¹` (band units), the cores of the sites which are not fast in
the band satisfy `∫ Σ_{j nonfast} (C_j)_{κ_n} |w|² ≤ C γ^{-1} ‖w‖²_{H¹}`. -/
def NonfastCoreFormStatement : Prop :=
  ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (w : H1),
        Integrable (fun y => (∑ j ∈ Finset.univ.filter (fun j => j ∉ cfg.fast g (bandMom g n)),
            Config.bandScale (bandMom g n) (cfg.C g j) y) * toL2 w y ^ 2) ∧
        ∫ y, (∑ j ∈ Finset.univ.filter (fun j => j ∉ cfg.fast g (bandMom g n)),
            Config.bandScale (bandMom g n) (cfg.C g j) y) * toL2 w y ^ 2 ≤ C / g * ‖w‖ ^ 2

/-- **Form bound for the nonfast cores in band units.** The form bound by unit squares
(`form_bound`) with `q = p` and the bound `A` of `nonfastCore_price` gives
`C (p/(p - 1)) A = C (1 + γ) A / γ ≤ 2CA/γ`. -/
theorem nonfastCore_form : NonfastCoreFormStatement := by
  intro c β ν c₀ hc hβ _ _
  obtain ⟨A, hA, hprice⟩ := nonfastCore_price
  obtain ⟨C, hC, hform⟩ := form_bound
  refine ⟨2 * C * A, by positivity, ?_⟩
  filter_upwards [hprice c β ν c₀ hc hβ, Ioo_mem_nhdsGT one_pos] with g hpr hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb h n w
  have key : ∀ F : Finset ι, (∀ j ∈ F, j ∉ cfg.fast g (bandMom g n)) →
      Integrable (fun y => (∑ j ∈ F, Config.bandScale (bandMom g n) (cfg.C g j) y) *
        toL2 w y ^ 2) ∧
      ∫ y, (∑ j ∈ F, Config.bandScale (bandMom g n) (cfg.C g j) y) * toL2 w y ^ 2 ≤
        2 * C * A / g * ‖w‖ ^ 2 := by
    intro F hF
    obtain ⟨hint, hle⟩ := hform (p g) (by show 1 < 1 + g; linarith) A hA.le
      (fun y => ∑ j ∈ F, Config.bandScale (bandMom g n) (cfg.C g j) y) (hpr ι cfg hb h n F hF) w
    refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    have hp : p g / (p g - 1) = (1 + g) / g := by
      show (1 + g) / (1 + g - 1) = (1 + g) / g
      rw [add_sub_cancel_left]
    rw [hp]
    calc C * ((1 + g) / g) * A = C * A * (1 + g) / g := by ring
      _ ≤ C * A * 2 / g := by gcongr; linarith
      _ = 2 * C * A / g := by ring
  refine key _ fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hj

end LTSmallExp.Comparison
