import LTSmallExp.Comparison.Reduction.Residual.SiteBounds
import LTSmallExp.Comparison.Reduction.Residual.Active
import LTSmallExp.Comparison.Reduction.Residual.Small

/-!
# The field of the residual: proof of (res) (paper, lines 1491–1506)

Notation: `u = G_k s_R`, `u_j = G_k(1_{V_j} s_R)`, `F_j`, `[v]_j²` as in `Residual.lean`,
`q_j = k/t_j`, `a_j = p_j/κ`, `ε = e^{-cJ}`, `A = C_o γ^{-C_o} δ^{1/p}` (the factor of (osc)),
`Φ_j(b) = C_h L_j(1 + q_jL_j) e^{-2q_j(L_j-b-1)}` (the factor of (hom)), `η = 8C_h T e^{-T/2}`,
`z_j = 1_{a_j ≥ γ³} ∫Z_j u²` (`zw`).

* (SB) (`sq_resField_le_of_le`): if `u_j² ≤ a` on `V_j` and `t_j|y - x_j| ≤ b < L_j`, then
  `u(y)² ≤ 2a(1 + 2Φ_j(b)) + 4Φ_j(b)[u]_j²`, by `u = u_j + (u - u_j)` and
  `[u - u_j]_j² ≤ 2[u]_j² + 2a`.
* Momenta. By (pole), `t_j ≤ e^{ε+d} k a_j`: a slow site (`a_j < e^{-2d}`) has
  `q_j ≥ e^{d-ε} ≥ 1 + d/2`, a site of the inner part (`a_j ≤ 100K`) has `q_j ≥ 1/(200K) ≥ γ`, and
  a site with `a_j < γ³` has `q_j ≥ 1/(2γ³)`. In each case `q_j ≥ γ`, so (osc) bounds
  `u_j² ≤ AF_j` on `V_j`.
* A slow site (`slow_site_le`): the core lies in `t_j|y - x_j| ≤ e^{-β/γ} ≤ 1`, so (SB) with
  `b = 1` and `Φ_j(1) ≤ 1` give `∫C_j u² ≤ (6AF_j + 4Φ_j(1)[u]_j²) ∫C_j`, and
  `∫u² dμ_j ≤ 6AF_j + 4Φ_j(1)[u]_j² + ∫σ_j u²/∫Y_j`.
* A site of the inner part (`inner_site_le`): `D_j` lives in `t_j|y - x_j| < 2K`, so (SB) with
  `b = 2K` gives `∫D_j u² ≤ 6AF_j + 4m'_jΦ_j(2K)[u]_j²` (`m'_j ≤ 1`).
* The coefficients (`slow_coeff_le`, `inner_coeff_le`): `4Φ_j(1)[u]_j²` and `4m'_jΦ_j(2K)[u]_j²`
  are `≤ (γ^m/8) z_j + η[u]_j²`. If `a_j ≥ γ³` and (for slow sites) `L_j < T`, `Z_j` pays:
  `∫Z_j u² ≥ πL_j² e^{-2(1+d/4)L_j}[u]_j²` against `Φ_j(1) ≤ 4C_h e^{8} L_j² e^{-dL_j/2}
  e^{-2(1+d/4)L_j}` (`q_j ≥ 1 + d/2`), resp. `∫Z_j u² ≥ C_Z(K/L_j)² m'_j[u]_j²` against
  `Φ_j(2K) ≤ 2C_h L_j e^{-q_jL_j/2}` (`q_jL_j ≥ cJ/(200K)`). Otherwise (`L_j = T`, or
  `a_j < γ³`, so `q_j ≥ 1/(2γ³)`) the coefficient is `≤ η`.
* The sum (`res_of_small`): `Σ_j F_j ≤ δ^{-1/8}∫θ|f_R|²`, the means `[u]_j²` pack
  (`sum_apMeanSq_le`, `t_j ≤ k` resp. `t_j ≤ 200Kk`), the tails pack
  (`sum_integral_tail_mul_le`), and the active sites are bounded by `active_explicit`;
  `k²∫u² ≤ ⟨s_R, G_k s_R⟩`.
-/

open MeasureTheory Metric Filter Topology
open LTFixedRank (L1)
open LTFixedRank.Exps (p)

noncomputable section

namespace LTSmallExp.Comparison

/-- `C L(1 + qL) e^{-2q(L-b-1)} ≤ 2C L₂ e^{-q₁L₁/2}` for `q ≥ q₁ ≥ 0`, `0 ≤ L₁ ≤ L ≤ L₂` and
`2(b + 1) ≤ L`. -/
theorem hom_factor_le {C L q b q₁ L₁ L₂ : ℝ} (hC : 0 ≤ C) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q)
    (hL₁ : 0 ≤ L₁) (hL₁L : L₁ ≤ L) (hLL₂ : L ≤ L₂) (hbL : 2 * (b + 1) ≤ L) :
    C * L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1))) ≤
      2 * C * L₂ * Real.exp (-(q₁ * L₁ / 2)) := by
  have hL : 0 ≤ L := hL₁.trans hL₁L
  have h1 := phi_le_two_mul_exp (hq₁.trans hq) hbL hL
  have h2 := mul_exp_neg_le hq₁ hq hL₁ hL₁L hLL₂
  calc C * L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1)))
      = C * (L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1)))) := by ring
    _ ≤ C * (2 * L * Real.exp (-(q * L / 2))) := mul_le_mul_of_nonneg_left h1 hC
    _ = 2 * C * (L * Real.exp (-(q * L / 2))) := by ring
    _ ≤ 2 * C * (L₂ * Real.exp (-(q₁ * L₁ / 2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * C * L₂ * Real.exp (-(q₁ * L₁ / 2)) := by ring

/-- For `q ≥ 1/(2γ³)`: `4C_h L(1 + qL) e^{-2q(L-b-1)} ≤ η = 8C_h T e^{-T/2}`. -/
theorem four_hom_factor_le_of_small {c β c₀ CZ Co Ch Ca cL : ℝ} {m : ℕ} {g : ℝ}
    (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hCh : 0 < Ch) {L q b : ℝ}
    (hcJ : 0 ≤ c * Scales.J g) (hLge : c * Scales.J g ≤ L) (hLle : L ≤ Scales.T₀ g)
    (hbL : 2 * (b + 1) ≤ L) (hq : 1 / (2 * g ^ 3) ≤ q) :
    4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1)))) ≤
      8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) := by
  have hg := hS.pos
  have h1 := hom_factor_le hCh.le (by positivity) hq hcJ hLge hLle hbL
  have h2 : Real.exp (-(1 / (2 * g ^ 3) * (c * Scales.J g) / 2)) ≤
      Real.exp (-(Scales.T₀ g / 2)) := by
    apply Real.exp_le_exp.2
    have h3 := hS.g3
    have : Scales.T₀ g ≤ 1 / (2 * g ^ 3) * (c * Scales.J g) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hT : 0 ≤ Scales.T₀ g := by unfold Scales.T₀; positivity
  calc 4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - b - 1))))
      ≤ 4 * (2 * Ch * Scales.T₀ g * Real.exp (-(1 / (2 * g ^ 3) * (c * Scales.J g) / 2))) := by
        linarith
    _ ≤ 4 * (2 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2))) := by gcongr
    _ = 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) := by ring

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

variable (g) in
/-- The `Z`-weight of the site `j` in the band `κ`: `z_j = 1_{a_j ≥ γ³} ∫Z_j v²`. -/
def zw (CZ κ : ℝ) (v : Plane → ℝ) (j : ι) : ℝ :=
  if g ^ 3 ≤ cfg.pl g j / κ then ∫ y, cfg.Zj g CZ j y * v y ^ 2 else 0

omit [Fintype ι] in
theorem zw_nonneg {CZ : ℝ} (hCZ : 0 ≤ CZ) (κ : ℝ) (v : Plane → ℝ) (j : ι) :
    0 ≤ cfg.zw g CZ κ v j := by
  unfold zw
  split_ifs
  · exact integral_nonneg fun y => mul_nonneg (cfg.Zj_nonneg hCZ j y) (sq_nonneg _)
  · exact le_rfl

omit [Fintype ι] in
theorem integrable_Zj_mul (CZ : ℝ) (j : ι) {v : Plane → ℝ} (hv : Continuous v) {M : ℝ}
    (hM : ∀ y, |v y| ≤ M) : Integrable fun y => cfg.Zj g CZ j y * v y ^ 2 := by
  have hfin : volume (cfg.Vd j) ≠ ⊤ := measure_ball_lt_top.ne
  have hZ : Integrable (cfg.Zj g CZ j) := by
    unfold Zj
    exact (integrableOn_const hfin).integrable_indicator (cfg.measurableSet_Vd' j)
  refine hZ.mul_bdd (hv.pow 2).aestronglyMeasurable (c := M ^ 2)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2

/-- `Σ_j z_j = ∫ Z_κ v²`, `Z_κ = Σ_{a_j ≥ γ³} Z_j`. -/
theorem sum_zw (CZ κ : ℝ) {v : Plane → ℝ} (hv : Continuous v) {M : ℝ} (hM : ∀ y, |v y| ≤ M) :
    ∑ j, cfg.zw g CZ κ v j =
      ∫ y, (∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / κ), cfg.Zj g CZ j y) *
        v y ^ 2 := by
  unfold zw
  rw [← Finset.sum_filter, ← integral_finsetSum _ fun j _ => cfg.integrable_Zj_mul CZ j hv hM]
  congr 1
  funext y
  rw [Finset.sum_mul]

/-! ### Native momenta -/

/-- `t_j ≤ e^{ε+d} k a_j` for `k ≥ κe^{-d}` (by (pole)). -/
theorem t_le_mul_ratio (hg : 0 < g) (hb : cfg.Basic g) {c β ν c₀ : ℝ} (hh : cfg.Hyp g c β ν c₀)
    {κ k : ℝ} (hκ : 0 < κ) (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k) (j : ι) :
    cfg.t j ≤
      Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) * k * (cfg.pl g j / κ) := by
  have hpl := cfg.pl_pos hg hb hh j
  have hκk : κ ≤ Real.exp (Scales.d₀' g) * k := by
    calc κ = Real.exp (Scales.d₀' g) * (κ * Real.exp (-Scales.d₀' g)) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (Scales.d₀' g) * k := mul_le_mul_of_nonneg_left hk1 (Real.exp_pos _).le
  calc cfg.t j ≤ Real.exp (Real.exp (-(c * Scales.J g))) * cfg.pl g j :=
        cfg.t_le_exp_mul_pl hg hb hh j
    _ = Real.exp (Real.exp (-(c * Scales.J g))) * κ * (cfg.pl g j / κ) := by
        field_simp
    _ ≤ Real.exp (Real.exp (-(c * Scales.J g))) * (Real.exp (Scales.d₀' g) * k) *
          (cfg.pl g j / κ) := by gcongr
    _ = Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) * k * (cfg.pl g j / κ) := by
        rw [Real.exp_add]; ring

omit [Fintype ι] in
/-- `k/t_j ≥ 1/X` from `t_j ≤ Xk`. -/
theorem one_div_le_div_t (hb : cfg.Basic g) {j : ι} {X k : ℝ} (hX : 0 < X)
    (h : cfg.t j ≤ X * k) : 1 / X ≤ k / cfg.t j := by
  rw [le_div_iff₀ (hb.t_pos j), one_div, inv_mul_le_iff₀ hX]
  exact h

section Momenta

variable {c β ν c₀ CZ Co Ch Ca cL : ℝ} {m : ℕ}

/-- A slow site has `t_j ≤ k` and `q_j ≥ 1 + d/2`. -/
theorem slow_momentum (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ) (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k)
    {j : ι} (hj : cfg.IsSlow g κ j) :
    cfg.t j ≤ k ∧ 1 + Scales.d₀' g / 2 ≤ k / cfg.t j := by
  have hg := hS.pos
  have ht := hb.t_pos j
  have hk : 0 < k := (mul_pos hκ (Real.exp_pos _)).trans_le hk1
  have hεd : Real.exp (-(c * Scales.J g)) ≤ Scales.d₀' g / 2 := hS.εd
  have hd0 : 0 < Scales.d₀' g := by unfold Scales.d₀'; positivity
  have ha : cfg.pl g j / κ < Real.exp (-(2 * Scales.d₀' g)) :=
    (Real.log_lt_iff_lt_exp (div_pos (cfg.pl_pos hg hb hh j) hκ)).1 hj
  have h2 : cfg.t j ≤ Real.exp (Real.exp (-(c * Scales.J g)) - Scales.d₀' g) * k := by
    calc cfg.t j ≤ Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) * k *
          (cfg.pl g j / κ) := cfg.t_le_mul_ratio hg hb hh hκ hk1 j
      _ ≤ Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) * k *
          Real.exp (-(2 * Scales.d₀' g)) := mul_le_mul_of_nonneg_left ha.le (by positivity)
      _ = Real.exp (Real.exp (-(c * Scales.J g)) - Scales.d₀' g) * k := by
        rw [mul_right_comm, ← Real.exp_add]
        congr 2
        ring
  have h3 : Real.exp (Real.exp (-(c * Scales.J g)) - Scales.d₀' g) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  refine ⟨h2.trans (mul_le_of_le_one_left hk.le h3), ?_⟩
  rw [le_div_iff₀ ht]
  have h4 : 1 + Scales.d₀' g / 2 ≤ Real.exp (Scales.d₀' g - Real.exp (-(c * Scales.J g))) := by
    have := Real.add_one_le_exp (Scales.d₀' g - Real.exp (-(c * Scales.J g)))
    linarith
  have h5 : Real.exp (Scales.d₀' g - Real.exp (-(c * Scales.J g))) *
      Real.exp (Real.exp (-(c * Scales.J g)) - Scales.d₀' g) = 1 := by
    rw [← Real.exp_add, show Scales.d₀' g - Real.exp (-(c * Scales.J g)) +
      (Real.exp (-(c * Scales.J g)) - Scales.d₀' g) = 0 by ring, Real.exp_zero]
  calc (1 + Scales.d₀' g / 2) * cfg.t j
      ≤ Real.exp (Scales.d₀' g - Real.exp (-(c * Scales.J g))) *
        (Real.exp (Real.exp (-(c * Scales.J g)) - Scales.d₀' g) * k) :=
        mul_le_mul h4 h2 ht.le (Real.exp_pos _).le
    _ = k := by rw [← mul_assoc, h5, one_mul]

/-- A site of the inner part (`a_j ≤ 100K`) has `t_j ≤ 200Kk`. -/
theorem inner_momentum (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ) (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k)
    {j : ι} (hj : cfg.pl g j / κ ≤ 100 * Scales.K g) : cfg.t j ≤ 200 * Scales.K g * k := by
  have hg := hS.pos
  have hk : 0 < k := (mul_pos hκ (Real.exp_pos _)).trans_le hk1
  have ha : 0 ≤ cfg.pl g j / κ := (div_pos (cfg.pl_pos hg hb hh j) hκ).le
  calc cfg.t j ≤ Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) * k *
        (cfg.pl g j / κ) := cfg.t_le_mul_ratio hg hb hh hκ hk1 j
    _ ≤ 2 * k * (100 * Scales.K g) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS.exp2 hk.le) hj ha (by positivity)
    _ = 200 * Scales.K g * k := by ring

/-- A site with `a_j < γ³` has `t_j ≤ 2γ³k`. -/
theorem small_momentum (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ) (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k)
    {j : ι} (hj : cfg.pl g j / κ < g ^ 3) : cfg.t j ≤ 2 * g ^ 3 * k := by
  have hg := hS.pos
  have hk : 0 < k := (mul_pos hκ (Real.exp_pos _)).trans_le hk1
  have ha : 0 ≤ cfg.pl g j / κ := (div_pos (cfg.pl_pos hg hb hh j) hκ).le
  calc cfg.t j ≤ Real.exp (Real.exp (-(c * Scales.J g)) + Scales.d₀' g) * k *
        (cfg.pl g j / κ) := cfg.t_le_mul_ratio hg hb hh hκ hk1 j
    _ ≤ 2 * k * g ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS.exp2 hk.le) hj.le ha (by positivity)
    _ = 2 * g ^ 3 * k := by ring

end Momenta

/-! ### (SB) and the per-site bounds -/

/-- **(SB)**: if `u_j² ≤ a` on `V_j`, `t_j|y - x_j| ≤ b < L_j` and (hom) holds at `y` with the
factor `Φ ≥ 0`, then `u(y)² ≤ 2a(1 + 2Φ) + 4Φ[u]_j²`. -/
theorem sq_resField_le_of_le (hb : cfg.Basic g) {k : ℝ} (hk : 0 < k) {f : Plane → ℝ}
    (hf : MemLp f 2) {j : ι} (hL : 0 < cfg.aper j) {a Φ b : ℝ} (hΦ : 0 ≤ Φ)
    (hbL : b < cfg.aper j) (hosc : ∀ y ∈ cfg.Vd j, cfg.resFieldIn g k f j y ^ 2 ≤ a)
    {y : Plane} (hy : cfg.t j * dist y (cfg.x j) ≤ b)
    (hhom : (cfg.resField g k f y - cfg.resFieldIn g k f j y) ^ 2 ≤
      Φ * cfg.apMeanSq j (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w)) :
    cfg.resField g k f y ^ 2 ≤
      2 * a * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j (cfg.resField g k f) := by
  have ht := hb.t_pos j
  have hyV : y ∈ cfg.Vd j := by
    show dist y (cfg.x j) < cfg.aper j / cfg.t j
    rw [lt_div_iff₀ ht, mul_comm]
    exact hy.trans_lt hbL
  exact cfg.sq_le_of_osc_hom ht hL (cfg.continuous_resField hb hk hf)
    (continuous_srcPot hk one_lt_two ((cfg.memLp_two_resSrc hb hf).indicator
      (cfg.measurableSet_Vd' j).nullMeasurableSet)) hΦ hosc hyV hhom

section Sites

variable {c β ν c₀ CZ Co Ch Ca cL : ℝ} {m : ℕ}

/-- **The coefficient of a slow site**: `4Φ_j(1)[v]_j² ≤ (γ^m/8) z_j + η[v]_j²`. -/
theorem slow_coeff_le (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hCZ : 0 < CZ) (hCh : 0 < Ch)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ)
    (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k) {j : ι} (hj : cfg.IsSlow g κ j) (v : Plane → ℝ) :
    4 * (Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
        Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - 1 - 1)))) * cfg.apMeanSq j v ≤
      g ^ m / 8 * cfg.zw g CZ κ v j +
        8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) * cfg.apMeanSq j v := by
  have hg := hS.pos
  have ht := hb.t_pos j
  have hLge : c * Scales.J g ≤ cfg.aper j := hh.aper_ge j
  have hLle : cfg.aper j ≤ Scales.T₀ g := hh.aper_le j
  have hKJ := hS.KJ
  have hK1 := hS.one_le_K
  have hcJ : 0 ≤ c * Scales.J g := by linarith
  have hL0 : 0 < cfg.aper j := by linarith
  obtain ⟨-, hq⟩ := cfg.slow_momentum hS hb hh hκ hk1 hj
  have hd0 : 0 < Scales.d₀' g := by unfold Scales.d₀'; positivity
  have hdle : Scales.d₀' g ≤ 1 / 4 := hS.d_le
  have hM := cfg.apMeanSq_nonneg j v
  have hzz0 := cfg.zw_nonneg (g := g) hCZ.le κ v j
  have hgm : 0 ≤ g ^ m / 8 := by positivity
  have hη0 : 0 ≤ 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) := by
    have : 0 ≤ Scales.T₀ g := by unfold Scales.T₀; positivity
    positivity
  set L := cfg.aper j with hL_def
  set q := k / cfg.t j with hq_def
  set d := Scales.d₀' g with hd_def
  set T := Scales.T₀ g with hT_def
  have hq1 : 1 ≤ q := by linarith
  suffices h : 4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1)))) ≤
      8 * Ch * T * Real.exp (-(T / 2)) ∨
      4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1)))) * cfg.apMeanSq j v ≤
        g ^ m / 8 * cfg.zw g CZ κ v j by
    rcases h with h | h
    · have h1 := mul_le_mul_of_nonneg_right h hM
      have h2 := mul_nonneg hgm hzz0
      linarith
    · have h2 := mul_nonneg hη0 hM
      linarith
  by_cases ha : g ^ 3 ≤ cfg.pl g j / κ
  · by_cases hLT : L < T
    · right
      have hzw : cfg.zw g CZ κ v j = ∫ y, cfg.Zj g CZ j y * v y ^ 2 := ite_eq_left ha
      rw [hzw]
      have hZ := cfg.le_integral_Zj_mul_sq' hCZ.le ht hL0 hLT v
      have h1 := one_add_mul_exp_le (q₀ := 1 + d / 2) (by linarith) hq (by linarith : (4 : ℝ) ≤ L)
      have h2 : 2 + (1 + d / 2) * L ≤ 4 * L := by
        nlinarith [mul_le_mul_of_nonneg_right hdle hL0.le]
      have h3 : Real.exp (-(2 * (1 + d / 2) * (L - 2))) ≤
          Real.exp 8 * Real.exp (-(d * (c * Scales.J g) / 2)) *
            Real.exp (-(2 * (1 + d / 4) * L)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [mul_nonneg hd0.le (sub_nonneg.2 hLge)]
      have hZs : 128 * Ch * Real.exp 8 * Real.exp (-(d * (c * Scales.J g) / 2)) ≤
          Real.pi * g ^ m := hS.Zs
      have hE := Real.exp_pos (-(2 * (1 + d / 4) * L))
      have hΦ : 4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1)))) ≤
          g ^ m / 8 * (Real.pi * L ^ 2 * Real.exp (-(2 * (1 + d / 4) * L))) := by
        calc 4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1))))
            = 4 * Ch * L * ((1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1)))) := by ring
          _ ≤ 4 * Ch * L * ((2 + (1 + d / 2) * L) * Real.exp (-(2 * (1 + d / 2) * (L - 2)))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ 4 * Ch * L * (4 * L * (Real.exp 8 * Real.exp (-(d * (c * Scales.J g) / 2)) *
                Real.exp (-(2 * (1 + d / 4) * L)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
                (by positivity)
          _ = 16 * Ch * Real.exp 8 * Real.exp (-(d * (c * Scales.J g) / 2)) *
                (L ^ 2 * Real.exp (-(2 * (1 + d / 4) * L))) := by ring
          _ ≤ Real.pi * g ^ m / 8 * (L ^ 2 * Real.exp (-(2 * (1 + d / 4) * L))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith
          _ = g ^ m / 8 * (Real.pi * L ^ 2 * Real.exp (-(2 * (1 + d / 4) * L))) := by ring
      calc 4 * (Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - 1 - 1)))) * cfg.apMeanSq j v
          ≤ g ^ m / 8 * (Real.pi * L ^ 2 * Real.exp (-(2 * (1 + d / 4) * L))) *
              cfg.apMeanSq j v := mul_le_mul_of_nonneg_right hΦ hM
        _ = g ^ m / 8 * (Real.pi * L ^ 2 * Real.exp (-(2 * (1 + d / 4) * L)) *
              cfg.apMeanSq j v) := by ring
        _ ≤ g ^ m / 8 * ∫ y, cfg.Zj g CZ j y * v y ^ 2 := mul_le_mul_of_nonneg_left hZ hgm
    · left
      have hLT' : T ≤ L := not_lt.1 hLT
      have h1 := hom_factor_le (b := 1) hCh.le zero_le_one hq1 (by linarith) hLT' hLle
        (by linarith)
      rw [one_mul] at h1
      linarith
  · left
    have hsm := cfg.small_momentum hS hb hh hκ hk1 (not_le.1 ha)
    have hq' : 1 / (2 * g ^ 3) ≤ q := cfg.one_div_le_div_t hb (by positivity) hsm
    exact four_hom_factor_le_of_small (b := 1) hS hCh hcJ hLge hLle (by linarith) hq'

/-- **The coefficient of a site of the inner part**: `4m'_jΦ_j(2K)[v]_j² ≤ (γ^m/8) z_j +
η[v]_j²`. -/
theorem inner_coeff_le (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hCZ : 0 < CZ) (hCh : 0 < Ch)
    (hL1 : 1 ≤ L1 g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ)
    (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k) {j : ι} (hj : cfg.pl g j / κ ≤ 100 * Scales.K g)
    (v : Plane → ℝ) :
    4 * cfg.mp g j * (Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
        Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - 2 * Scales.K g - 1)))) *
        cfg.apMeanSq j v ≤
      g ^ m / 8 * cfg.zw g CZ κ v j +
        8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) * cfg.apMeanSq j v := by
  have hg := hS.pos
  have ht := hb.t_pos j
  have hLge : c * Scales.J g ≤ cfg.aper j := hh.aper_ge j
  have hLle : cfg.aper j ≤ Scales.T₀ g := hh.aper_le j
  have hKJ := hS.KJ
  have hK1 := hS.one_le_K
  have hcJ : 0 ≤ c * Scales.J g := by linarith
  have hL0 : 0 < cfg.aper j := by linarith
  have hM := cfg.apMeanSq_nonneg j v
  have hzz0 := cfg.zw_nonneg (g := g) hCZ.le κ v j
  have hgm : 0 ≤ g ^ m / 8 := by positivity
  have hη0 : 0 ≤ 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) := by
    have : 0 ≤ Scales.T₀ g := by unfold Scales.T₀; positivity
    positivity
  have hmp0 : 0 ≤ cfg.mp g j := cfg.mp_nonneg j
  have hmp1 : cfg.mp g j ≤ 1 := cfg.mp_le_one hg hS.le_one hb hh hL1 hS.mp j
  have hK0 : 0 < Scales.K g := by linarith
  have hq : 1 / (200 * Scales.K g) ≤ k / cfg.t j :=
    cfg.one_div_le_div_t hb (by positivity) (cfg.inner_momentum hS hb hh hκ hk1 hj)
  set L := cfg.aper j with hL_def
  set q := k / cfg.t j with hq_def
  set T := Scales.T₀ g with hT_def
  set Φ := Ch * L * (1 + q * L) * Real.exp (-(2 * q * (L - 2 * Scales.K g - 1))) with hΦ_def
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hΦ0 : 0 ≤ Φ := by positivity
  by_cases ha : g ^ 3 ≤ cfg.pl g j / κ
  · have hzw : cfg.zw g CZ κ v j = ∫ y, cfg.Zj g CZ j y * v y ^ 2 := ite_eq_left ha
    rw [hzw]
    have hZ := cfg.le_integral_Zj_mul_sq (g := g) CZ ht hL0 v
    have hφ := phi_le_two_mul_exp (b := 2 * Scales.K g) hq0 (by linarith) hL0.le
    have hexp : Real.exp (-(q * L / 2)) ≤
        Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) := by
      apply Real.exp_le_exp.2
      have : 1 / (200 * Scales.K g) * (c * Scales.J g) ≤ q * L :=
        mul_le_mul hq hLge hcJ hq0
      linarith
    have hT0 : 0 ≤ T := le_trans hL0.le hLle
    have hL3 : L ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hL0.le hLle 3
    have hZD : 64 * Ch * T ^ 3 * Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) ≤
        g ^ m * CZ := hS.ZD
    have hkey : 4 * Φ * L ^ 2 ≤ g ^ m / 8 * CZ * Scales.K g ^ 2 := by
      calc 4 * Φ * L ^ 2
          = 4 * Ch * L ^ 2 * (L * (1 + q * L) *
              Real.exp (-(2 * q * (L - 2 * Scales.K g - 1)))) := by rw [hΦ_def]; ring
        _ ≤ 4 * Ch * L ^ 2 * (2 * L * Real.exp (-(q * L / 2))) :=
            mul_le_mul_of_nonneg_left hφ (by positivity)
        _ = 8 * Ch * L ^ 3 * Real.exp (-(q * L / 2)) := by ring
        _ ≤ 8 * Ch * T ^ 3 * Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) := by
            gcongr
        _ ≤ g ^ m / 8 * CZ * 1 := by linarith
        _ ≤ g ^ m / 8 * CZ * Scales.K g ^ 2 := by
            gcongr
            nlinarith
    have hΦZ : 4 * Φ ≤ g ^ m / 8 * (CZ * (Scales.K g / L) ^ 2) := by
      have hL2 : 0 < L ^ 2 := by positivity
      have e : g ^ m / 8 * (CZ * (Scales.K g / L) ^ 2) =
          g ^ m / 8 * CZ * Scales.K g ^ 2 / L ^ 2 := by
        rw [div_pow]; ring
      rw [e, le_div_iff₀ hL2]
      exact hkey
    calc 4 * cfg.mp g j * Φ * cfg.apMeanSq j v = 4 * Φ * (cfg.mp g j * cfg.apMeanSq j v) := by
          ring
      _ ≤ g ^ m / 8 * (CZ * (Scales.K g / L) ^ 2) * (cfg.mp g j * cfg.apMeanSq j v) :=
          mul_le_mul_of_nonneg_right hΦZ (mul_nonneg hmp0 hM)
      _ = g ^ m / 8 * (CZ * (Scales.K g / L) ^ 2 * cfg.mp g j * cfg.apMeanSq j v) := by ring
      _ ≤ g ^ m / 8 * ∫ y, cfg.Zj g CZ j y * v y ^ 2 := mul_le_mul_of_nonneg_left hZ hgm
      _ ≤ g ^ m / 8 * (∫ y, cfg.Zj g CZ j y * v y ^ 2) + 8 * Ch * T * Real.exp (-(T / 2)) *
            cfg.apMeanSq j v := le_add_of_nonneg_right (mul_nonneg hη0 hM)
  · have hzw : cfg.zw g CZ κ v j = 0 := ite_eq_right ha
    rw [hzw, mul_zero, zero_add]
    have hsm := cfg.small_momentum hS hb hh hκ hk1 (not_le.1 ha)
    have hq' : 1 / (2 * g ^ 3) ≤ q := cfg.one_div_le_div_t hb (by positivity) hsm
    have h4 := four_hom_factor_le_of_small (b := 2 * Scales.K g) hS hCh hcJ hLge hLle
      (by linarith) hq'
    calc 4 * cfg.mp g j * Φ * cfg.apMeanSq j v = 4 * (cfg.mp g j * (Φ * cfg.apMeanSq j v)) := by
          ring
      _ ≤ 4 * (1 * (Φ * cfg.apMeanSq j v)) := by gcongr
      _ = 4 * Φ * cfg.apMeanSq j v := by ring
      _ ≤ 8 * Ch * T * Real.exp (-(T / 2)) * cfg.apMeanSq j v :=
          mul_le_mul_of_nonneg_right h4 hM

/-- **A slow site**: `∫u² dμ_j ≤ 6AF_j + ((γ^m/8) z_j + η[u]_j²) + ∫σ_j u²/∫Y_j`. -/
theorem slow_site_le (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hβ : 0 < β) (hν : ν ≤ 1 / 2)
    (hCZ : 0 < CZ) (hCh : 0 < Ch) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ}
    (hκ : 0 < κ) (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k) {f : Plane → ℝ} (hf : MemLp f 2)
    {A : ℝ} (hA : 0 ≤ A) {j : ι} (hj : cfg.IsSlow g κ j)
    (hosc : g * cfg.t j ≤ k → ∀ y ∈ cfg.Vd j,
      cfg.resFieldIn g k f j y ^ 2 ≤ A * cfg.resWeight g f j)
    (hhom : ∀ y : Plane, cfg.t j * dist y (cfg.x j) ≤ 1 →
      (cfg.resField g k f y - cfg.resFieldIn g k f j y) ^ 2 ≤
        Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
          Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - 1 - 1))) *
          cfg.apMeanSq j (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w)) :
    ∫ y, cfg.resField g k f y ^ 2 ∂siteMeasure (cfg.Y g j) ≤
      6 * A * cfg.resWeight g f j +
        (g ^ m / 8 * cfg.zw g CZ κ (cfg.resField g k f) j +
          8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
            cfg.apMeanSq j (cfg.resField g k f)) +
        (∫ y, cfg.tail g j y * cfg.resField g k f y ^ 2) / mass (cfg.Y g j) := by
  have hg := hS.pos
  have ht := hb.t_pos j
  have hk : 0 < k := (mul_pos hκ (Real.exp_pos _)).trans_le hk1
  have hLge : c * Scales.J g ≤ cfg.aper j := hh.aper_ge j
  have hLle : cfg.aper j ≤ Scales.T₀ g := hh.aper_le j
  have hKJ := hS.KJ
  have hK1 := hS.one_le_K
  have hcJ : 0 ≤ c * Scales.J g := by linarith
  have hL0 : 0 < cfg.aper j := by linarith
  obtain ⟨-, hq⟩ := cfg.slow_momentum hS hb hh hκ hk1 hj
  have hd0 : 0 < Scales.d₀' g := by unfold Scales.d₀'; positivity
  have hq1 : 1 ≤ k / cfg.t j := by linarith
  have hgt : g * cfg.t j ≤ k := by
    have : g ≤ k / cfg.t j := by linarith [hS.le_one]
    rwa [le_div_iff₀ ht] at this
  have hF0 : 0 ≤ cfg.resWeight g f j :=
    setIntegral_nonneg (cfg.measurableSet_Vd' j) fun y _ =>
      mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
  have hcoef := cfg.slow_coeff_le hS hCZ hCh hb hh hκ hk1 hj (cfg.resField g k f)
  set u := cfg.resField g k f with hu_def
  set Φ := Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
    Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - 1 - 1))) with hΦ_def
  have hΦ0 : 0 ≤ Φ := by positivity
  have hΦ1 : Φ ≤ 1 := by
    have h := hom_factor_le (b := 1) hCh.le zero_le_one hq1 hcJ hLge hLle (by linarith)
    have h' : 2 * Ch * Scales.T₀ g * Real.exp (-(1 * (c * Scales.J g) / 2)) ≤ 1 := hS.Φ1
    linarith
  have hcore : ∀ y, cfg.C g j y ≠ 0 →
      u y ^ 2 ≤ 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u := by
    intro y hy
    have hy1 : cfg.t j * dist y (cfg.x j) ≤ 1 :=
      (cfg.t_mul_dist_le_of_C_ne_zero hb hh j hy).trans
        (Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (div_pos hβ hg).le))
    exact cfg.sq_resField_le_of_le hb hk hf hL0 hΦ0 (by linarith) (hosc hgt) hy1 (hhom y hy1)
  obtain ⟨M₀, hM₀⟩ := cfg.exists_abs_resField_le hb hk hf
  have hu_cont : Continuous u := cfg.continuous_resField hb hk hf
  have hbd : ∀ y, |u y ^ 2| ≤ M₀ ^ 2 := fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ y) 2
  have hmC := cfg.mass_C_ge hb hh j
  have hmCY := cfg.mass_C_le_mass_Y hb j
  have hm : 0 < mass (cfg.Y g j) := by
    have : 0 < 1 - ν := by linarith
    have : 0 < 4 * Real.pi * g * (1 - ν) := by positivity
    linarith
  rw [cfg.integral_siteMeasure_Y hb j hm (h := fun y => u y ^ 2) (hu_cont.pow 2).measurable hbd,
    add_div]
  have h1 : ∫ y, cfg.C g j y * u y ^ 2 ≤
      (2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u) *
        mass (cfg.C g j) :=
    integral_mul_le_of_support (cfg.integrable_C hb j) (cfg.C_nonneg g j)
      (hu_cont.pow 2).measurable hbd hcore
  have hMu := cfg.apMeanSq_nonneg j u
  have hAF := mul_nonneg hA hF0
  have hM0 : 0 ≤ 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u := by
    positivity
  have h2 : (∫ y, cfg.C g j y * u y ^ 2) / mass (cfg.Y g j) ≤
      2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u := by
    rw [div_le_iff₀ hm]
    exact h1.trans (mul_le_mul_of_nonneg_left hmCY hM0)
  have h3 : 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) ≤ 6 * A * cfg.resWeight g f j := by
    nlinarith
  linarith

/-- **A site of the inner part**: `∫D_j u² ≤ 6AF_j + ((γ^m/8) z_j + η[u]_j²)`. -/
theorem inner_site_le (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hCZ : 0 < CZ) (hCh : 0 < Ch)
    (hL1 : 1 ≤ L1 g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ)
    (hk1 : κ * Real.exp (-Scales.d₀' g) ≤ k) {f : Plane → ℝ} (hf : MemLp f 2) {A : ℝ}
    (hA : 0 ≤ A) {j : ι} (hj : cfg.pl g j / κ ≤ 100 * Scales.K g)
    (hosc : g * cfg.t j ≤ k → ∀ y ∈ cfg.Vd j,
      cfg.resFieldIn g k f j y ^ 2 ≤ A * cfg.resWeight g f j)
    (hhom : ∀ y : Plane, cfg.t j * dist y (cfg.x j) ≤ 2 * Scales.K g →
      (cfg.resField g k f y - cfg.resFieldIn g k f j y) ^ 2 ≤
        Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
          Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - 2 * Scales.K g - 1))) *
          cfg.apMeanSq j (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w)) :
    ∫ y, cfg.D g j y * cfg.resField g k f y ^ 2 ≤
      6 * A * cfg.resWeight g f j +
        (g ^ m / 8 * cfg.zw g CZ κ (cfg.resField g k f) j +
          8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
            cfg.apMeanSq j (cfg.resField g k f)) := by
  have hg := hS.pos
  have ht := hb.t_pos j
  have hk : 0 < k := (mul_pos hκ (Real.exp_pos _)).trans_le hk1
  have hLge : c * Scales.J g ≤ cfg.aper j := hh.aper_ge j
  have hLle : cfg.aper j ≤ Scales.T₀ g := hh.aper_le j
  have hKJ := hS.KJ
  have hK1 := hS.one_le_K
  have hK0 : 0 < Scales.K g := by linarith
  have hcJ : 0 ≤ c * Scales.J g := by linarith
  have hL0 : 0 < cfg.aper j := by linarith
  have hq : 1 / (200 * Scales.K g) ≤ k / cfg.t j :=
    cfg.one_div_le_div_t hb (by positivity) (cfg.inner_momentum hS hb hh hκ hk1 hj)
  have hgt : g * cfg.t j ≤ k := by
    have h1 : g ≤ 1 / (200 * Scales.K g) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hS.Kg]
    have : g ≤ k / cfg.t j := h1.trans hq
    rwa [le_div_iff₀ ht] at this
  have hF0 : 0 ≤ cfg.resWeight g f j :=
    setIntegral_nonneg (cfg.measurableSet_Vd' j) fun y _ =>
      mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
  have hmp0 : 0 ≤ cfg.mp g j := cfg.mp_nonneg j
  have hmp1 : cfg.mp g j ≤ 1 := cfg.mp_le_one hg hS.le_one hb hh hL1 hS.mp j
  have hcoef := cfg.inner_coeff_le hS hCZ hCh hL1 hb hh hκ hk1 hj (cfg.resField g k f)
  set u := cfg.resField g k f with hu_def
  set Φ := Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
    Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - 2 * Scales.K g - 1))) with hΦ_def
  have hq0 : 0 ≤ k / cfg.t j := le_trans (by positivity) hq
  have hΦ0 : 0 ≤ Φ := by positivity
  have hΦ1 : Φ ≤ 1 := by
    have h := hom_factor_le (b := 2 * Scales.K g) hCh.le (by positivity) hq hcJ hLge hLle
      (by linarith)
    have h' : 2 * Ch * Scales.T₀ g *
        Real.exp (-(1 / (200 * Scales.K g) * (c * Scales.J g) / 2)) ≤ 1 := hS.Φ2
    linarith
  have hinner : ∀ y, cfg.D g j y ≠ 0 →
      u y ^ 2 ≤ 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u := by
    intro y hy
    have h := hh.inner_support j y hy
    have hy1 : cfg.t j * dist y (cfg.x j) ≤ 2 * Scales.K g := by
      have h' : dist y (cfg.x j) < 2 * Scales.K g / cfg.t j := h
      rw [lt_div_iff₀ ht] at h'
      linarith
    exact cfg.sq_resField_le_of_le hb hk hf hL0 hΦ0 (by linarith) (hosc hgt) hy1 (hhom y hy1)
  obtain ⟨M₀, hM₀⟩ := cfg.exists_abs_resField_le hb hk hf
  have hu_cont : Continuous u := cfg.continuous_resField hb hk hf
  have hbd : ∀ y, |u y ^ 2| ≤ M₀ ^ 2 := fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ y) 2
  have h1 : ∫ y, cfg.D g j y * u y ^ 2 ≤
      (2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u) * cfg.mp g j :=
    integral_mul_le_of_support (cfg.integrable_D_of_basic hb j) (cfg.D_nonneg g j)
      (hu_cont.pow 2).measurable hbd hinner
  have hMu := cfg.apMeanSq_nonneg j u
  have hAF := mul_nonneg hA hF0
  have h2 : 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) * cfg.mp g j ≤
      6 * A * cfg.resWeight g f j := by
    have : 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) ≤ 6 * A * cfg.resWeight g f j := by
      nlinarith
    have h0 : 0 ≤ 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) := by positivity
    nlinarith
  have e : (2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) + 4 * Φ * cfg.apMeanSq j u) *
      cfg.mp g j = 2 * (A * cfg.resWeight g f j) * (1 + 2 * Φ) * cfg.mp g j +
        4 * cfg.mp g j * Φ * cfg.apMeanSq j u := by ring
  linarith

end Sites

/-! ### The sum -/

open Classical in
/-- **(res) at a fixed `γ`**, from (osc), (hom), the bound on the active sites and `ResSmall`. -/
theorem res_of_small {c β ν c₀ CZ Co Ch Ca cL : ℝ} {m : ℕ}
    (hS : ResSmall c β c₀ CZ Co Ch Ca cL m g) (hc : 0 < c) (hβ : 0 < β) (hν : ν ≤ 1 / 2)
    (hCZ : 0 < CZ) (hCo : 0 < Co) (hCh : 0 < Ch) (hL1 : 1 ≤ L1 g)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) (n : ℤ) {k : ℝ}
    (hk1 : bandMom g n * Real.exp (-Scales.d₀' g) ≤ k) {f : Plane → ℝ} (hf : MemLp f 2)
    (hO : ∀ j, g * cfg.t j ≤ k → ∀ y ∈ cfg.Vd j,
      cfg.resFieldIn g k f j y ^ 2 ≤
        Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j)
    (hH : ∀ j, ∀ b : ℝ, 0 ≤ b → b ≤ 2 * Scales.K g → ∀ y : Plane,
      cfg.t j * dist y (cfg.x j) ≤ b →
        (cfg.resField g k f y - cfg.resFieldIn g k f j y) ^ 2 ≤
          Ch * cfg.aper j * (1 + k / cfg.t j * cfg.aper j) *
            Real.exp (-(2 * (k / cfg.t j) * (cfg.aper j - b - 1))) *
            cfg.apMeanSq j (fun w => cfg.resField g k f w - cfg.resFieldIn g k f j w))
    (hA : ∑ j ∈ cfg.active g (bandMom g n),
        ∫ y, (cfg.resField g k f y - ∫ y', cfg.resField g k f y' ∂siteMeasure (cfg.Y g j)) ^ 2
          ∂siteMeasure (cfg.Y g j) ≤
      Ca * (Real.exp (-(2 * β / g)) + Real.exp (-(1 / (2 * g)))) *
        (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2)) :
    (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
        ∫ y, cfg.resField g k f y ^ 2 ∂siteMeasure (cfg.Y g j)) +
      (∑ j ∈ cfg.active g (bandMom g n),
        ∫ y, (cfg.resField g k f y - ∫ y', cfg.resField g k f y' ∂siteMeasure (cfg.Y g j)) ^ 2
          ∂siteMeasure (cfg.Y g j)) +
      ∫ y, cfg.innerMid g n y * cfg.resField g k f y ^ 2 ≤
    g ^ m * ((∫ y, cfg.θ g c₀ y * f y ^ 2) +
      (∫ y, (∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
          cfg.Zj g CZ j y) * cfg.resField g k f y ^ 2) +
      Scales.τ g * srcInner k (cfg.resSrc g f) (cfg.resSrc g f)) := by
  have hg := hS.pos
  have hg1 := hS.le_one
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hk : 0 < k := (mul_pos hκ (Real.exp_pos _)).trans_le hk1
  have hK1 := hS.one_le_K
  have hK0 : 0 < Scales.K g := by linarith
  have hδ : 0 < Scales.δ c₀ g := Real.exp_pos _
  have hτ : 0 < Scales.τ g := Real.exp_pos _
  have hT0 : 0 ≤ Scales.T₀ g := by unfold Scales.T₀; positivity
  have hA0 : 0 ≤ Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g) := by positivity
  have hη0 : 0 ≤ 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) := by positivity
  have hu_cont := cfg.continuous_resField hb hk hf
  obtain ⟨M₀, hM₀⟩ := cfg.exists_abs_resField_le hb hk hf
  have hbd : ∀ y, ‖cfg.resField g k f y ^ 2‖ ≤ M₀ ^ 2 := fun y => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ y) 2
  have hu2 : Integrable fun y => cfg.resField g k f y ^ 2 :=
    cfg.integrable_resField_sq hb hg hk hf
  have hE := cfg.sq_mul_integral_resField_le hb hg hk hf
  have hI0 : 0 ≤ ∫ y, cfg.resField g k f y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hkI : 0 ≤ k ^ 2 * ∫ y, cfg.resField g k f y ^ 2 := by positivity
  have hF0 : ∀ j, 0 ≤ cfg.resWeight g f j := fun j =>
    setIntegral_nonneg (cfg.measurableSet_Vd' j) fun y _ =>
      mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
  have hzz0 : ∀ j, 0 ≤ cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j :=
    cfg.zw_nonneg hCZ.le _ _
  -- the slow sites
  have h1 : (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
        ∫ y, cfg.resField g k f y ^ 2 ∂siteMeasure (cfg.Y g j)) ≤
      6 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) *
          (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
            cfg.resWeight g f j) +
        g ^ m / 8 * (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
          cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) +
        8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
          (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
            cfg.apMeanSq j (cfg.resField g k f)) +
        ∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
          (∫ y, cfg.tail g j y * cfg.resField g k f y ^ 2) / mass (cfg.Y g j) := by
    refine (Finset.sum_le_sum fun j hj => cfg.slow_site_le hS hβ hν hCZ hCh hb hh hκ hk1 hf
      hA0 (Finset.mem_filter.1 hj).2 (hO j)
      (fun y hy => hH j 1 zero_le_one (by linarith) y hy)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    ring
  -- the inner part
  have hDint : ∀ j, Integrable fun y => cfg.D g j y * cfg.resField g k f y ^ 2 := fun j =>
    (cfg.integrable_D_of_basic hb j).mul_bdd (hu_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hinnerEq : ∫ y, cfg.innerMid g n y * cfg.resField g k f y ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
        ∫ y, cfg.D g j y * cfg.resField g k f y ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => hDint j]
    congr 1
    funext y
    simp only [innerMid, Finset.sum_mul]
  have h3 : ∫ y, cfg.innerMid g n y * cfg.resField g k f y ^ 2 ≤
      6 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) *
          (∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
            cfg.resWeight g f j) +
        g ^ m / 8 *
          (∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
            cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) +
        8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
          (∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
            cfg.apMeanSq j (cfg.resField g k f)) := by
    rw [hinnerEq]
    refine (Finset.sum_le_sum fun j hj => cfg.inner_site_le hS hCZ hCh hL1 hb hh hκ hk1 hf
      hA0 (Finset.mem_filter.1 hj).2 (hO j)
      (fun y hy => hH j (2 * Scales.K g) (by positivity) le_rfl y hy)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    ring
  -- the weights `F_j`
  have hFs : (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
      cfg.resWeight g f j) ≤ ∑ j, cfg.resWeight g f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hF0 j
  have hFD : (∑ j ∈ Finset.univ.filter
      (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g), cfg.resWeight g f j) ≤
      ∑ j, cfg.resWeight g f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hF0 j
  have hFΘ := cfg.sum_resWeight_le hg hg1 hb hh hf
  have hΘ0 : 0 ≤ ∫ y, cfg.θ g c₀ y * f y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (cfg.θ_nonneg c₀ y) (sq_nonneg _)
  have hFc : 12 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) *
      Scales.δ c₀ g ^ (-(1 / 8 : ℝ)) ≤ g ^ m := hS.F
  have hX1 : 6 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) *
        (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
          cfg.resWeight g f j) +
      6 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)) *
        (∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
          cfg.resWeight g f j) ≤ g ^ m * ∫ y, cfg.θ g c₀ y * f y ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_left (add_le_add hFs hFD) (by positivity :
      (0 : ℝ) ≤ 6 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)))
    have e2 := mul_le_mul_of_nonneg_left hFΘ (by positivity :
      (0 : ℝ) ≤ 12 * (Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g)))
    have e3 := mul_le_mul_of_nonneg_right hFc hΘ0
    nlinarith
  -- the `Z`-weights
  have hzs : (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
      cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) ≤
      ∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hzz0 j
  have hzD : (∑ j ∈ Finset.univ.filter
      (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
        cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) ≤
      ∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hzz0 j
  have hzsum := cfg.sum_zw (g := g) CZ (bandMom g n) hu_cont hM₀
  have hZ0 : 0 ≤ ∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j :=
    Finset.sum_nonneg fun j _ => hzz0 j
  -- the means `[u]_j²`
  have hPs := cfg.sum_apMeanSq_le hg hb hc hh
    (Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j)) (lam₀ := k)
    (fun j hj => (cfg.slow_momentum hS hb hh hκ hk1 (Finset.mem_filter.1 hj).2).1) hu2
  have hPD := cfg.sum_apMeanSq_le hg hb hc hh
    (Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g))
    (lam₀ := 200 * Scales.K g * k)
    (fun j hj => cfg.inner_momentum hS hb hh hκ hk1 (Finset.mem_filter.1 hj).2) hu2
  have hbad := hS.bad
  have hX3 : 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
        (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
          cfg.apMeanSq j (cfg.resField g k f)) +
      8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
        (∑ j ∈ Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g),
          cfg.apMeanSq j (cfg.resField g k f)) ≤
      g ^ m * Scales.τ g / 8 * (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) := by
    have e1 := mul_le_mul_of_nonneg_left (add_le_add hPs hPD) hη0
    have e2 := mul_le_mul_of_nonneg_right hbad hkI
    have e3 : 8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
        (4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
          (1 / (Real.pi * (c * Scales.J g) ^ 2)) * k ^ 2 * (∫ y, cfg.resField g k f y ^ 2) +
        4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
          (1 / (Real.pi * (c * Scales.J g) ^ 2)) * (200 * Scales.K g * k) ^ 2 *
            (∫ y, cfg.resField g k f y ^ 2)) =
        8 * Ch * Scales.T₀ g * Real.exp (-(Scales.T₀ g / 2)) *
          (4 / 3 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 *
            (1 / (Real.pi * (c * Scales.J g) ^ 2))) * (1 + (200 * Scales.K g) ^ 2) *
          (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) := by ring
    linarith
  -- the tails
  have htails := cfg.sum_integral_tail_mul_le hg hν hb hh
    (Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j)) (lam₀ := k)
    (fun j hj => (cfg.slow_momentum hS hb hh hκ hk1 (Finset.mem_filter.1 hj).2).1)
    (fun y => sq_nonneg (cfg.resField g k f y)) hu2
  have hX4 : (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
      (∫ y, cfg.tail g j y * cfg.resField g k f y ^ 2) / mass (cfg.Y g j)) ≤
      g ^ m * Scales.τ g / 8 * (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) := by
    have e2 := mul_le_mul_of_nonneg_right hS.tail hkI
    have e3 : Real.exp (-(1 / g)) / (2 * Real.pi * g) * packExpC (Scales.K g) (10 ^ 5) * k ^ 2 *
        ∫ y, cfg.resField g k f y ^ 2 = Real.exp (-(1 / g)) / (2 * Real.pi * g) *
          packExpC (Scales.K g) (10 ^ 5) * (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) := by ring
    linarith
  -- the active sites
  have hX5 : Ca * (Real.exp (-(2 * β / g)) + Real.exp (-(1 / (2 * g)))) *
      (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) ≤
      g ^ m * Scales.τ g / 8 * (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) :=
    mul_le_mul_of_nonneg_right hS.act hkI
  have hX6 : g ^ m * Scales.τ g / 8 * (k ^ 2 * ∫ y, cfg.resField g k f y ^ 2) ≤
      g ^ m * Scales.τ g / 8 * srcInner k (cfg.resSrc g f) (cfg.resSrc g f) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have hEn : 0 ≤ srcInner k (cfg.resSrc g f) (cfg.resSrc g f) := hkI.trans hE
  have hgm : 0 ≤ g ^ m := by positivity
  have hZm := mul_nonneg hgm hZ0
  have hτE := mul_nonneg (mul_nonneg hgm hτ.le) hEn
  rw [← hzsum]
  have e1 : g ^ m * ((∫ y, cfg.θ g c₀ y * f y ^ 2) +
      (∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) +
      Scales.τ g * srcInner k (cfg.resSrc g f) (cfg.resSrc g f)) =
      g ^ m * (∫ y, cfg.θ g c₀ y * f y ^ 2) +
        g ^ m * (∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) +
        g ^ m * Scales.τ g * srcInner k (cfg.resSrc g f) (cfg.resSrc g f) := by ring
  have e2 : g ^ m * Scales.τ g / 8 * srcInner k (cfg.resSrc g f) (cfg.resSrc g f) =
      1 / 8 * (g ^ m * Scales.τ g * srcInner k (cfg.resSrc g f) (cfg.resSrc g f)) := by ring
  have e3 : g ^ m / 8 * (∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j) =
      1 / 8 * (g ^ m * (∑ j, cfg.zw g CZ (bandMom g n) (cfg.resField g k f) j)) := by ring
  have hz1 := mul_le_mul_of_nonneg_left hzs (by positivity : (0 : ℝ) ≤ g ^ m / 8)
  have hz2 := mul_le_mul_of_nonneg_left hzD (by positivity : (0 : ℝ) ≤ g ^ m / 8)
  rw [e1]
  linarith

end Config

open Classical in
/-- **(res)** (paper, lines 1491–1506). -/
theorem res_explicit : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → ν ≤ 1 / 2 → 0 < c₀ → 0 < CZ →
    ∀ m : ℕ, ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (n : ℤ) (k : ℝ), bandMom g n * Real.exp (-Scales.d₀' g) ≤ k →
        k ≤ bandMom g n * Real.exp (Scales.d₀' g) → ∀ f : Plane → ℝ, MemLp f 2 →
          (∑ j ∈ Finset.univ.filter (fun j => cfg.IsSlow g (bandMom g n) j),
              ∫ y, cfg.resField g k f y ^ 2 ∂siteMeasure (cfg.Y g j)) +
            (∑ j ∈ cfg.active g (bandMom g n),
              ∫ y, (cfg.resField g k f y - ∫ y', cfg.resField g k f y' ∂siteMeasure (cfg.Y g j)) ^ 2
                ∂siteMeasure (cfg.Y g j)) +
            ∫ y, cfg.innerMid g n y * cfg.resField g k f y ^ 2 ≤
          g ^ m * ((∫ y, cfg.θ g c₀ y * f y ^ 2) +
            (∫ y, (∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
                cfg.Zj g CZ j y) * cfg.resField g k f y ^ 2) +
            Scales.τ g * srcInner k (cfg.resSrc g f) (cfg.resSrc g f)) := by
  intro c β ν c₀ CZ hc hβ hν hc₀ hCZ m
  obtain ⟨Co, hCo, hosc⟩ := Config.osc_explicit
  obtain ⟨Ca, hCa, hact⟩ := Config.active_explicit
  obtain ⟨cL, CL, hcL, -, hL1⟩ := LTFixedRank.L1_bounds
  have hCh : (0 : ℝ) < 2 * Real.pi ^ 2 * Real.exp 1 := by positivity
  filter_upwards [hosc c β ν c₀ hc₀, Config.hom_explicit c β ν c₀ hc,
    hact c β ν c₀ hc hβ hν,
    resSmall_eventually (c := c) (β := β) (c₀ := c₀) (CZ := CZ) (Co := Co)
      (Ch := 2 * Real.pi ^ 2 * Real.exp 1) (Ca := Ca) (cL := cL) m hc hβ hc₀ hCZ hCo hCh hCa
      hcL] with g hO hH hA hS
  intro ι _ cfg hb hh n k hk1 hk2 f hf
  have hg := hS.pos
  have hk : 0 < k := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hk1
  have hL1g : 1 ≤ L1 g := by
    have h := (hL1 g hg hS.le_one).1
    have : 1 ≤ cL / g := by rw [le_div_iff₀ hg]; linarith [hS.gL]
    linarith
  exact cfg.res_of_small hS hc hβ hν hCZ hCo hCh hL1g hb hh n hk1 hf
    (fun j => (hO ι cfg hb hh j k hk f hf).2)
    (fun j => hH ι cfg hb hh j k hk f hf)
    (hA ι cfg hb hh (bandMom g n) k (Real.exp_pos _) hk1 hk2 f hf)

end LTSmallExp.Comparison
