import LTSmallExp.Disks.RigidCore

/-!
# A heavy microscopic disk is a well (paper, lines 405–431)

Let `X ≥ 0` be supported in `B(y, g²)` with `G₁ X(y) ≥ 1 - δ` and `𝒫(X) ≤ 1 + δ`. Translate `y`
to `0` and put `ν = X dx/(4πg)`, `S_z = 2g log₊(1/|x - z|)`, `S = S_0`. Then `∫ S dν ≥ 1 - o(1)`
and, by Hölder and the rates of `L₁` and `‖G₁‖_Q`, `∫ e^{(1-2g) max(S, S_z) - 1} dν ≤ 1 + o(1)`
uniformly in `z`. Since `e^{max(a,b) - 1} - a ≥ c((a - 1)² + (b - 1)₊²)` for `a, b ≥ 0`:
`ν(ℝ²) = 1 + o(1)` and `∫ ((S - 1)² + (S_z - 1)₊²) dν = o(1)`. Hence the disk of radius
`e^{-.48/g}` has price `1 - o(1)`, and for `ρ₀ = e^{-1/(2g)}`,

    (var)   sup_z ∫ (g log(|x - z| / max(ρ₀, |z|)))² dν = o(1).

On every restriction retaining `B(0, e^{-.48/g})`, subtracting `G_k(ρ₀) |√X⟩⟨√X|` leaves
Hilbert–Schmidt norm `o(1)` uniformly in `k` (`|K₀(u) - K₀(v)| ≤ |log u - log v|`): the neutral
norms are `o(1)`, and `‖B(e^{-a/g})‖ = 1 + 2a + o(1)`, which gives `g |log p| = o(1)`.
Plan: `docs/blueprint/disks.md`, Section 4.4.

The quantitative steps are in `LTSmallExp.Disks.RigidOp` (Hilbert–Schmidt bounds),
`LTSmallExp.Disks.RigidIneq` (elementary inequalities), `LTSmallExp.Disks.RigidMoments`
(exponential moment and concentration at scale `t`) and `LTSmallExp.Disks.RigidCore` (cores).
Here they are collected. Let `C ≥ 0` with `∫ C = 4πg(1 + O(ε))` and suppose that for every
`k > 0` the operator `B_C(k) - (2π)⁻¹ K₀(k ρ₀) |√C⟩⟨√C|` has Hilbert–Schmidt norm `≤ H`. Since
`log(1/z) - 1 ≤ K₀(z) ≤ log(1 + 2/z)`,

    ‖B_C(e^{-a/g})‖ ≥ (1 + 2a - 2g)(1 - ε) - H > 1   if 2g + 3ε/2 + H < 2a,
    ‖B_C(e^{a/g})‖ ≤ (1 - 2a + 4g)(1 + ε) + H < 1    if 4g + 2ε + H < 2a,

so `e^{-a/g} < p(C) < e^{a/g}`. At scale `t` the core `C = X 1_{B(y, e^{-b/g})}` has
`ε = 1100 √t` and `H ≤ 368 √t`, and the choice `√t ≤ a/2000`, `a = min(ν, 1/4)`,
`4000006 t ≤ ν` gives all the properties of a well.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel besselK0 normG1)

/-- The Hilbert–Schmidt error at scale `t`: `(2π)⁻¹ √(540000 π² t) ≤ 368 √t`. -/
theorem hsError_le {t : ℝ} (ht : 0 ≤ t) :
    (2 * Real.pi)⁻¹ * Real.sqrt (max (540000 * Real.pi ^ 2 * t) 0) ≤ 368 * Real.sqrt t := by
  have hpi := Real.pi_pos
  have hsq : Real.sqrt (540000 * Real.pi ^ 2 * t) ≤ 736 * Real.pi * Real.sqrt t := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (736 * Real.pi * Real.sqrt t) ^ 2 = 541696 * Real.pi ^ 2 * t := by
      rw [mul_pow, Real.sq_sqrt ht]; ring
    rw [e]
    linarith [mul_nonneg (sq_nonneg Real.pi) ht]
  rw [max_eq_left (by positivity)]
  calc (2 * Real.pi)⁻¹ * Real.sqrt (540000 * Real.pi ^ 2 * t)
      ≤ (2 * Real.pi)⁻¹ * (736 * Real.pi * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 368 * Real.sqrt t := by field_simp; ring

section Pole

variable {g a ε H : ℝ} {C : Plane → ℝ}

/-- **Lower bound for the pole.** If `B_C(k) - (2π)⁻¹ K₀(k ρ₀) |√C⟩⟨√C|` has Hilbert–Schmidt
norm `≤ H` for every `k > 0`, `∫ C ≥ 4πg(1 - ε)` and `2g + 3ε/2 + H < 2a ≤ 1/2`, then
`e^{-a/g} < p(C)`. -/
theorem exp_neg_lt_pole (hg : 0 < g) (hCp : IsPot g C) (hCi : Integrable C)
    (hadm : Admissible g C) (hH0 : 0 ≤ H)
    (hHS : ∀ k, 0 < k → ∫⁻ x, ∫⁻ x', ENNReal.ofReal (C x * C x' *
      (freeKernel k (x - x') - (2 * Real.pi)⁻¹ * besselK0 (k * rho0 g)) ^ 2) ≤
      ENNReal.ofReal (H ^ 2))
    (hm : 4 * Real.pi * g * (1 - ε) ≤ mass C) (hε0 : 0 ≤ ε) (ha4 : a ≤ 1 / 4)
    (hkey : 2 * g + 3 / 2 * ε + H < 2 * a) : Real.exp (-a / g) < pole C := by
  have hpi := Real.pi_pos
  have hk := Real.exp_pos (-a / g)
  rw [lt_pole_iff hg hadm hk]
  have hle := le_norm_bsMul_of_hs hg hCp hCi hk hH0 (hHS _ hk)
  have hz : Real.log (Real.exp (-a / g) * rho0 g)⁻¹ = (a + 1 / 2) / g := by
    rw [Real.log_inv, rho0, ← Real.exp_add, Real.log_exp]; field_simp; ring
  have hK := LTFixedRank.log_inv_sub_one_le_besselK0 (mul_pos hk (rho0_pos g))
  rw [hz] at hK
  have hK0 : 0 ≤ (a + 1 / 2) / g - 1 := by
    rw [sub_nonneg, le_div_iff₀ hg]; linarith
  have hc : (2 * Real.pi)⁻¹ * ((a + 1 / 2) / g - 1) ≤
      (2 * Real.pi)⁻¹ * besselK0 (Real.exp (-a / g) * rho0 g) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hprod := mul_le_mul hc hm (mul_nonneg (by positivity) (by linarith))
    (mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _))
  have e : (2 * Real.pi)⁻¹ * ((a + 1 / 2) / g - 1) * (4 * Real.pi * g * (1 - ε)) =
      (1 + 2 * a - 2 * g) * (1 - ε) := by field_simp; ring
  rw [e] at hprod
  have h1 : (1 + 2 * a - 2 * g) * ε ≤ 3 / 2 * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε0
  linarith

/-- **Upper bound for the pole.** If `B_C(k) - (2π)⁻¹ K₀(k ρ₀) |√C⟩⟨√C|` has Hilbert–Schmidt
norm `≤ H` for every `k > 0`, `∫ C ≤ 4πg(1 + ε)` and `4g + 2ε + H < 2a ≤ 1/2`, then
`p(C) < e^{a/g}`. -/
theorem pole_lt_exp (hg : 0 < g) (hCp : IsPot g C) (hCi : Integrable C)
    (hadm : Admissible g C) (hH0 : 0 ≤ H)
    (hHS : ∀ k, 0 < k → ∫⁻ x, ∫⁻ x', ENNReal.ofReal (C x * C x' *
      (freeKernel k (x - x') - (2 * Real.pi)⁻¹ * besselK0 (k * rho0 g)) ^ 2) ≤
      ENNReal.ofReal (H ^ 2))
    (hm : mass C ≤ 4 * Real.pi * g * (1 + ε)) (hε0 : 0 ≤ ε) (ha4 : a ≤ 1 / 4)
    (hkey : 4 * g + 2 * ε + H < 2 * a) : pole C < Real.exp (a / g) := by
  have hpi := Real.pi_pos
  have hk := Real.exp_pos (a / g)
  rw [← not_le, le_pole_iff hg hadm hk, not_le]
  have hc0 : 0 ≤ (2 * Real.pi)⁻¹ * besselK0 (Real.exp (a / g) * rho0 g) :=
    mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _)
  have hle := norm_bsMul_le_of_hs hg hCp hCi hk hc0 hH0 (hHS _ hk)
  set z := Real.exp (a / g) * rho0 g with hzdef
  have hz0 : 0 < z := mul_pos hk (rho0_pos g)
  have hlogz : Real.log z = (a - 1 / 2) / g := by
    rw [hzdef, rho0, ← Real.exp_add, Real.log_exp]; field_simp; ring
  have hz1 : z ≤ 1 := by
    rw [hzdef, rho0, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have e : a / g + -1 / (2 * g) = (a - 1 / 2) / g := by field_simp; ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  have hK := LTFixedRank.besselK0_le_log hz0
  have h3 : 1 + 2 / z ≤ 3 / z := by
    rw [le_div_iff₀ hz0, add_mul, one_mul, div_mul_cancel₀ 2 hz0.ne']
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hK' : besselK0 z ≤ 2 + (1 / 2 - a) / g := by
    have h4 : Real.log (1 + 2 / z) ≤ Real.log (3 / z) :=
      Real.log_le_log (by positivity) h3
    rw [Real.log_div (by norm_num) hz0.ne', hlogz] at h4
    have e : -((a - 1 / 2) / g) = (1 / 2 - a) / g := by ring
    linarith
  have hc : (2 * Real.pi)⁻¹ * besselK0 z ≤ (2 * Real.pi)⁻¹ * (2 + (1 / 2 - a) / g) :=
    mul_le_mul_of_nonneg_left hK' (by positivity)
  have hU0 : 0 ≤ (2 * Real.pi)⁻¹ * (2 + (1 / 2 - a) / g) := by
    have : 0 ≤ (1 / 2 - a) / g := div_nonneg (by linarith) hg.le
    positivity
  have hprod := mul_le_mul hc hm (mass_nonneg hCp.nonneg) hU0
  have e : (2 * Real.pi)⁻¹ * (2 + (1 / 2 - a) / g) * (4 * Real.pi * g * (1 + ε)) =
      (1 - 2 * a + 4 * g) * (1 + ε) := by field_simp; ring
  rw [e] at hprod
  have h1 : (1 - 2 * a + 4 * g) * ε ≤ 2 * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε0
  linarith

end Pole

namespace RigidHyp

variable {g t δ : ℝ} {X : Plane → ℝ} {y : Plane}

/-- The conclusions of the rigidity lemma at scale `t`: if `√t ≤ a/2000` with
`0 < a ≤ min(ν, 1/4)` and `4000006 t ≤ ν`, then `X` is a well at `y`. -/
theorem isWell (h : RigidHyp g t δ X y)
    (hN : 4 * Real.pi * Real.exp 1 * g * normG1 (LTFixedRank.Exps.Q g) ≤ 1 + t)
    {b ν a : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 4) (ha0 : 0 < a) (haν : a ≤ ν) (ha4 : a ≤ 1 / 4)
    (hsa : Real.sqrt t ≤ a / 2000) (htν : 4000006 * t ≤ ν) : IsWell g ν b X y := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have ht0 := h.t_pos
  have ht1 := h.t_le
  have hgt := h.g_le
  have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hgs : g ≤ Real.sqrt t / 100 := by
    have hs1 : Real.sqrt t ≤ 1 / 100 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have : (1 / 100 : ℝ) ^ 2 = 1 / 10000 := by norm_num
      linarith
    have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have : Real.sqrt t * Real.sqrt t ≤ Real.sqrt t * (1 / 100) :=
      mul_le_mul_of_nonneg_left hs1 hs0
    linarith
  have hCp := isPot_core h.pot y (coreRad b g)
  have hCi := h.integrable_core (coreRad b g)
  have hC0 := core_nonneg h.pot.nonneg y (coreRad b g)
  have hvar := h.var_core (coreRad b g)
  have hinner := h.price_inner hN
  have hmass := h.core_mass hb hb4
  set C := core X y (coreRad b g) with hC
  set H := (2 * Real.pi)⁻¹ * Real.sqrt (max (540000 * Real.pi ^ 2 * t) 0) with hH
  have hH0 : 0 ≤ H := by positivity
  have hHs : H ≤ 368 * Real.sqrt t := hsError_le ht0.le
  have hHS : ∀ k, 0 < k → ∫⁻ x, ∫⁻ x', ENNReal.ofReal (C x * C x' *
      (freeKernel k (x - x') - (2 * Real.pi)⁻¹ * besselK0 (k * rho0 g)) ^ 2) ≤
      ENNReal.ofReal (H ^ 2) :=
    fun k hk => hs_le_logSq hC0 hk (rho0_pos g) hvar
  rw [abs_le] at hmass
  have hm1 : 4 * Real.pi * g * (1 - 1100 * Real.sqrt t) ≤ mass C := by linarith [hmass.1]
  have hm2 : mass C ≤ 4 * Real.pi * g * (1 + 1100 * Real.sqrt t) := by linarith [hmass.2]
  have hmpos : 0 < mass C := by
    have : 0 < 4 * Real.pi * g * (1 - 1100 * Real.sqrt t) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have hadm : Admissible g C := by
    refine hCp.admissible fun h0 => ?_
    have : mass C = 0 := by
      rw [mass, integral_congr_ae h0]
      simp
    linarith
  have hlow := exp_neg_lt_pole hg hCp hCi hadm hH0 hHS hm1 (by positivity) ha4 (by linarith)
  have hup := pole_lt_exp hg hCp hCi hadm hH0 hHS hm2 (by positivity) ha4 (by linarith)
  have hf1 : 1 - ν ≤ price g (core X y (innerRad g)) := by linarith
  have hf2 : |mass C - 4 * Real.pi * g| ≤ ν * (4 * Real.pi * g) := by
    have h5 : 4 * Real.pi * g * (1100 * Real.sqrt t) ≤ ν * (4 * Real.pi * g) := by
      calc 4 * Real.pi * g * (1100 * Real.sqrt t) ≤ 4 * Real.pi * g * ν :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ν * (4 * Real.pi * g) := mul_comm _ _
    rw [abs_le]
    constructor <;> linarith [hmass.1, hmass.2]
  have hf3 : ∀ k : ℝ, 0 < k → neutralNorm C k ≤ ν := by
    intro k hk
    have := neutralNorm_le_of_hs hg hCp hCi hk hH0 (hHS k hk)
    linarith
  have hp0 : 0 < pole C := (Real.exp_pos _).trans hlow
  have hf5 : g * |Real.log (pole C)| ≤ ν := by
    have hl1 : -a / g < Real.log (pole C) := by
      have := Real.log_lt_log (Real.exp_pos _) hlow
      rwa [Real.log_exp] at this
    have hl2 : Real.log (pole C) < a / g := by
      have := Real.log_lt_log hp0 hup
      rwa [Real.log_exp] at this
    have habs : |Real.log (pole C)| ≤ a / g := by
      rw [abs_le]
      constructor
      · have e : -(a / g) = -a / g := by ring
        linarith
      · exact hl2.le
    calc g * |Real.log (pole C)| ≤ g * (a / g) := mul_le_mul_of_nonneg_left habs hg.le
      _ = a := by field_simp
      _ ≤ ν := haν
  exact ⟨hf1, hf2, hf3, hp0, hf5⟩

end RigidHyp

/-- **A heavy microscopic disk is a well** (paper, lines 405–431). -/
theorem rigid : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b ≤ b₁ → ∀ ν : ℝ, 0 < ν →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ g in 𝓝[>] 0, ∀ (X : Plane → ℝ) (y : Plane), IsPot g X →
      Function.support X ⊆ ball y (g ^ 2) →
      1 - δ ≤ ∫ z, freeKernel 1 (y - z) * X z → price g X ≤ 1 + δ → IsWell g ν b X y := by
  refine ⟨1 / 4, by norm_num, fun b hb hb4 ν hν => ?_⟩
  set a := min ν (1 / 4) with ha
  have ha0 : 0 < a := lt_min hν (by norm_num)
  set t := min (1 / 10000) (min ((a / 2000) ^ 2) (ν / 10 ^ 7)) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ 1 / 10000 := min_le_left _ _
  have hta : t ≤ (a / 2000) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 10 ^ 7 := (min_le_right _ _).trans (min_le_right _ _)
  have hsa : Real.sqrt t ≤ a / 2000 := by
    calc Real.sqrt t ≤ Real.sqrt ((a / 2000) ^ 2) := Real.sqrt_le_sqrt hta
      _ = a / 2000 := Real.sqrt_sq (by positivity)
  refine ⟨t, ht0, ?_⟩
  filter_upwards [eventually_rigid ht0] with g hgc X y hX hsupp hG hP
  obtain ⟨hg, hgt, hE, hL, hN⟩ := hgc
  have hg1 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le (by linarith)
  have H : RigidHyp g t t X y :=
    ⟨hg, hgt, ht1, hX, hsupp.trans (ball_subset_ball hg1), le_rfl, hG, hP, hE, hL⟩
  exact H.isWell hN hb hb4 ha0 (min_le_left _ _) (min_le_right _ _) hsa (by linarith)

end LTSmallExp.Disks
