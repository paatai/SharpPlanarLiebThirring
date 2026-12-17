import LTSmallExp.Local.Separation.PenVec
import LTSmallExp.Local.Separation.ChargeForm
import LTSmallExp.Local.Separation.LogCoord
import LTSmallExp.Local.Separation.Degenerate
import LTSmallExp.Local.Separation.Oscillation

/-!
# The cost of the rank-one penalty (paper, lines 897–937)

For a configuration with cluster bounds let `J` be the sites of the closed disk of radius `r₀`
about `c`, `κ = ε/r₀`, `B = M_J(κ/2) ⪰ 0` (`kappa_psd`), `a = B_cc > 0` and `b = B e_c / √a`
(`penVec`, extended by zero off `J`), so that `bbᵗ ⪯ B` and `‖b‖² ≤ tr B` (`PenVec.lean`). Let
`w = Σ_J b_l w_l` (`w_l` the charge vectors), `f(t) = 2g ⟨w, (B_Z(√t) - 1)⁻¹ w⟩` (`resForm`) and
`δ = T'^{-2}`. The capped cost below `k₀ = e^{-25T}` of the penalty `(1 - δ) bbᵗ` is at most
`e^{-3} + O(g T'^{-36})`, in particular at most `1/10` (`penCost_le`):

* the penalty is the rank-one operator `2g(1 - δ) ⟨w, ·⟩ w`, so the integrand of the cost lies in
  `[0, 1]`, and it vanishes where `B_Z(k) - 1` is invertible with `(1 - δ) f(k²) < 1`
  (`ChargeForm.lean`); below `k₁ = e^{-3/(2g)}` the cost is at most `k₁^r = e^{-3}`
  (`dkr_le_of_vanish`);
* in the coordinate `v = log k²` (`d(k^r) = g e^{gv} dv`) the set where `f < 0` on
  `(-3/g, log(κ/4)²)` lies in `{ξ ≤ |J| - 1}` (the sign of the Schur complement), whose measure is
  `O(T'^{-40})` by (lost) and the cluster bound on `tr(B_ε)₋` (`volume_le_of_dkr_sub_le`);
* a reference point `y ∈ (log(κ/8)², log(κ/4)²)` with `0 < f(e^y) < 1` exists: `ξ_b = |J|` off a
  small set by (realref), since `M_J(k) - bbᵗ ≻ 0` for `k < κ/2`; then the Schur form on the
  charges is positive semidefinite, nondegenerate off countably many momenta
  (`Degenerate.lean`), and `ξ_b = |J|` forces `f < 1`;
* for `u < y` outside an exceptional set of measure `O(T'^{-36})`
  (`exists_log_resForm_exceptional` with `λ = δ/4`) `log f(e^u) ≤ log f(e^y) + 2λ + O(T'^{-40})
  < δ`, hence `(1 - δ) f(e^u) < (1 - δ) e^δ ≤ 1`.

`penCost_le_of_volume` is the analytic part, with the measures of the two exceptional sets as
hypotheses; `penCost_le` supplies them from (lost) and (realref).
-/

open MeasureTheory Metric Filter Topology Matrix Set
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)
open LTFixedRank.Exps (r)

/-- **The cost of the rank-one penalty, analytic part.** Let `w = Σ_l b_l w_l` with `b` supported
on `J`, `a ≤ v₀ ≤ 0` and `v₀ < y₁ < y₂`. Suppose the set of `v ∈ (a, y₂]` with
`ξ(e^{v/2}) ≤ |J| - 1` has measure at most `μ`, and the set of `v ∈ (y₁, y₂]` with
`ξ_b(e^{v/2}) ≤ |J| - 1` has measure at most `μ_b`. If `2λ + μ ≤ δ < 1` and
`C μ/λ² + μ_b < y₂ - y₁`, the cost of `(1 - δ) bbᵗ` below `e^{v₀/2}` is at most
`e^{ga} + g C μ/λ²`. -/
theorem penCost_le_of_volume : ∃ CH : ℝ, 0 < CH ∧ ∀ {g : ℝ}, 0 < g → ∀ {Z : Plane → ℝ},
    Admissible g Z → ∀ (n : ℕ) (b : ℝ) {m : ℕ} (x : Fin m → Plane) (J : Finset (Fin m))
    (bv : Fin m → ℝ), (∀ l, bv l ≠ 0 → l ∈ J) →
    ∀ δ lam μ μb a v₀ y₁ y₂ : ℝ, δ < 1 → 0 < lam → 0 ≤ μ → 0 ≤ μb → 2 * lam + μ ≤ δ →
      a ≤ v₀ → v₀ ≤ 0 → v₀ < y₁ → y₁ < y₂ →
      volume {v | v ∈ Ioc a y₂ ∧ dropPen g b Z x J 0 (Real.exp (v / 2)) ≤ J.card - 1} ≤
        ENNReal.ofReal μ →
      volume {v | v ∈ Ioc y₁ y₂ ∧
        dropPen g b Z x J (vecMulVec bv bv) (Real.exp (v / 2)) ≤ J.card - 1} ≤
        ENNReal.ofReal μb →
      CH * μ / lam ^ 2 + μb < y₂ - y₁ →
      penCost g n b Z x ((1 - δ) • vecMulVec bv bv) (Real.exp (v₀ / 2)) ≤
        Real.exp (g * a) + g * (CH * μ / lam ^ 2) := by
  obtain ⟨CH, hCH, hosc⟩ := exists_log_resForm_exceptional
  refine ⟨CH, hCH, fun {g} hg {Z} hZ n b m x J bv hbv δ lam μ μb a v₀ y₁ y₂ hδ1 hlam hμ hμb
    hlamμ hav hv₀ hvy hy hL hLb hcount => ?_⟩
  classical
  have hs : 0 < 1 - δ := by linarith
  have hc0 : 0 ≤ 2 * g * (1 - δ) := by positivity
  set W := ∑ l, bv l • chargeVec g b Z x l with hWdef
  set φ : ℝ → ℝ := fun k => ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
    ((min (n : ℕ∞) (posDim (bsMul Z k - rankOneOp (2 * g * (1 - δ)) W) ⊤)).toNat : ℝ) with hφ
  have hpen : penCost g n b Z x ((1 - δ) • vecMulVec bv bv) (Real.exp (v₀ / 2)) =
      dkr (2 * g) φ 0 (Real.exp (v₀ / 2)) := by
    unfold penCost
    rw [penalty_smul_vecMulVec]
    rfl
  rw [hpen]
  have hφ0 : ∀ k, 0 < k → 0 ≤ φ k := fun k hk => (cost_integrand_mem hg hZ n hc0 W hk).1
  have hφ1 : ∀ k, 0 < k → φ k ≤ 1 := fun k hk => (cost_integrand_mem hg hZ n hc0 W hk).2
  set Nc : Set ℝ := (fun v : ℝ => Real.exp (v / 2)) ⁻¹' {k | 0 < k ∧ ¬ IsUnit (bsMul Z k - 1)}
    with hNc
  have hNc_count : Nc.Countable := (countable_not_isUnit hg hZ).preimage injective_exp_half
  have hNc_zero : volume Nc = 0 := hNc_count.measure_zero _
  have hunit : ∀ v, v ∉ Nc → IsUnit (bsMul Z (Real.exp (v / 2)) - 1) := fun v hv => by
    by_contra h
    exact hv ⟨Real.exp_pos _, h⟩
  have hRHS : 0 ≤ CH * μ / lam ^ 2 := by positivity
  by_cases hW : W = 0
  · have h := dkr_le_of_vanish hg hφ0 hφ1 hav hv₀ hNc_count.measurableSet
      (by rw [hNc_zero]; exact ENNReal.zero_ne_top) fun v _ hvN => by
        refine cost_integrand_eq_zero hg hZ n hc0 W (Real.exp_pos _) (hunit v hvN) ?_
        rw [hW, map_zero, inner_zero_left, mul_zero]
        exact one_pos
    rw [measureReal_def, hNc_zero, ENNReal.toReal_zero, mul_zero, add_zero] at h
    linarith [mul_nonneg hg.le hRHS]
  have hwZ : ∀ᵐ p, Z p = 0 → W p = 0 := sum_chargeVec_mem_vanishOn g b Z x bv
  obtain ⟨S, hSm, hSvol, hS⟩ := hosc hg hZ hW hwZ a y₂ lam hlam
  have hnegμ : volume.real (negSet g Z W a y₂) ≤ μ := by
    have hsub : negSet g Z W a y₂ ⊆
        {v | v ∈ Ioc a y₂ ∧ dropPen g b Z x J 0 (Real.exp (v / 2)) ≤ J.card - 1} :=
      fun v hv => ⟨Ioo_subset_Ioc_self hv.1, dropPen_zero_le_of_resForm_neg hg hZ b x hbv hv.2⟩
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hL)
    rwa [ENNReal.toReal_ofReal hμ] at h1
  have hSvol' : volume S ≤ ENNReal.ofReal (CH * μ / lam ^ 2) :=
    hSvol.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  set D : Set ℝ := (fun v : ℝ => Real.exp (v / 2)) ⁻¹' {k | 0 < k ∧ ∃ u ∈ neutralOn g b Z x J,
    u ≠ 0 ∧ ∀ f ∈ neutralOn g b Z x J, ⟪bsMul Z k u - u, f⟫ = 0} with hD
  have hD_zero : volume D = 0 :=
    ((countable_degenerate hg hZ _).preimage injective_exp_half).measure_zero _
  set Lb := {v | v ∈ Ioc y₁ y₂ ∧
    dropPen g b Z x J (vecMulVec bv bv) (Real.exp (v / 2)) ≤ J.card - 1} with hLbdef
  obtain ⟨y, hyI, hyS, hyN, hyLb, hyD⟩ :
      ∃ y ∈ Ioo y₁ y₂, y ∉ S ∧ y ∉ Nc ∧ y ∉ Lb ∧ y ∉ D := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo y₁ y₂ ⊆ S ∪ Nc ∪ Lb ∪ D := fun y hy => by
      by_cases h1 : y ∈ S
      · exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : y ∈ Nc
      · exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : y ∈ Lb
      · exact Or.inl (Or.inr h3)
      exact Or.inr (hcon y hy h1 h2 h3)
    have h1 : volume (S ∪ Nc ∪ Lb ∪ D) ≤
        ENNReal.ofReal (CH * μ / lam ^ 2) + ENNReal.ofReal μb := by
      calc volume (S ∪ Nc ∪ Lb ∪ D) ≤ volume S + volume Nc + volume Lb + volume D := by
            refine (measure_union_le _ _).trans ?_
            gcongr
            refine (measure_union_le _ _).trans ?_
            gcongr
            exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (CH * μ / lam ^ 2) + 0 + ENNReal.ofReal μb + 0 := by
            rw [hNc_zero, hD_zero]
            gcongr
        _ = _ := by rw [add_zero, add_zero]
    have h2 := (measure_mono hsub).trans h1
    rw [Real.volume_Ioo, ← ENNReal.ofReal_add hRHS hμb,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  have hy0 : 0 < Real.exp (y / 2) := Real.exp_pos _
  have hXy := hunit y hyN
  have hξy : (J.card : ℝ) - 1 < dropPen g b Z x J (vecMulVec bv bv) (Real.exp (y / 2)) := by
    by_contra h
    push Not at h
    exact hyLb ⟨Ioo_subset_Ioc_self hyI, h⟩
  have hfy0 : 0 < resForm g Z W (Real.exp y) := by
    rw [resForm_exp]
    exact resForm_pos_of_drop hg hZ b x hbv hW hy0 hXy hξy fun h => hyD ⟨hy0, h⟩
  have hfy1 : resForm g Z W (Real.exp y) < 1 := by
    rw [resForm_exp]
    exact resForm_lt_one_of_drop hg hZ b x hbv hy0 hXy hξy
  have hlogy : Real.log (resForm g Z W (Real.exp y)) < 0 := Real.log_neg hfy0 hfy1
  have hkey : (1 - δ) * Real.exp δ ≤ 1 := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h2 : Real.exp (-δ) * Real.exp δ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos δ).le]
  have hvan : ∀ v ∈ Ioc a v₀, v ∉ S ∪ Nc → φ (Real.exp (v / 2)) = 0 := by
    intro v hv hvE
    have hvS : v ∉ S := fun h => hvE (Or.inl h)
    have hXv := hunit v fun h => hvE (Or.inr h)
    refine cost_integrand_eq_zero hg hZ n hc0 W (Real.exp_pos _) hXv ?_
    have e : 2 * g * (1 - δ) * ⟪W, Ring.inverse (bsMul Z (Real.exp (v / 2)) - 1) W⟫ =
        (1 - δ) * resForm g Z W (Real.exp v) := by
      rw [resForm_exp]
      ring
    rw [e]
    rcases le_or_gt (resForm g Z W (Real.exp v)) 0 with hle | hpos
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hle]
    · have hvy' : v < y := by linarith [hv.2, hyI.1]
      have hlog := hS v y hvS hyS hv.1 hvy' hyI.2 hXv hXy hpos hfy0
      have hlogv : Real.log (resForm g Z W (Real.exp v)) < δ := by linarith
      have hfv : resForm g Z W (Real.exp v) < Real.exp δ := by
        rw [← Real.exp_log hpos]
        exact Real.exp_lt_exp.2 hlogv
      calc (1 - δ) * resForm g Z W (Real.exp v) < (1 - δ) * Real.exp δ :=
            mul_lt_mul_of_pos_left hfv hs
        _ ≤ 1 := hkey
  have hE1 : volume (S ∪ Nc) ≤ ENNReal.ofReal (CH * μ / lam ^ 2) := by
    refine (measure_union_le _ _).trans ?_
    rw [hNc_zero, add_zero]
    exact hSvol'
  have h := dkr_le_of_vanish hg hφ0 hφ1 hav hv₀ (hSm.union hNc_count.measurableSet)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE1) hvan
  have hE : volume.real (S ∪ Nc) ≤ CH * μ / lam ^ 2 := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE1
    rwa [ENNReal.toReal_ofReal hRHS] at h2
  calc dkr (2 * g) φ 0 (Real.exp (v₀ / 2)) ≤ Real.exp (g * a) + g * volume.real (S ∪ Nc) := h
    _ ≤ Real.exp (g * a) + g * (CH * μ / lam ^ 2) := by gcongr

/-! ### Numerics -/

theorem sepT_pow_forty_mul_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : sepT g ^ 40 * g ^ 4 ≤ 1 := by
  have e2 : (g ^ (-(80 / 1000 : ℝ))) ^ 40 * g ^ 4 = g ^ (8 / 10 : ℝ) := by
    rw [← Real.rpow_natCast (g ^ (-(80 / 1000 : ℝ))) 40, ← Real.rpow_mul hg.le,
      ← Real.rpow_natCast g 4, ← Real.rpow_add hg]
    norm_num
  have e3 : g ^ (8 / 10 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have e1 : sepT g ^ 40 * g ^ 4 = (g ^ (-(80 / 1000 : ℝ))) ^ 40 * g ^ 4 / 1000 ^ 40 := by
    unfold sepT Scales.T
    ring
  rw [e1, e2, div_le_one (by positivity)]
  linarith [show (1 : ℝ) ≤ 1000 ^ 40 by norm_num]

theorem nineteen_le_exp_three : (19 : ℝ) ≤ Real.exp 3 := by
  have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : (27 / 10 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  rw [h1]
  calc (19 : ℝ) ≤ (27 / 10) ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3

/-- The numerical facts used in `penCost_le`. -/
theorem eventually_penCost_num (CH C Lk : ℝ) (hCH : 0 < CH) (hLk : 0 ≤ Lk) :
    ∀ᶠ g in 𝓝[>] 0, g ≤ 1 / 20 ∧ 2 ≤ sepT g ∧ 50 * (g * Scales.T g) ≤ 3 ∧
      82 * sepT g + 2 * Lk + 6 < 50 * Scales.T g ∧ 2 * g * (41 * sepT g + Lk + 3) ≤ 1 ∧
      20 * Real.exp (-(sepT g ^ 2)) ≤ g ∧ Real.exp (-(Scales.F₀ g / 3)) ≤ g * clusterEps g ∧
      4 * Real.exp 3 * (max C 0 + 1) * clusterEps g ≤ (sepT g ^ 2)⁻¹ ∧
      CH * (2 * Real.exp 3 * (max C 0 + 1) * clusterEps g) / ((sepT g ^ 2)⁻¹ / 4) ^ 2 ≤ 1 / 2 ∧
      max C 0 * (41 * sepT g + Lk + 1) ≤ Real.exp (2 * sepT g) := by
  set K₁ := 4 * Real.exp 3 * (max C 0 + 1) with hK₁
  set K₂ := 64 * Real.exp 3 * CH * (max C 0 + 1) with hK₂
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num),
    eventually_le_sepT (max (max 2 ((2 * Lk + 7) / 49918))
      (max K₁ (max K₂ (max C 0 * (42 + Lk) + 1)))),
    eventually_mul_add_mul_sepT_le 0 (show (0 : ℝ) < 3 / 50000 * 82 by norm_num),
    eventually_mul_add_mul_sepT_le (2 * (Lk + 3)) one_pos,
    eventually_two_mul_exp_neg_sq_le, eventually_ten_mul_exp_neg_F₀_lt,
    Selection.eventually_exp_neg_le (a := 53 / 1000) (c := 1 / 3) (C := 1) (N := 5)
      (by norm_num) (by norm_num) one_pos]
    with g hg hT hn1 hn3 hsq hF₀ hexp
  obtain ⟨hg0, hg1⟩ := hg
  have hT2 : 2 ≤ sepT g := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTL : (2 * Lk + 7) / 49918 ≤ sepT g := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hTK₁ : K₁ ≤ sepT g := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTK₂ : K₂ ≤ sepT g :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
  have hTC : max C 0 * (42 + Lk) + 1 ≤ sepT g :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
  have hT0 : 0 < sepT g := by linarith
  have hT1 : 1 ≤ sepT g := by linarith
  have hTT : Scales.T g = 1000 * sepT g := T_eq_sepT g
  have hε : clusterEps g = (sepT g ^ 40)⁻¹ := rfl
  refine ⟨hg1.le, hT2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTT]
    nlinarith
  · rw [hTT]
    rw [div_le_iff₀ (by norm_num)] at hTL
    linarith
  · nlinarith
  · linarith
  · have hF : Real.exp (-(Scales.F₀ g / 3)) ≤ g ^ 5 := by
      have e : -(Scales.F₀ g / 3) = -(1 / 3 * g ^ (-(53 / 1000 : ℝ))) := by
        unfold Scales.F₀
        ring
      have e5 : g ^ (5 : ℝ) = g ^ 5 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [e, ← e5]
      exact hexp.trans_eq (one_mul _)
    refine hF.trans ?_
    rw [hε, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc g ^ 5 * sepT g ^ 40 = g * (sepT g ^ 40 * g ^ 4) := by ring
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left (sepT_pow_forty_mul_le hg0 (by linarith)) hg0.le
      _ = g := mul_one g
  · have h38 : K₁ ≤ sepT g ^ 38 := hTK₁.trans (le_self_pow₀ hT1 (by norm_num))
    rw [hε, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc K₁ = K₁ * 1 := (mul_one _).symm
      _ ≤ sepT g ^ 38 * (sepT g ^ 2 * (sepT g ^ 2)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity)]
          exact mul_le_mul_of_nonneg_right h38 zero_le_one
      _ = (sepT g ^ 2)⁻¹ * sepT g ^ 40 := by ring
  · have h36 : K₂ ≤ sepT g ^ 36 := hTK₂.trans (le_self_pow₀ hT1 (by norm_num))
    have e : CH * (2 * Real.exp 3 * (max C 0 + 1) * clusterEps g) / ((sepT g ^ 2)⁻¹ / 4) ^ 2 =
        K₂ / 2 / sepT g ^ 36 := by
      rw [hε, hK₂]
      field_simp
      ring
    rw [e, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have hq : 2 * sepT g ^ 2 ≤ Real.exp (2 * sepT g) := by
      have := Real.pow_div_factorial_le_exp (2 * sepT g) (by positivity) 2
      norm_num [Nat.factorial] at this
      nlinarith
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have h1 : max C 0 * (41 * sepT g + Lk + 1) ≤ max C 0 * (42 + Lk) * sepT g := by
      have : 41 * sepT g + Lk + 1 ≤ (42 + Lk) * sepT g := by nlinarith
      calc max C 0 * (41 * sepT g + Lk + 1) ≤ max C 0 * ((42 + Lk) * sepT g) :=
            mul_le_mul_of_nonneg_left this hC0
        _ = max C 0 * (42 + Lk) * sepT g := by ring
    nlinarith

/-- **The cost of the rank-one penalty** (lines 897–937): `Π((1 - T'^{-2}) bbᵗ) ≤ 1/10`. -/
theorem penCost_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ C : ℝ, ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν →
    ν ≤ ν₀ → ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ → ClusterBounds g b C Z x i j c r₀ →
          0 < markMat (markAt g b Z x) x (clusterEps g / r₀ / 2) c c →
            penCost g n b Z x ((1 - (sepT g ^ 2)⁻¹) •
                vecMulVec (penVec g b Z x (sitesNear x (x c) r₀) (clusterEps g / r₀) c)
                  (penVec g b Z x (sitesNear x (x c) r₀) (clusterEps g / r₀) c))
              (Real.exp (-(25 * Scales.T g))) ≤ 1 / 10 := by
  intro b csep hb hcsep C
  obtain ⟨CH, hCH, hcore⟩ := penCost_le_of_volume
  obtain ⟨νr, hνr, hreal⟩ := realref b csep hb hcsep
  obtain ⟨νL, hνL, hlost⟩ := lost b csep hb hcsep
  obtain ⟨νk, hνk, Lk, hLk, hkap⟩ := kappa_bounds b csep hb hcsep
  obtain ⟨νp, hνp, hpsd⟩ := kappa_psd b csep hb hcsep C
  refine ⟨min (min νr νL) (min νk νp), by positivity, fun ν hν hνle C₀ hC₀ => ?_⟩
  have hνr' : ν ≤ νr := hνle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνL' : ν ≤ νL := hνle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνk' : ν ≤ νk := hνle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hνp' : ν ≤ νp := hνle.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hreal ν hν hνr' C₀ hC₀, hlost ν hν hνL' C₀ hC₀, hkap ν hν hνk' C₀ hC₀,
    hpsd ν hν hνp' C₀ hC₀, eventually_penCost_num CH C Lk hCH hLk, self_mem_nhdsWithin]
    with g hrg hlg hkg hpg hnum (hg : 0 < g)
  obtain ⟨hg20, hT2, hn1, hn2, hn3, hn4, hn5, hn7, hn8, hn10⟩ := hnum
  intro n Cs lam ε Z m x hH i j c r₀ hcfg hcb ha
  have hZ : Admissible g Z := hH.local_problem.admissible
  obtain ⟨hκ0, hκ1, hκlog⟩ := hkg n Cs lam ε Z m x hH i j c r₀ hcfg
  have hd : 0 < dist (x i) (x j) := lt_of_lt_of_le hcsep (hH.cores.sep i j hcfg.ne.symm)
  have hr₀ : 0 < r₀ := hcfg.r₀_pos hd
  have hx : Function.Injective x := fun i' j' h => by
    by_contra hij
    have h1 := hH.cores.sep i' j' hij
    rw [h, dist_self] at h1
    linarith
  have hR := hrg n Cs lam ε Z m x hH i j c r₀ hcfg
  have hL0 := hlg n Cs lam ε Z m x hH i j c r₀ hcfg
  have hpsd0 := hpg n Cs lam ε Z m x hH i j c r₀ hcfg hcb
  have hneg0 := hcb.negTrace_le
  have hcard := hcb.card_le
  set J := sitesNear x (x c) r₀ with hJ
  set κ := clusterEps g / r₀ with hκ
  set bv := penVec g b Z x J κ c with hbvdef
  have hcJ : c ∈ J := by
    simp only [hJ, sitesNear, Finset.mem_filter, Finset.mem_univ, true_and, dist_self]
    exact hr₀.le
  have hbv : ∀ l, bv l ≠ 0 → l ∈ J := fun l hl => by
    by_contra h
    exact hl (penVec_of_notMem h)
  have hpsdJ : ((markMat (markAt g b Z x) x (κ / 2)).submatrix (Subtype.val : J → Fin m)
      Subtype.val).PosSemidef := by
    unfold clusterMat at hpsd0
    rwa [show clusterEps g / 2 / r₀ = κ / 2 by rw [hκ]; ring] at hpsd0
  have hr : r g = 2 * g := rfl
  have hr0 : 0 < r g := by rw [hr]; linarith
  have hT0 : 0 < sepT g := by linarith
  have hε0 : 0 < clusterEps g := inv_pos.2 (pow_pos hT0 40)
  have hlogκ : -Real.log κ ≤ 41 * sepT g + Lk := (neg_le_abs _).trans hκlog
  /- `Σ b_l² ≤ e^{4T'}` -/
  have hdiag : ∀ l ∈ J, markMat (markAt g b Z x) x (κ / 2) l l ≤ 41 * sepT g + Lk + 1 := by
    intro l _
    have e : markMat (markAt g b Z x) x (κ / 2) l l = markAt g b Z x l - Real.log (κ / 2) := by
      simp [markMat, Trace.markMatrix, Trace.yukawaMatrix]
    have hσ : markAt g b Z x l ≤ 0 := by
      show Real.log (pole (Disks.core Z (x l) (Disks.coreRad b g))) ≤ 0
      exact Real.log_nonpos (hH.cores.pole_pos l).le (hH.cores.pole_le_one l)
    have hl2 : Real.log (κ / 2) = Real.log κ - Real.log 2 := Real.log_div hκ0.ne' two_ne_zero
    have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [e, hl2]
    linarith
  have hX0 : 0 ≤ 41 * sepT g + Lk + 1 := by positivity
  have hsum : ∑ l, bv l ^ 2 ≤ Real.exp (4 * sepT g) := by
    refine (sum_penVec_sq_le hcJ hpsdJ ha).trans ?_
    calc ∑ l ∈ J, markMat (markAt g b Z x) x (κ / 2) l l
        ≤ ∑ _l ∈ J, (41 * sepT g + Lk + 1) := Finset.sum_le_sum hdiag
      _ = (J.card : ℝ) * (41 * sepT g + Lk + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ max C 0 * Real.exp (2 * sepT g) * (41 * sepT g + Lk + 1) := by
          gcongr
          exact hcard.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = Real.exp (2 * sepT g) * (max C 0 * (41 * sepT g + Lk + 1)) := by ring
      _ ≤ Real.exp (2 * sepT g) * Real.exp (2 * sepT g) := by gcongr
      _ = Real.exp (4 * sepT g) := by rw [← Real.exp_add]; ring_nf
  /- (realref) on `(κ/8, κ/4]`: the set where `ξ_b ≤ |J| - 1` -/
  have hP : ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (vecMulVec bv bv *ᵥ v) := vecMulVec_self_form_nonneg bv
  have hκ8 : 0 < κ / 8 := by positivity
  have hR' := hR bv hbv hsum (κ / 8) (κ / 4) le_rfl (by linarith) (by linarith)
  have hsubIdx : dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k - vecMulVec bv bv) J)
      (κ / 8) (κ / 4) = J.card * ((κ / 4) ^ r g - (κ / 8) ^ r g) := by
    rw [dkr_congr (h := fun _ => (J.card : ℝ)) fun k hk =>
      subIdx_markMat_sub_penVec hx hcJ hpsdJ ha (hκ8.trans hk.1) (by linarith [hk.2])]
    exact dkr_const hr0 (by linarith) _
  have hintb : IntegrableOn
      (fun k => dropPen g b Z x J (vecMulVec bv bv) k * (r g * k ^ (r g - 1)))
      (Ioc (κ / 8) (κ / 4)) := integrableOn_dkr_dropPen hg hZ hP hκ8.le
  have hintc : IntegrableOn (fun k => (fun _ => (J.card : ℝ)) k * (r g * k ^ (r g - 1)))
      (Ioc (κ / 8) (κ / 4)) :=
    integrableOn_dkr hκ8 measurable_const fun _ => (abs_of_nonneg (Nat.cast_nonneg _)).le
  have hLbdkr : dkr (2 * g) (fun k => (J.card : ℝ) - dropPen g b Z x J (vecMulVec bv bv) k)
      (κ / 8) (κ / 4) ≤ Real.exp (-(sepT g ^ 2)) := by
    have e : dkr (r g) (fun k => (J.card : ℝ) - dropPen g b Z x J (vecMulVec bv bv) k)
        (κ / 8) (κ / 4) = J.card * ((κ / 4) ^ r g - (κ / 8) ^ r g) -
          dkr (r g) (dropPen g b Z x J (vecMulVec bv bv)) (κ / 8) (κ / 4) := by
      rw [← dkr_const hr0 (by linarith : κ / 8 ≤ κ / 4) (J.card : ℝ)]
      exact dkr_sub hintc hintb
    rw [← hr, e]
    rw [hsubIdx] at hR'
    linarith [(abs_le.1 hR').1]
  set y₁ := 2 * Real.log (κ / 8) with hy₁
  set y₂ := 2 * Real.log (κ / 4) with hy₂
  have e₁ : Real.exp (y₁ / 2) = κ / 8 := by
    rw [show y₁ / 2 = Real.log (κ / 8) by rw [hy₁]; ring, Real.exp_log hκ8]
  have e₂ : Real.exp (y₂ / 2) = κ / 4 := by
    rw [show y₂ / 2 = Real.log (κ / 4) by rw [hy₂]; ring, Real.exp_log (by positivity)]
  have hLbdkr' : dkr (2 * g) (fun k => (J.card : ℝ) - dropPen g b Z x J (vecMulVec bv bv) k)
      (Real.exp (y₁ / 2)) (Real.exp (y₂ / 2)) ≤ Real.exp (-(sepT g ^ 2)) := by
    rw [e₁, e₂]
    exact hLbdkr
  have hLbvol := volume_le_of_dkr_sub_le (N := (J.card : ℝ)) (A := y₁) (B := y₂) hg
    (measurable_dropPen_exp_half hg hZ b x J hP) (fun k hk => dropPen_nonneg hg hZ hP hk)
    (fun k hk => dropPen_le_card hg hZ hP hk) hLbdkr'
  have hl8 : Real.log (κ / 8) = Real.log κ - 3 * Real.log 2 := by
    rw [Real.log_div hκ0.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hl4 : Real.log (κ / 4) = Real.log κ - 2 * Real.log 2 := by
    rw [Real.log_div hκ0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hgy₁ : -1 ≤ g * y₁ := by
    have h1 : -(41 * sepT g + Lk + 3) ≤ Real.log (κ / 8) := by rw [hl8]; linarith
    rw [hy₁]
    linarith [mul_le_mul_of_nonneg_left h1 hg.le]
  have hexp1 : 1 / 3 ≤ Real.exp (g * y₁) := by
    have h1 : Real.exp (-1) ≤ Real.exp (g * y₁) := Real.exp_le_exp.2 hgy₁
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    linarith
  have hμb : Real.exp (-(sepT g ^ 2)) / (g * Real.exp (g * y₁)) ≤ 3 / 20 := by
    rw [div_le_iff₀ (mul_pos hg (Real.exp_pos _))]
    linarith [mul_le_mul_of_nonneg_left hexp1 hg.le]
  /- (lost) on `(0, κ]`: the set where `ξ ≤ |J| - 1` -/
  set a := -(3 / g) with ha_def
  set v₀ := -(50 * Scales.T g) with hv₀_def
  have hint0 : IntegrableOn (fun k => dropPen g b Z x J 0 k * (r g * k ^ (r g - 1))) (Ioc 0 κ) :=
    integrableOn_dkr_dropPen_zero hg hZ le_rfl
  have hw : IntegrableOn (fun k : ℝ => r g * k ^ (r g - 1)) (Ioc 0 κ) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := κ)
      (by linarith : -1 < r g - 1)).const_mul (r g)).1
  have hintc0 : IntegrableOn (fun k => (fun _ => (J.card : ℝ)) k * (r g * k ^ (r g - 1)))
      (Ioc 0 κ) := hw.const_mul _
  have hdkr0 : dkr (r g) (fun k => (J.card : ℝ) - dropPen g b Z x J 0 k) 0 κ =
      J.card * κ ^ r g - dkr (r g) (dropPen g b Z x J 0) 0 κ := by
    have h1 := dkr_const hr0 hκ0.le (J.card : ℝ)
    rw [Real.zero_rpow hr0.ne', sub_zero] at h1
    rw [← h1]
    exact dkr_sub hintc0 hint0
  have hsubint : dkr (2 * g) (fun k => (J.card : ℝ) - dropPen g b Z x J 0 k)
      (Real.exp (a / 2)) (Real.exp (y₂ / 2)) ≤
      dkr (r g) (fun k => (J.card : ℝ) - dropPen g b Z x J 0 k) 0 κ := by
    have hsub : Ioc (Real.exp (a / 2)) (κ / 4) ⊆ Ioc 0 κ :=
      Ioc_subset_Ioc (Real.exp_pos _).le (by linarith)
    have hint : IntegrableOn
        (fun k => ((J.card : ℝ) - dropPen g b Z x J 0 k) * (r g * k ^ (r g - 1))) (Ioc 0 κ) :=
      (hintc0.sub hint0).congr_fun (fun k _ => by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 κ)]
        fun k => ((J.card : ℝ) - dropPen g b Z x J 0 k) * (r g * k ^ (r g - 1)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun k hk => ?_
      have h1 := dropPen_zero_le_card (b := b) (x := x) (J := J) hg hZ hk.1
      have h2 : 0 ≤ r g * k ^ (r g - 1) := mul_nonneg hr0.le (Real.rpow_nonneg hk.1.le _)
      exact mul_nonneg (by linarith) h2
    rw [e₂, ← hr]
    exact setIntegral_mono_set hint hnn (Eventually.of_forall fun _ hk => hsub hk)
  have hLdkr : dkr (2 * g) (fun k => (J.card : ℝ) - dropPen g b Z x J 0 k)
      (Real.exp (a / 2)) (Real.exp (y₂ / 2)) ≤
      r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) +
        2 * Real.exp (-(Scales.F₀ g / 3)) := by
    refine hsubint.trans ?_
    rw [hdkr0]
    exact hL0
  have hLvol := volume_le_of_dkr_sub_le (N := (J.card : ℝ)) (A := a) (B := y₂) hg
    (measurable_dropPen_exp_half hg hZ b x J form_zero_nonneg)
    (fun k hk => dropPen_zero_nonneg hg hZ hk) (fun k hk => dropPen_zero_le_card hg hZ hk) hLdkr
  set M := 2 * Real.exp 3 * (max C 0 + 1) * clusterEps g with hM
  have hnegT : 0 ≤ Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) := by
    unfold Trace.negTrace
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => le_max_right _ _
    · exact le_rfl
  have hκr : κ ^ r g ≤ 1 := Real.rpow_le_one hκ0.le hκ1 hr0.le
  have hΛ : r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) +
      2 * Real.exp (-(Scales.F₀ g / 3)) ≤ 2 * g * ((max C 0 + 1) * clusterEps g) := by
    have h1 : r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) ≤
        r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0.le hκr) hnegT
    have h2 : Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) ≤
        max C 0 * clusterEps g :=
      hneg0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hr0.le
    have h4 : r g * (max C 0 * clusterEps g) = 2 * g * (max C 0 * clusterEps g) := by rw [hr]
    linarith
  have hea : Real.exp (g * a) = Real.exp (-3) := by
    rw [ha_def]
    congr 1
    field_simp
  have hμ : (r g * κ ^ r g * Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) +
      2 * Real.exp (-(Scales.F₀ g / 3))) / (g * Real.exp (g * a)) ≤ M := by
    rw [hea, div_le_iff₀ (mul_pos hg (Real.exp_pos _))]
    have h33 : Real.exp 3 * Real.exp (-3) = 1 := by
      rw [← Real.exp_add]
      norm_num
    calc _ ≤ 2 * g * ((max C 0 + 1) * clusterEps g) := hΛ
      _ = 2 * g * ((max C 0 + 1) * clusterEps g) * (Real.exp 3 * Real.exp (-3)) := by
          rw [h33, mul_one]
      _ = M * (g * Real.exp (-3)) := by rw [hM]; ring
  /- The numbers -/
  set δ := (sepT g ^ 2)⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 (pow_pos hT0 2)
  have hδ1 : δ < 1 := by
    rw [hδ, inv_lt_one₀ (pow_pos hT0 2)]
    exact one_lt_pow₀ (by linarith) two_ne_zero
  have hlam : 0 < δ / 4 := by positivity
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity
  have hlamM : 2 * (δ / 4) + M ≤ δ := by
    have : 2 * M ≤ δ := by rw [hM]; linarith [hn7]
    linarith
  have hav : a ≤ v₀ := by
    rw [ha_def, hv₀_def, neg_le_neg_iff, le_div_iff₀ hg]
    linarith
  have hv₀0 : v₀ ≤ 0 := by
    rw [hv₀_def]
    linarith [Scales.T_pos hg]
  have hvy : v₀ < y₁ := by
    rw [hv₀_def, hy₁, hl8]
    linarith
  have hy12 : y₁ < y₂ := by
    rw [hy₁, hy₂, hl8, hl4]
    linarith
  have hcount : CH * M / (δ / 4) ^ 2 + 3 / 20 < y₂ - y₁ := by
    have e : y₂ - y₁ = 2 * Real.log 2 := by
      rw [hy₁, hy₂, hl8, hl4]
      ring
    rw [e]
    linarith
  have hcost := hcore hg hZ n b x J bv hbv δ (δ / 4) M (3 / 20) a v₀ y₁ y₂ hδ1 hlam hM0
    (by norm_num) hlamM hav hv₀0 hvy hy12 (hLvol.trans (ENNReal.ofReal_le_ofReal hμ))
    (hLbvol.trans (ENNReal.ofReal_le_ofReal hμb)) hcount
  have e₀ : Real.exp (-(25 * Scales.T g)) = Real.exp (v₀ / 2) := by
    rw [hv₀_def]
    congr 1
    ring
  rw [e₀]
  refine hcost.trans ?_
  rw [hea]
  have h3 : Real.exp (-3) ≤ 1 / 19 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) nineteen_le_exp_three
  have hX : 0 ≤ CH * M / (δ / 4) ^ 2 := by positivity
  have h4 : g * (CH * M / (δ / 4) ^ 2) ≤ 1 / 20 * (1 / 2) :=
    mul_le_mul hg20 hn8 hX (by norm_num)
  linarith

end LTSmallExp.Local
