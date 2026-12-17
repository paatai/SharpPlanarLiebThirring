import LTSmallExp.Comparison.Reduction.BandOffsumPBand
import LTSmallExp.Comparison.Reduction.BandSmallDens
import LTSmallExp.Comparison.Reduction.BandSmallMatrices
import LTSmallExp.Comparison.Reduction.InnerBand
import LTFixedRank.Cut.Fields.Holder

/-!
# Section 10: (offsum), the envelope of the active fields on the slow supports of a band

(Paper, lines 1737–1745, 1243–1244.) For the band `κ = κ_n` of a configuration and small `g`:

* the slow supports keep band distance at least `5` from the active centers
  (`Config.bandSites_far_supp`). The slow cores keep distance `K/2 − 1`
  (`core_slow_far_active`). A point `y` of the tail of a slow site `j` lies in its tie-breaking
  set, where `H_j(y) ≥ H_k(y)`; at band distance `< 5` from an active center `x̂_k` this gives
  `t̂_k² e^{−10⁶} ≤ t̂_j² e^{−10⁵ t̂_j|ŷ − x̂_j|}` with `|ŷ − x̂_j| ≥ K/2 − 5`, which is impossible
  for `K ≥ 10 + 4e^{5·10⁵}` since `w² e^{−w} ≤ 4` (`Config.five_le_of_mem_assign`);
* hence (F1) bounds the active fields on the slow supports by the envelope
  `ℓ_k(y) = C' L(e^{−d} κ|y − x_k|)`, and `L(e^{−d} v) ≤ e^{−v/2}` for `d ≤ 1/2`;
* `E₁ = 144 C'`, by packing of the `K/2`-separated active centers (`BandSites.sum_slowEnv_le`);
* `E₂ = C'(2250 e^{1/2} e^{−R'/4} + 8πT)`, with the split `SlowSplit R' T` of the slow densities
  (`BandSites.sum_integral_slowEnv_le`): the cores have mass at most one, distance `R'` from the
  active centers and mutual distance one, and `∫ C' e^{−|ŷ − x̂_k|/2} dŷ = 8πC'` takes the
  tails;
* `(2π)² E₁ E₂ ≤ 1` for small `g`, since `R' = K/2 − 1` and `T = O(e^{−1/(2g)})`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace SlowEnv

/-- `w² e^{−w} ≤ 4` for `w ≥ 0`. -/
theorem sq_mul_exp_neg_le {w : ℝ} (hw : 0 ≤ w) : w ^ 2 * Real.exp (-w) ≤ 4 := by
  have h1 : w / 2 ≤ Real.exp (w / 2) := by linarith [Real.add_one_le_exp (w / 2)]
  have h2 : (w / 2) ^ 2 ≤ Real.exp (w / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : Real.exp (w / 2) ^ 2 = Real.exp w := by
    rw [sq, ← Real.exp_add, add_halves]
  have h4 : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : w ^ 2 ≤ 4 * Real.exp w := by nlinarith
  calc w ^ 2 * Real.exp (-w) ≤ 4 * Real.exp w * Real.exp (-w) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = 4 := by rw [mul_assoc, h4, mul_one]

/-- `L(e^{−d} v) ≤ e^{−v/2}` for `v ≥ 0` and `d ≤ 1/2`. -/
theorem Lfun_le_exp_half {d v : ℝ} (hd : d ≤ 1 / 2) (hv : 0 ≤ v) :
    Lfun (Real.exp (-d) * v) ≤ Real.exp (-(v / 2)) := by
  have hd2 : 1 / 2 ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  have h0 : 0 ≤ Real.exp (-d) * v := mul_nonneg (Real.exp_pos _).le hv
  have h1 : Lfun (Real.exp (-d) * v) ≤ Real.exp (-(Real.exp (-d) * v)) :=
    div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right hd2 hv
  linarith

/-- **The slow densities against an exponential majorant.** If `μ_j ≤ cp_j + tl_j` on `T`, with
cores `cp_j` of mass at most one, supported at distance at least `R'` from `c` and at mutual
distance at least one, and tails with `Σ_j tl_j ≤ T`, then
`Σ_j ∫ μ_j C' e^{−|w − c|/2} ≤ C'(2250 e^{1/2} e^{−R'/4} + 8πT)`. -/
theorem lintegral_slow_exp_le {α : Type*} (T : Finset α) (μ cp tl : α → Plane → ℝ) (c : Plane)
    {C' R' Tt : ℝ} (hC' : 0 ≤ C') (hTt : 0 ≤ Tt) (hμm : ∀ j ∈ T, Measurable (μ j))
    (hcpm : ∀ j, Measurable (cp j)) (hcp0 : ∀ j y, 0 ≤ cp j y) (htl0 : ∀ j y, 0 ≤ tl j y)
    (hle : ∀ j ∈ T, ∀ y, μ j y ≤ cp j y + tl j y)
    (hcp1 : ∀ j ∈ T, ∫⁻ y, ENNReal.ofReal (cp j y) ≤ 1) (htl : ∀ y, ∑ j ∈ T, tl j y ≤ Tt)
    (hfar : ∀ j ∈ T, ∀ y, cp j y ≠ 0 → R' ≤ dist y c)
    (hcpsep : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → ∀ y y', cp j y ≠ 0 → cp j' y' ≠ 0 → 1 ≤ dist y y') :
    ∑ j ∈ T, ∫⁻ w, ENNReal.ofReal (μ j w) * ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) ≤
      ENNReal.ofReal
        (C' * (Real.exp (1 / 2) * Real.exp (-(R' / 4)) * 2250 + Tt * (8 * Real.pi))) := by
  classical
  have hFm : Measurable fun w : Plane => C' * Real.exp (-(dist w c / 2)) :=
    (by fun_prop : Continuous fun w : Plane => C' * Real.exp (-(dist w c / 2))).measurable
  have hcpFm : ∀ j, Measurable fun w =>
      ENNReal.ofReal (cp j w) * ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) :=
    fun j => (hcpm j).ennreal_ofReal.mul hFm.ennreal_ofReal
  -- the integral of the majorant
  have hFint : ∫⁻ w, ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) =
      ENNReal.ofReal (C' * (8 * Real.pi)) := by
    have e : ∀ w : Plane, ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) =
        ENNReal.ofReal C' * ENNReal.ofReal (Real.exp (-(1 / 2 * ‖w - c‖))) := by
      intro w
      rw [← ENNReal.ofReal_mul hC', dist_eq_norm]
      congr 3
      ring
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      LTFixedRank.lintegral_exp_neg_norm (by norm_num) c, ← ENNReal.ofReal_mul hC']
    congr 1
    ring
  -- the densities split into cores and tails
  have hsplit : ∀ w, ∑ j ∈ T, ENNReal.ofReal (μ j w) ≤
      (∑ j ∈ T, ENNReal.ofReal (cp j w)) + ENNReal.ofReal Tt := by
    intro w
    calc ∑ j ∈ T, ENNReal.ofReal (μ j w)
        ≤ ∑ j ∈ T, (ENNReal.ofReal (cp j w) + ENNReal.ofReal (tl j w)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← ENNReal.ofReal_add (hcp0 j w) (htl0 j w)]
          exact ENNReal.ofReal_le_ofReal (hle j hj w)
      _ = (∑ j ∈ T, ENNReal.ofReal (cp j w)) + ∑ j ∈ T, ENNReal.ofReal (tl j w) :=
          Finset.sum_add_distrib
      _ ≤ (∑ j ∈ T, ENNReal.ofReal (cp j w)) + ENNReal.ofReal Tt := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => htl0 j w]
          exact ENNReal.ofReal_le_ofReal (htl w)
  -- a point of each core within distance one of the distance of the core to `c`
  have hnear : ∀ j, ∃ y₀ : Plane, (∃ y, cp j y ≠ 0) →
      cp j y₀ ≠ 0 ∧ ∀ y, cp j y ≠ 0 → dist y₀ c - 1 ≤ dist y c := by
    intro j
    by_cases h : ∃ y, cp j y ≠ 0
    · obtain ⟨y₀, h1, h2⟩ := BandSmall.exists_near_point h c
      exact ⟨y₀, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose yc hyc using hnear
  have hK0 : ∀ j, 0 ≤ C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2)) := fun j =>
    mul_nonneg (mul_nonneg hC' (Real.exp_pos _).le) (Real.exp_pos _).le
  -- the cores: `∫ cp_j C' e^{−|w − c|/2} ≤ C' e^{1/2} e^{−|y_j − c|/2}`
  have hcore : ∀ j ∈ T, ∫⁻ w, ENNReal.ofReal (cp j w) *
      ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) ≤
      if ∃ y, cp j y ≠ 0 then
        ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) else 0 := by
    intro j hj
    by_cases hex : ∃ y, cp j y ≠ 0
    · rw [ite_eq_left hex]
      obtain ⟨-, hy2⟩ := hyc j hex
      have hpt : ∀ w, ENNReal.ofReal (cp j w) * ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) ≤
          ENNReal.ofReal (cp j w) *
            ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) := by
        intro w
        by_cases hw : cp j w = 0
        · rw [hw, ENNReal.ofReal_zero, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'
        have := hy2 w hw
        linarith
      calc ∫⁻ w, ENNReal.ofReal (cp j w) * ENNReal.ofReal (C' * Real.exp (-(dist w c / 2)))
          ≤ ∫⁻ w, ENNReal.ofReal (cp j w) *
              ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) :=
            lintegral_mono hpt
        _ = (∫⁻ w, ENNReal.ofReal (cp j w)) *
              ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ 1 * ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) :=
            mul_le_mul_of_nonneg_right (hcp1 j hj) zero_le
        _ = _ := one_mul _
    · rw [ite_eq_right hex]
      push Not at hex
      have h0 : ∀ w, ENNReal.ofReal (cp j w) *
          ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) = 0 := fun w => by
        rw [hex w, ENNReal.ofReal_zero, zero_mul]
      simp only [h0, lintegral_zero, le_refl]
  -- the cores summed, by packing of the points `y_j`
  set T' := T.filter fun j => ∃ y, cp j y ≠ 0 with hT'
  have hcores : ∑ j ∈ T, ∫⁻ w, ENNReal.ofReal (cp j w) *
      ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) ≤
      ENNReal.ofReal (C' * Real.exp (1 / 2) * (Real.exp (-(R' / 4)) * 2250)) := by
    have hpack := BandSmall.sum_exp_le_of_sep T' yc c (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2)
      (fun i hi j hj hij => hcpsep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
        hij _ _ (hyc i (Finset.mem_filter.1 hi).2).1 (hyc j (Finset.mem_filter.1 hj).2).1)
      (fun j hj => hfar j (Finset.mem_filter.1 hj).1 _ (hyc j (Finset.mem_filter.1 hj).2).1)
    rw [show (2 : ℝ) * 2 = 4 by norm_num, show (18 : ℝ) * (1 + 4 / 1) ^ 3 = 2250 by norm_num]
      at hpack
    calc ∑ j ∈ T, ∫⁻ w, ENNReal.ofReal (cp j w) *
          ENNReal.ofReal (C' * Real.exp (-(dist w c / 2)))
        ≤ ∑ j ∈ T, if ∃ y, cp j y ≠ 0 then
            ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) else 0 :=
          Finset.sum_le_sum hcore
      _ = ∑ j ∈ T', ENNReal.ofReal (C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) :=
          (Finset.sum_filter _ _).symm
      _ = ENNReal.ofReal (∑ j ∈ T', C' * Real.exp (1 / 2) * Real.exp (-(dist (yc j) c / 2))) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => hK0 j).symm
      _ ≤ ENNReal.ofReal (C' * Real.exp (1 / 2) * (Real.exp (-(R' / 4)) * 2250)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hpack (mul_nonneg hC' (Real.exp_pos _).le)
  calc ∑ j ∈ T, ∫⁻ w, ENNReal.ofReal (μ j w) * ENNReal.ofReal (C' * Real.exp (-(dist w c / 2)))
      = ∫⁻ w, (∑ j ∈ T, ENNReal.ofReal (μ j w)) *
          ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) := by
        rw [← lintegral_finsetSum (f := fun j w => ENNReal.ofReal (μ j w) *
          ENNReal.ofReal (C' * Real.exp (-(dist w c / 2)))) T
          fun j hj => (hμm j hj).ennreal_ofReal.mul hFm.ennreal_ofReal]
        refine lintegral_congr fun w => ?_
        rw [Finset.sum_mul]
    _ ≤ ∫⁻ w, ((∑ j ∈ T, ENNReal.ofReal (cp j w)) + ENNReal.ofReal Tt) *
          ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) :=
        lintegral_mono fun w => mul_le_mul_of_nonneg_right (hsplit w) zero_le
    _ = (∑ j ∈ T, ∫⁻ w, ENNReal.ofReal (cp j w) *
          ENNReal.ofReal (C' * Real.exp (-(dist w c / 2)))) +
          ENNReal.ofReal Tt * ∫⁻ w, ENNReal.ofReal (C' * Real.exp (-(dist w c / 2))) := by
        simp_rw [add_mul, Finset.sum_mul]
        rw [lintegral_add_left (Finset.measurable_sum _ fun j _ => hcpFm j),
          lintegral_finsetSum _ fun j _ => hcpFm j,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C' * Real.exp (1 / 2) * (Real.exp (-(R' / 4)) * 2250)) +
          ENNReal.ofReal Tt * ENNReal.ofReal (C' * (8 * Real.pi)) := by
        rw [hFint]
        exact add_le_add hcores le_rfl
    _ = ENNReal.ofReal
          (C' * (Real.exp (1 / 2) * Real.exp (-(R' / 4)) * 2250 + Tt * (8 * Real.pi))) := by
        rw [← ENNReal.ofReal_mul hTt, ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg hC' (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (by norm_num)))
          (mul_nonneg hTt (mul_nonneg hC' (by positivity)))]
        congr 1
        ring

end SlowEnv

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

/-- **`E₁`: the envelopes summed over the active sites**, `Σ_k ℓ_k(y) ≤ 144 C'`, when the
active centers are `R`-separated in band units with `R ≥ 4`. -/
theorem sum_slowEnv_le {C' d : ℝ} (hC' : 0 ≤ C') (hd : d ≤ 1 / 2) (hκ : 0 < S.κ) {R : ℝ}
    (hR : 4 ≤ R)
    (hsep : ∀ k l : Fin S.nAct, k ≠ l → R ≤ dist (S.xb (S.site k)) (S.xb (S.site l)))
    (y : Plane) : ∑ k, S.slowEnv C' d k y ≤ C' * 144 := by
  have hpt : ∀ k, S.slowEnv C' d k y ≤
      C' * Real.exp (-(dist (S.xb (S.site k)) (S.κ • y) / 2)) := by
    intro k
    unfold slowEnv
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have e : dist (S.xb (S.site k)) (S.κ • y) = S.κ * dist y (S.x (S.site k)) := by
      rw [xb, dist_comm, Config.dist_smul_band hκ]
    rw [e]
    exact SlowEnv.Lfun_le_exp_half hd (mul_nonneg hκ.le dist_nonneg)
  have hpack := BandSmall.sum_exp_le_of_sep Finset.univ (fun k => S.xb (S.site k)) (S.κ • y)
    (by linarith : (0 : ℝ) < R) (by norm_num : (0 : ℝ) < 2)
    (fun k _ l _ hkl => hsep k l hkl) (fun k _ => dist_nonneg)
  have h1 : Real.exp (-(0 / (2 * 2))) * (18 * (1 + 2 * 2 / R) ^ 3) ≤ 144 := by
    have h2 : 0 ≤ 2 * 2 / R := div_nonneg (by norm_num) (by linarith)
    have h3 : 2 * 2 / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h4 : (1 + 2 * 2 / R) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    rw [zero_div, neg_zero, Real.exp_zero, one_mul]
    linarith
  calc ∑ k, S.slowEnv C' d k y
      ≤ ∑ k, C' * Real.exp (-(dist (S.xb (S.site k)) (S.κ • y) / 2)) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = C' * ∑ k, Real.exp (-(dist (S.xb (S.site k)) (S.κ • y) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ C' * 144 := mul_le_mul_of_nonneg_left (hpack.trans h1) hC'

/-- **`E₂`: the envelope integrated against the slow densities.** With the split
`SlowSplit R' T` of the slow densities in band units,
`Σ_j ∫ μ_j ℓ_k ≤ C'(2250 e^{1/2} e^{−R'/4} + 8πT)`. -/
theorem sum_integral_slowEnv_le {C' d R' Tt : ℝ} (hC' : 0 ≤ C') (hd : d ≤ 1 / 2)
    (hκ : 0 < S.κ) (hTt : 0 ≤ Tt) (hsplit : S.SlowSplit R' Tt)
    (hm : ∀ j ∈ S.slow, Measurable (dens (S.bs (S.Y j))))
    (h0 : ∀ j ∈ S.slow, ∀ y, 0 ≤ dens (S.bs (S.Y j)) y) (k : Fin S.nAct) :
    ∑ j ∈ S.slow, ∫ y, dens (S.Y j) y * S.slowEnv C' d k y ≤
      C' * (Real.exp (1 / 2) * Real.exp (-(R' / 4)) * 2250 + Tt * (8 * Real.pi)) := by
  obtain ⟨cp, tl, hcpm, hcp0, htl0, hle, hcp1, htl, hfar, hcpsep⟩ := hsplit
  have hGm : Measurable fun w => S.slowEnv C' d k (S.κ⁻¹ • w) :=
    (S.measurable_slowEnv C' d k).comp (measurable_const_smul _)
  have hGF : ∀ w, S.slowEnv C' d k (S.κ⁻¹ • w) ≤
      C' * Real.exp (-(dist w (S.xb (S.site k)) / 2)) := by
    intro w
    unfold slowEnv
    rw [Oneside.dist_inv_smul hκ w]
    exact mul_le_mul_of_nonneg_left (SlowEnv.Lfun_le_exp_half hd dist_nonneg) hC'
  have hE₂ : 0 ≤ C' * (Real.exp (1 / 2) * Real.exp (-(R' / 4)) * 2250 + Tt * (8 * Real.pi)) :=
    mul_nonneg hC' (add_nonneg (by positivity) (mul_nonneg hTt (by positivity)))
  have hmain := SlowEnv.lintegral_slow_exp_le S.slow (fun j => dens (S.bs (S.Y j))) cp tl
    (S.xb (S.site k)) hC' hTt hm hcpm hcp0 htl0 hle hcp1 htl
    (fun j hj y hy => hfar j hj y hy k) hcpsep
  have hfin : ∀ j ∈ S.slow, ∫⁻ w, ENNReal.ofReal (dens (S.bs (S.Y j)) w) *
      ENNReal.ofReal (C' * Real.exp (-(dist w (S.xb (S.site k)) / 2))) ≠ ∞ := fun j hj =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun j => ∫⁻ w, ENNReal.ofReal (dens (S.bs (S.Y j)) w) *
        ENNReal.ofReal (C' * Real.exp (-(dist w (S.xb (S.site k)) / 2))))
        (fun i _ => zero_le) hj).trans hmain)
  have hterm : ∀ j ∈ S.slow, ∫ y, dens (S.Y j) y * S.slowEnv C' d k y ≤
      (∫⁻ w, ENNReal.ofReal (dens (S.bs (S.Y j)) w) *
        ENNReal.ofReal (C' * Real.exp (-(dist w (S.xb (S.site k)) / 2)))).toReal := by
    intro j hj
    have e := S.integral_dens_bs_mul hκ (S.Y j) fun w => S.slowEnv C' d k (S.κ⁻¹ • w)
    simp only [inv_smul_smul₀ hκ.ne'] at e
    rw [← e, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun w => mul_nonneg (h0 j hj w) (S.slowEnv_nonneg hC' d k _))
      ((hm j hj).mul hGm).aestronglyMeasurable]
    refine ENNReal.toReal_mono (hfin j hj) (lintegral_mono fun w => ?_)
    rw [← ENNReal.ofReal_mul (h0 j hj w)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hGF w) (h0 j hj w))
  calc ∑ j ∈ S.slow, ∫ y, dens (S.Y j) y * S.slowEnv C' d k y
      ≤ ∑ j ∈ S.slow, (∫⁻ w, ENNReal.ofReal (dens (S.bs (S.Y j)) w) *
          ENNReal.ofReal (C' * Real.exp (-(dist w (S.xb (S.site k)) / 2)))).toReal :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ S.slow, ∫⁻ w, ENNReal.ofReal (dens (S.bs (S.Y j)) w) *
          ENNReal.ofReal (C' * Real.exp (-(dist w (S.xb (S.site k)) / 2)))).toReal :=
        (ENNReal.toReal_sum hfin).symm
    _ ≤ (ENNReal.ofReal
          (C' * (Real.exp (1 / 2) * Real.exp (-(R' / 4)) * 2250 + Tt * (8 * Real.pi)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
    _ = _ := ENNReal.toReal_ofReal hE₂

end BandSites

namespace Config

section Assign

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

/-- **The slow tails keep away from the active centers.** A point `y` of the tie-breaking set
of `j` (`H_j(y) ≥ H_k(y)`) has band distance at least `5` from the center of a site `k` with
`t̂_k ∈ [1/2, 2]` and `κ|x_j − x_k| ≥ K/2`, once `K ≥ 10 + 4e^{5·10⁵}`: otherwise
`t̂_k² e^{−10⁶} ≤ t̂_j² e^{−10⁵ t̂_j |ŷ − x̂_j|}` and `t_k |y − x_j| ≥ e^{5·10⁵}`, against
`w² e^{−w} ≤ 4`. -/
theorem five_le_of_mem_assign (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ) {j k : ι}
    (hk1 : 1 / 2 ≤ cfg.t k / κ) (hk2 : cfg.t k / κ ≤ 2)
    (hsep : Scales.K g / 2 ≤ κ * dist (cfg.x j) (cfg.x k))
    (hK : 10 + 4 * Real.exp (5 * 10 ^ 5) ≤ Scales.K g) {y : Plane} (hy : y ∈ cfg.assign j) :
    5 ≤ κ * dist y (cfg.x k) := by
  by_contra hlt
  push Not at hlt
  have hE2 : Real.exp (5 * 10 ^ 5) ^ 2 * Real.exp (-(10 ^ 6)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hE0 : 0 < Real.exp (5 * 10 ^ 5) := Real.exp_pos _
  generalize Real.exp (5 * 10 ^ 5) = E at hK hE2 hE0
  have hκ0 : κ ≠ 0 := hκ.ne'
  have htj := hb.t_pos j
  have hrk : 0 ≤ dist y (cfg.x k) := dist_nonneg
  have hrj : 0 ≤ dist y (cfg.x j) := dist_nonneg
  have h1 : cfg.t k ^ 2 * Real.exp (-(10 ^ 5 * cfg.t k * dist y (cfg.x k))) ≤
      cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * cfg.t j * dist y (cfg.x j))) := by
    have h := hb.assign_max j y hy k
    have e : ∀ (t : ℝ) (x : Plane), profile g t x y =
        Real.exp (-(1 / g)) * (t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x))) := fun t x => by
      unfold profile
      ring
    rw [e, e] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos _)
  have h2 : cfg.t k * dist y (cfg.x k) ≤ 10 := by
    have e : cfg.t k * dist y (cfg.x k) = cfg.t k / κ * (κ * dist y (cfg.x k)) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hk2 (mul_nonneg hκ.le hrk)]
  have h3 : Real.exp (-(10 ^ 6)) ≤ Real.exp (-(10 ^ 5 * cfg.t k * dist y (cfg.x k))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : Scales.K g / 2 - 5 ≤ κ * dist y (cfg.x j) := by
    have h := dist_triangle (cfg.x j) y (cfg.x k)
    rw [dist_comm (cfg.x j) y] at h
    nlinarith [mul_le_mul_of_nonneg_left h hκ.le]
  have h5 : E ≤ cfg.t k * dist y (cfg.x j) := by
    have e : cfg.t k * dist y (cfg.x j) = cfg.t k / κ * (κ * dist y (cfg.x j)) := by
      field_simp
    have h' := mul_le_mul_of_nonneg_right hk1 (mul_nonneg hκ.le hrj)
    rw [e]
    linarith
  have h6 := SlowEnv.sq_mul_exp_neg_le (w := 10 ^ 5 * cfg.t j * dist y (cfg.x j))
    (by positivity)
  have h7 : (10 ^ 5 * (cfg.t k * dist y (cfg.x j))) ^ 2 * Real.exp (-(10 ^ 6)) ≤ 4 := by
    calc (10 ^ 5 * (cfg.t k * dist y (cfg.x j))) ^ 2 * Real.exp (-(10 ^ 6))
        = (10 ^ 5 * dist y (cfg.x j)) ^ 2 * (cfg.t k ^ 2 * Real.exp (-(10 ^ 6))) := by ring
      _ ≤ (10 ^ 5 * dist y (cfg.x j)) ^ 2 *
          (cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * cfg.t j * dist y (cfg.x j)))) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h1) (sq_nonneg _)
      _ = (10 ^ 5 * cfg.t j * dist y (cfg.x j)) ^ 2 *
          Real.exp (-(10 ^ 5 * cfg.t j * dist y (cfg.x j))) := by ring
      _ ≤ 4 := h6
  have h8 : (10 ^ 5 * E) ^ 2 * Real.exp (-(10 ^ 6)) ≤
      (10 ^ 5 * (cfg.t k * dist y (cfg.x j))) ^ 2 * Real.exp (-(10 ^ 6)) :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (Real.exp_pos _).le
  have h9 : (10 ^ 5 * E) ^ 2 * Real.exp (-(10 ^ 6)) = 10 ^ 10 := by
    calc (10 ^ 5 * E) ^ 2 * Real.exp (-(10 ^ 6))
        = 10 ^ 10 * (E ^ 2 * Real.exp (-(10 ^ 6))) := by ring
      _ = 10 ^ 10 := by rw [hE2, mul_one]
  linarith

end Assign

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- **The slow supports are far from the active centers**: band distance at least `5`, for the
cores by `core_slow_far_active` and for the tails by `five_le_of_mem_assign`. -/
theorem bandSites_far_supp {c β ν c₀ CZ : ℝ} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀)
    (H : ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i))
    (hd : 2 * Scales.d₀' g ≤ 1 / 4) (hβ : 2 * Real.exp (-β / g) ≤ 1)
    (hK : 10 + 4 * Real.exp (5 * 10 ^ 5) ≤ Scales.K g) (n : ℤ)
    (k : Fin (cfg.bandSites g c₀ CZ β n).nAct) {j : ι}
    (hj : j ∈ (cfg.bandSites g c₀ CZ β n).slow) {y : Plane}
    (hy : dens ((cfg.bandSites g c₀ CZ β n).Y j) y ≠ 0) :
    5 ≤ (cfg.bandSites g c₀ CZ β n).κ *
      dist y ((cfg.bandSites g c₀ CZ β n).x ((cfg.bandSites g c₀ CZ β n).site k)) := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hE1 : 1 ≤ Real.exp (5 * 10 ^ 5) := Real.one_le_exp (by norm_num)
  have hK0 : 0 ≤ Scales.K g := by linarith
  have hslow : cfg.IsSlow g (bandMom g n) j := (Finset.mem_filter.1 hj).2
  have hpt : ∀ i, |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10 := fun i => (H i).pole_near
  have hj2 : cfg.t j / bandMom g n ≤ 2 := cfg.t_div_le_of_slow hκ hg hb hh (hpt j) hslow
  have hact : |Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n)| ≤
      2 * Scales.d₀' g := (Finset.mem_filter.1 ((cfg.bandSites g c₀ CZ β n).enum k).2).2
  obtain ⟨hk1, hk2⟩ := cfg.t_div_mem_of_active hκ hg hb hh (hpt _) hd hact
  have hne : j ≠ (cfg.bandSites g c₀ CZ β n).site k := by
    intro hjk
    have h1 : Real.log (cfg.pl g j / bandMom g n) < -(2 * Scales.d₀' g) := hslow
    rw [hjk] at h1
    linarith [(abs_le.1 hact).1]
  have hY : (cfg.bandSites g c₀ CZ β n).Y j y ≠ 0 := fun h0 => hy (by rw [dens, h0, zero_div])
  have hY' : cfg.C g j y + cfg.tail g j y ≠ 0 := hY
  show 5 ≤ bandMom g n * dist y (cfg.x ((cfg.bandSites g c₀ CZ β n).site k))
  by_cases hC : cfg.C g j y = 0
  · have htl : cfg.tail g j y ≠ 0 := by rwa [hC, zero_add] at hY'
    have hsep : Scales.K g / 2 ≤
        bandMom g n * dist (cfg.x j) (cfg.x ((cfg.bandSites g c₀ CZ β n).site k)) := by
      rw [← Config.dist_smul_band hκ]
      exact cfg.half_K_le_dist_center hh hκ hne (div_pos (hb.t_pos _) hκ)
        (div_pos (hb.t_pos _) hκ) hj2 hk2 hK0
    exact cfg.five_le_of_mem_assign hb hκ hk1 hk2 hsep hK (Set.mem_of_indicator_ne_zero htl)
  · have hcore : Config.bandScale (bandMom g n) (cfg.C g j) (bandMom g n • y) ≠ 0 := by
      show (bandMom g n ^ 2)⁻¹ * cfg.C g j ((bandMom g n)⁻¹ • bandMom g n • y) ≠ 0
      rw [inv_smul_smul₀ hκ.ne']
      exact mul_ne_zero (by positivity) hC
    have h := cfg.core_slow_far_active hh hb hκ hne hj2 hk1 hk2 hK0 hβ hcore
    rw [Config.dist_smul_band hκ] at h
    linarith

/-- **The hypotheses of one band of a configuration** for the bound of its `PᵀP` term, with
`E₁ = 144 C'` and `E₂ = C'(2250 e^{1/2} e^{−(K/2 − 1)/4} + 8πT)`, `T` the tail bound of
`SlowSplit`. -/
theorem slowBandHyp {c β ν c₀ CZ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc)
    (H : ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i))
    {C' : ℝ} (hC' : 0 ≤ C') (hF : FarFieldBounds g ν β κc.ρ κc.cξ κc.Cξ C')
    (hd : 2 * Scales.d₀' g ≤ 1 / 4) (hdρ : 34 / 10 * Scales.d₀' g < κc.ρ / 2)
    (hβ : 2 * Real.exp (-β / g) ≤ 1) (hK : 10 + 4 * Real.exp (5 * 10 ^ 5) ≤ Scales.K g)
    {Tt : ℝ} (hTt : 0 ≤ Tt) (n : ℤ)
    (hsplit : (cfg.bandSites g c₀ CZ β n).SlowSplit (Scales.K g / 2 - 1) Tt)
    (hE : (2 * Real.pi) ^ 2 * (C' * 144 * (C' * (Real.exp (1 / 2) *
      Real.exp (-((Scales.K g / 2 - 1) / 4)) * 2250 + Tt * (8 * Real.pi)))) ≤ 1) :
    (cfg.bandSites g c₀ CZ β n).SlowBandHyp κc ν β C' (Scales.d₀' g) (C' * 144)
      (C' * (Real.exp (1 / 2) * Real.exp (-((Scales.K g / 2 - 1) / 4)) * 2250 +
        Tt * (8 * Real.pi))) := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hd0 := Scales.d₀'_pos hg
  have hE1 : 1 ≤ Real.exp (5 * 10 ^ 5) := Real.one_le_exp (by norm_num)
  have hact : ∀ k, |Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n)| ≤
      2 * Scales.d₀' g := fun k => (Finset.mem_filter.1 ((cfg.bandSites g c₀ CZ β n).enum k).2).2
  have hpt : ∀ i, |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10 := fun i => (H i).pole_near
  have ht : ∀ k, 1 / 2 ≤ cfg.t ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n ∧
      cfg.t ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n ≤ 2 :=
    fun k => cfg.t_div_mem_of_active hκ hg hb hh (hpt _) hd (hact k)
  have hWm : ∀ i, Measurable ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i)) :=
    fun i => measurable_const.mul ((cfg.measurable_Y g hb i).comp (measurable_const_smul _))
  have hW0 : ∀ i y, 0 ≤ (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i) y :=
    fun i y => mul_nonneg (by positivity) (cfg.Y_nonneg g hb.V_nonneg i _)
  have hdb0 : ∀ i y, 0 ≤ dens ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i)) y :=
    fun i y => div_nonneg (hW0 i y) (integral_nonneg (hW0 i))
  refine
    { vec := cfg.bandSites_vecHyp hg hb hh hsv n
      far := hF
      C'_nonneg := hC'
      d_nonneg := hd0.le
      d_le := by linarith
      im_lt := by linarith [Real.pi_gt_three]
      site := fun k => H _
      log_t := fun k => ?_
      disk := fun k z hz => ?_
      dens_act := fun k => cfg.memLp_dens_bandScale hb hκ _
      dens_bs_meas := fun j _ => BandSmall.measurable_dens (hWm j)
      dens_bs_nonneg := fun j _ y => hdb0 j y
      dens_nonneg := fun j _ y =>
        div_nonneg (cfg.Y_nonneg g hb.V_nonneg j y) (integral_nonneg (cfg.Y_nonneg g hb.V_nonneg j))
      dens_int := fun j _ => ?_
      far_supp := fun k j hj y hy => cfg.bandSites_far_supp hg hb hh H hd hβ hK n k hj hy
      E₁_nonneg := mul_nonneg hC' (by norm_num)
      sum_env := fun j _ y _ => (cfg.bandSites g c₀ CZ β n).sum_slowEnv_le hC' (by linarith) hκ
        (R := Scales.K g / 2) (by linarith) (fun k l hkl => ?_) y
      sum_recv := fun k => (cfg.bandSites g c₀ CZ β n).sum_integral_slowEnv_le hC' (by linarith)
        hκ hTt hsplit (fun j _ => BandSmall.measurable_dens (hWm j)) (fun j _ y => hdb0 j y) k
      E_le := hE }
  · show |Real.log (cfg.t ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n)| ≤ 1
    rw [cfg.log_t_div_eq hκ hg hb hh]
    have := abs_sub (Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n))
      (Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) /
        cfg.t ((cfg.bandSites g c₀ CZ β n).site k)))
    linarith [hact k, hpt ((cfg.bandSites g c₀ CZ β n).site k)]
  · rw [siteDisk, mem_ball, (cfg.bandSites g c₀ CZ β n).pole_bs hκ, Complex.dist_eq]
    have e : (cfg.bandSites g c₀ CZ β n).κ⁻¹ *
        pole ((cfg.bandSites g c₀ CZ β n).Y ((cfg.bandSites g c₀ CZ β n).site k)) =
        cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n := by
      rw [inv_mul_eq_div]
      rfl
    rw [e]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h1 := hz.1
    have h2 := hz.2
    have h3 := abs_sub z.re (Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) /
      bandMom g n))
    linarith [hact k]
  · exact ((cfg.integrable_V_of_basic hb).mono' (cfg.measurable_Y g hb j).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (cfg.Y_nonneg g hb.V_nonneg j y)]
        exact cfg.Y_le_V g hb.V_nonneg j y)).div_const _
  · have hne : (cfg.bandSites g c₀ CZ β n).site k ≠ (cfg.bandSites g c₀ CZ β n).site l :=
      fun h => hkl ((cfg.bandSites g c₀ CZ β n).enum.injective (Subtype.ext h))
    exact cfg.half_K_le_dist_center hh hκ hne (by linarith [(ht k).1]) (by linarith [(ht l).1])
      (ht k).2 (ht l).2 (Scales.K_pos hg).le

/-- For small `g`, `(2π)² E₁ E₂ ≤ 1` with `E₁ = 144 C'` and
`E₂ = C'(2250 e^{1/2} e^{−(K/2 − 1)/4} + 8π e^{−1/(2g)} · 96(1 + 2/(10⁴K))³)`. -/
theorem eventually_slowEnv_E_le (C' : ℝ) : ∀ᶠ g in 𝓝[>] (0 : ℝ),
    (2 * Real.pi) ^ 2 * (C' * 144 * (C' * (Real.exp (1 / 2) *
      Real.exp (-((Scales.K g / 2 - 1) / 4)) * 2250 +
        Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3) *
          (8 * Real.pi)))) ≤ 1 := by
  have hinv : Tendsto (fun g : ℝ => g⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hT : Tendsto (fun g : ℝ => Real.exp (-(1 / (2 * g)))) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr fun g => ?_
    simp only [Function.comp, mul_inv, one_div]
  have hX : Tendsto (fun g : ℝ => Real.exp (-((Scales.K g / 2 - 1) / 4))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun g : ℝ => (Scales.K g / 2 - 1) / 4) (𝓝[>] 0) atTop := by
      refine ((tendsto_atTop_add_const_right _ (-1)
        (Scales.tendsto_K.atTop_div_const (by norm_num : (0 : ℝ) < 2))).atTop_div_const
        (by norm_num : (0 : ℝ) < 4)).congr fun g => ?_
      ring
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have hM0 : 0 ≤ (2 * Real.pi) ^ 2 * 144 * C' ^ 2 := by positivity
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), (2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (Real.exp (1 / 2) * 2250) *
      Real.exp (-((Scales.K g / 2 - 1) / 4)) ≤ 1 / 2 := by
    have h := hX.const_mul ((2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (Real.exp (1 / 2) * 2250))
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), (2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (768 * (8 * Real.pi)) *
      Real.exp (-(1 / (2 * g))) ≤ 1 / 2 := by
    have h := hT.const_mul ((2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (768 * (8 * Real.pi)))
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h1, h2, Scales.tendsto_K.eventually_ge_atTop 1] with g hg1 hg2 hK1
  have hK0 : 0 < 10 ^ 4 * Scales.K g := by positivity
  have hq0 : 0 ≤ 2 / (10 ^ 4 * Scales.K g) := (div_pos two_pos hK0).le
  have hq1 : 2 / (10 ^ 4 * Scales.K g) ≤ 1 := by
    rw [div_le_one hK0]
    linarith
  have hP : 96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3 ≤ 768 := by
    have : (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3 ≤ 2 ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  calc (2 * Real.pi) ^ 2 * (C' * 144 * (C' * (Real.exp (1 / 2) *
        Real.exp (-((Scales.K g / 2 - 1) / 4)) * 2250 +
          Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3) *
            (8 * Real.pi))))
      = (2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (Real.exp (1 / 2) * 2250) *
            Real.exp (-((Scales.K g / 2 - 1) / 4)) +
          (2 * Real.pi) ^ 2 * 144 * C' ^ 2 *
            (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3 * (8 * Real.pi)) *
            Real.exp (-(1 / (2 * g))) := by ring
    _ ≤ (2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (Real.exp (1 / 2) * 2250) *
            Real.exp (-((Scales.K g / 2 - 1) / 4)) +
          (2 * Real.pi) ^ 2 * 144 * C' ^ 2 * (768 * (8 * Real.pi)) *
            Real.exp (-(1 / (2 * g))) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ hM0) (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hg1 hg2
    _ = 1 := by norm_num

/-- **The envelope of the active fields on the slow supports of a band**, the content of
`Config.eventually_slowEnvHyp`: `SlowEnvHyp` with the envelope `slowEnv C' d`, `C'` the constant
of (F1). -/
theorem eventually_slowEnvHyp_main : ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts,
    0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ, ∃ E₁ E₂ : ℝ,
        (cfg.bandSites g c₀ CZ β n).SlowEnvHyp κc (Scales.d₀' g)
          ((cfg.bandSites g c₀ CZ β n).slowEnv C₀ (Scales.d₀' g)) E₁ E₂ := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C', hC', hfar⟩ := eventually_farFieldBounds hρ hρ1 hβ hcξ hCξ
  refine ⟨C', hC', fun ν c₀ CZ hν hν2 _ _ => ?_⟩
  filter_upwards [hfar ν hν hν2, Config.siteHyp c β ν c₀ hc,
    BandSmallDens.slowSplit c β ν c₀ CZ hc hβ hν hν2, BandSmallDens.eventually_small hβ,
    BandSiteFacts.eventually_d₀'_le (show (0 : ℝ) < κc.ρ / 8 by positivity),
    Scales.tendsto_K.eventually_ge_atTop (10 + 4 * Real.exp (5 * 10 ^ 5)),
    eventually_slowEnv_E_le C', self_mem_nhdsWithin] with g hF hsite hsplit hsm hdρ hK hE hg
  have hg : 0 < g := hg
  obtain ⟨hβg, -, hd, -⟩ := hsm
  intro ι _ cfg hb hh hsv n
  have hK0 : 0 < 10 ^ 4 * Scales.K g := mul_pos (by norm_num) (Scales.K_pos hg)
  have hTt : 0 ≤ Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3) :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (pow_nonneg (by linarith [(div_pos two_pos hK0).le]) 3))
  exact ⟨_, _, (cfg.slowBandHyp hg hb hh hsv (hsite ι cfg hb hh) hC'.le hF hd (by linarith)
    (by linarith) hK hTt n (hsplit ι cfg hb hh n) hE).toEnvHyp⟩

end Config

end LTSmallExp.Comparison
