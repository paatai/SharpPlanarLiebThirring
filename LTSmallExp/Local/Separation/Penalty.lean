import LTSmallExp.Local.Separation.PenaltyCost
import LTSmallExp.Local.Separation.Cluster.Config

/-!
# The rank-one penalty (paper, lines 882–941)

Plan: `docs/blueprint/local-separation.md` §1, steps 4–7. For a configuration with cluster bounds
let `J` be the sites of the closed disk of radius `r₀` about `c`, `m = |J|`, `κ = ε/r₀`
(`ε = T'^{-40}`). For `b` supported on `J` let `ξ_b = dropPen g b Z x J (bbᵗ)`, the drop in (drop)
with the penalty `2g|⟨w, ·⟩|²`, `w = (4πg)^{-1/2} Σ_J b_l √C_l`, subtracted before imposing
neutrality.

* `realref`, `lost` and `kappa_psd` (lines 888–899) are in `Separation/Realref.lean`;
* `resForm_herglotz` (lines 908–929) is in `Separation/ResForm.lean`;
* the cost `Π ≤ 1/10` of the penalty `(1 - T'^{-2}) bbᵗ` below `k₀` (lines 897–937) is
  `penCost_le` in `Separation/PenaltyCost.lean`;
* `rank_one_penalty`: the configuration and the cluster bounds are incompatible (lines 930–941):
  with `a = B_ll`, `b = B e_l/√a`, the penalty `(1 - T'^{-2}) bbᵗ` costs at most
  `e^{-3} + O(g T'^{-24})` below `k₀`, but `A[e_l - e_i] - (1 - T'^{-2}) a ≤ -𝔡/2 + C`
  contradicts (spat).
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)
open LTFixedRank.Exps (r)

/-- **The rank-one penalty** (lines 930–941): a configuration with cluster bounds contradicts
(spat). -/
theorem rank_one_penalty : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ C : ℝ, ∃ ν₀ C₀ : ℝ, 0 < ν₀ ∧ 0 < C₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ → ¬ ClusterBounds g b C Z x i j c r₀ := by
  intro b csep hb hcsep C
  obtain ⟨ν₁, hν₁, hspat⟩ := spat b csep hb hcsep (1 / 10) (by norm_num)
  obtain ⟨ν₂, hν₂, hpen⟩ := penCost_le b csep hb hcsep C
  have hC₀ : (0 : ℝ) < 10 * (|C| + 10) := by positivity
  refine ⟨min ν₁ ν₂, 10 * (|C| + 10), lt_min hν₁ hν₂, hC₀, fun ν hν hνν₀ => ?_⟩
  filter_upwards [hspat ν hν (hνν₀.trans (min_le_left _ _)),
    hpen ν hν (hνν₀.trans (min_le_right _ _)) _ hC₀.le, eventually_le_sepT 100]
    with g hspatg hpeng hX
  intro n Cs lam ε Z m x hH i j c r₀ hcfg hCB
  have hX0 : 0 < sepT g := by linarith
  have hlogX : 1 ≤ Real.log (sepT g) := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hT : Scales.T g = 1000 * sepT g := T_eq_sepT g
  have hsep := hH.cores.sep
  have hd : 0 < dist (x i) (x j) := hcsep.trans_le (hsep i j hcfg.ne.symm)
  have hp : 0 < poleAt g b Z x i := hH.cores.pole_pos i
  have h𝔑 : 8 ≤ annRatio g := by
    have : sepT g ≤ sepT g ^ 80 := by
      calc sepT g = sepT g ^ 1 := (pow_one _).symm
        _ ≤ sepT g ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    unfold annRatio
    linarith
  have h𝔡big : 10 * (|C| + 10) < deficit g b Z x i j := by
    have h1 := hcfg.deficit_gt
    have h2 : 1 ≤ Real.log (sepT g) ^ 2 := one_le_pow₀ hlogX
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₀.le]
  have hG := Cluster.geom_of_config hcfg hd hp h𝔑 (by linarith)
  have hr₀ := hG.r₀_pos
  have hcJ : c ∈ sitesNear x (x c) r₀ := by
    simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and, dist_self]
    exact hr₀.le
  have hiJ : i ∉ sitesNear x (x c) r₀ := hG.not_mem
  have hci : c ≠ i := fun h => hiJ (h ▸ hcJ)
  have hfar : 3 * dist (x i) (x j) ≤ Real.exp (Scales.T g / 1000) := by
    have h1 := hcfg.close
    have h2 : Real.exp (8 * sepT g / 10) ≤ Real.exp (sepT g) := Real.exp_le_exp.2 (by linarith)
    show 3 * dist (x i) (x j) ≤ Real.exp (sepT g)
    linarith
  /- The diagonal entry `a = σ_c + L` of `M(κ/2)`, `L = log r₀ + 40 log T' + log 2`. -/
  have hε0 : 0 < clusterEps g := by unfold clusterEps; positivity
  set L := Real.log r₀ + 40 * Real.log (sepT g) + Real.log 2 with hL
  have ha_eq : markMat (markAt g b Z x) x (clusterEps g / r₀ / 2) c c = markAt g b Z x c + L := by
    simp only [markMat, Trace.markMatrix, Trace.yukawaMatrix, Matrix.of_apply, ite_true]
    rw [Real.log_div (div_pos hε0 hr₀).ne' (by norm_num), Real.log_div hε0.ne' hr₀.ne', clusterEps,
      Real.log_inv, Real.log_pow, hL]
    push_cast
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha_pos : 0 < markMat (markAt g b Z x) x (clusterEps g / r₀ / 2) c c := by
    have hdiag := hCB.diag_ge c hcJ
    have := le_abs_self C
    rw [ha_eq, hL]
    linarith
  set a := markMat (markAt g b Z x) x (clusterEps g / r₀ / 2) c c with ha_def
  /- The penalty `B' = (1 - δ) bbᵗ`, `δ = T'^{-2}`, and the test vector `v = e_c - e_i`. -/
  set bv := penVec g b Z x (sitesNear x (x c) r₀) (clusterEps g / r₀) c with hbv
  have hbc : bv c = Real.sqrt a := penVec_self hcJ ha_pos
  have hbi : bv i = 0 := penVec_of_notMem hiJ
  have hbvJ : ∀ l, bv l ≠ 0 → l ∈ sitesNear x (x c) r₀ := fun l hl => by
    by_contra h
    exact hl (penVec_of_notMem h)
  set δ := (sepT g ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set B' := (1 - δ) • vecMulVec bv bv with hB'
  have hB'psd : B'.PosSemidef := by
    have h := posSemidef_vecMulVec_self_star bv
    rw [star_trivial] at h
    exact h.smul (by linarith)
  have hB'supp : ∀ i' j', B' i' j' ≠ 0 → dist (x i') (x i) ≤ Real.exp (Scales.T g / 1000) ∧
      dist (x j') (x i) ≤ Real.exp (Scales.T g / 1000) := by
    intro i' j' h
    simp only [hB', Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h
    have h1 : bv i' ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have h2 : bv j' ≠ 0 := fun h0 => h (by rw [h0]; ring)
    exact ⟨(hG.near i' (hbvJ i' h1)).trans hfar, (hG.near j' (hbvJ j' h2)).trans hfar⟩
  set v : Fin m → ℝ := Pi.single c 1 - Pi.single i 1 with hv
  have hvsum : ∑ l, v l = 0 := by simp [hv, Finset.sum_sub_distrib]
  have hvsupp : ∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp (Scales.T g / 1000) := by
    intro l hl
    by_cases hli : l = i
    · rw [hli, dist_self]
      exact (Real.exp_pos _).le
    · have hlc : l = c := by
        by_contra hlc
        exact hl (by simp [hv, hli, hlc])
      rw [hlc]
      exact (hG.near c hcJ).trans hfar
  have hvne : v ≠ 0 := by
    intro h
    have := congrFun h c
    simp [hv, hci] at this
  have hvv : v ⬝ᵥ v = 2 := by
    simp [hv, dotProduct_sub, hci, Ne.symm hci]
    norm_num
  have hquad : ∀ A : Matrix (Fin m) (Fin m) ℝ,
      v ⬝ᵥ (A *ᵥ v) = A c c - A c i - A i c + A i i := by
    intro A
    simp [hv, mulVec_sub, dotProduct_sub]
    ring
  have hD : 0 < ‖x c - x i‖ := by
    rw [← dist_eq_norm, dist_comm]
    linarith [hG.half_le]
  have hval : v ⬝ᵥ ((staticMat (markAt g b Z x) x - B') *ᵥ v) =
      markAt g b Z x c + markAt g b Z x i - 2 * Real.log (cB / ‖x c - x i‖) - (1 - δ) * a := by
    rw [hquad]
    have hic : ‖x i - x c‖ = ‖x c - x i‖ := norm_sub_rev _ _
    simp only [Matrix.sub_apply, hB', Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, staticMat,
      Matrix.of_apply, hci, Ne.symm hci, ite_true, ite_false, hic, hbc, hbi]
    rw [Real.mul_self_sqrt ha_pos.le]
    ring
  /- `(A - B')[v] ≤ -𝔡/2 + 2 ≤ -2`. -/
  have hσc : markAt g b Z x c ≤ 0 :=
    Real.log_nonpos (hH.cores.pole_pos c).le (hH.cores.pole_le_one c)
  have hσi := hG.mark_eq
  have hlogD : Real.log ‖x c - x i‖ ≤ Real.log (3 / 2) + Real.log (dist (x i) (x j)) := by
    rw [← Real.log_mul (by norm_num) hd.ne']
    refine Real.log_le_log hD ?_
    rw [← dist_eq_norm, dist_comm]
    linarith [hG.le_three_halves]
  have hL_lo : Real.log (dist (x i) (x j)) - deficit g b Z x i j / 2 +
      40 * Real.log (sepT g) + Real.log 2 ≤ L := by
    rw [hL]
    linarith [hG.log_le]
  have hL_hi : L ≤ sepT g ^ 2 := by
    have h1 : Real.log r₀ ≤ 8 * sepT g / 10 := by
      have hr₀le : r₀ ≤ Real.exp (8 * sepT g / 10) := by
        have := hG.eight_mul_le
        have := hcfg.close
        have := Real.exp_pos (8 * sepT g / 10)
        linarith
      have := Real.log_le_log hr₀ hr₀le
      rwa [Real.log_exp] at this
    have h2 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h3 : Real.log (sepT g) ≤ sepT g := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
    have h4 : 100 * sepT g ≤ sepT g ^ 2 := by nlinarith
    rw [hL]
    linarith
  have hδL : δ * L ≤ 1 := by
    rw [hδ, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hL_hi
  have hδσ : δ * markAt g b Z x c ≤ 0 := by nlinarith
  have hcB : 0 ≤ Real.log cB := by
    unfold cB
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have := Real.eulerMascheroniConstant_lt_two_thirds
    have := Real.log_two_gt_d9
    linarith
  have hlog32 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hneg : v ⬝ᵥ ((staticMat (markAt g b Z x) x - B') *ᵥ v) ≤
      -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v)) := by
    have hexp : Real.exp (-(Scales.T g / 50)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [hT]; linarith)
    have e1 : (1 - δ) * a = markAt g b Z x c + L - δ * markAt g b Z x c - δ * L := by
      rw [ha_eq]
      ring
    rw [hval, hvv, Real.log_div Cluster.cB_pos.ne' hD.ne', e1]
    linarith
  /- (spat) against `Π(B') ≤ 1/10`. -/
  have hPi : penCost g n b Z x B' (Real.exp (-(25 * Scales.T g))) ≤ 1 / 10 :=
    hpeng n Cs lam ε Z m x hH i j c r₀ hcfg hCB ha_pos
  have hsp : 1 ≤ (1 + 1 / 10) * penCost g n b Z x B' (Real.exp (-(25 * Scales.T g))) + 1 / 10 :=
    hspatg n Cs lam ε Z m x hH i B' v hB'psd hB'supp hvsum hvsupp hvne hneg
  linarith

end LTSmallExp.Local
