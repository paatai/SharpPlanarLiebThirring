import LTSmallExp.Comparison.Cubes.BqLocalAux

/-!
# Localization of the columns on annuli

(paper, lines 1404–1410.) Columns `U_k ∈ L²` with centres `x_k` at mutual distances at least
`1/2` split into the pieces `f_{k,m} = χ_m(· − x_k) U_k` (`pieceFn`) on the annuli
`m − 1/2 ≤ |y − x_k| ≤ m + 1` (`ann`). Then

* `Σ_{m<M} B_q f_{k,m} → B_q U_k` as `M → ∞`: the partial sums are `cutR (M − 1) U_k → U_k`
  in `L²` (dominated convergence, `|cutR| ≤ 1`, `cutR → 1`), and `B_q` is bounded
  (`‖B_q h‖ ≤ ‖√q h‖`, `norm_bqVec_le`);
* if each piece has a Lipschitz competitor `w_{k,m}` with compact support vanishing off the annulus
  and cost `‖w‖² + Σ_j ‖∂_j w‖² + ∫ q |f_{k,m} − w|² ≤ D_{k,m}`, then for every `m`,
  `‖Σ_k c_k B_q f_{k,m}‖² ≤ (4m + 5)² Σ_k |c_k|² D_{k,m}`: `norm_bqVec_sum_sq_le` with the sets
  `ann (x k) m`, the weak derivatives of `hasWeakDeriv_of_lipschitz`, and the overlap count
  `(1 + 2(m + 1)/(1/2))² = (4m + 5)²` of the packing bound `card_le_of_sep` (the centres `x_k`
  with `y ∈ ann (x k) m` lie in `closedBall y (m + 1)`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

open LTFixedRank (L2C)

/-- **Localization of the columns on annuli** (paper, lines 1404–1410). -/
theorem bqVec_pieces {N : ℕ} {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : BddAbove (Set.range q)) (x : Fin N → Plane)
    (hsep : ∀ k l, k ≠ l → 1 / 2 ≤ dist (x k) (x l)) (U : Fin N → Plane → ℂ)
    (hU : ∀ k, MemLp (U k) 2) (D : Fin N → ℕ → ℝ)
    (hw : ∀ k m, ∃ w : Plane → ℂ, (∃ K, LipschitzWith K w) ∧ HasCompactSupport w ∧
      (∀ y, y ∉ ann (x k) m → w y = 0) ∧
      (∫ y, ‖w y‖ ^ 2) + (∑ j : Fin 2, ∫ y, ‖pd w j y‖ ^ 2) +
        ∫ y, q y * ‖pieceFn (x k) (U k) m y - w y‖ ^ 2 ≤ D k m) :
    (∀ k, Tendsto (fun M => ∑ m ∈ Finset.range M,
        FastF.bqVec q (toL2CFun (pieceFn (x k) (U k) m))) atTop
      (𝓝 (FastF.bqVec q (toL2CFun (U k))))) ∧
    ∀ (m : ℕ) (c : Fin N → ℂ),
      ‖∑ k, c k • FastF.bqVec q (toL2CFun (pieceFn (x k) (U k) m))‖ ^ 2 ≤
        (4 * (m : ℝ) + 5) ^ 2 * ∑ k, ‖c k‖ ^ 2 * D k m := by
  have hpm : ∀ (k : Fin N) (m : ℕ), MemLp (pieceFn (x k) (U k) m) 2 := fun k m =>
    LocalAux.memLp_smul (lipschitzWith_piece (x k) m).continuous (piece_nonneg (x k) m)
      (piece_le_one (x k) m) (hU k)
  refine ⟨fun k => ?_, fun m c => ?_⟩
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1),
        FastF.bqVec q (toL2CFun (pieceFn (x k) (U k) m)) =
          LocalAux.bqVecL q (toL2CFun fun y => cutR (x k) M y • U k y) := fun M => by
      have e : ∀ y, ∑ m ∈ Finset.range (M + 1), pieceFn (x k) (U k) m y =
          cutR (x k) M y • U k y := fun y => by
        simp only [pieceFn, ← Finset.sum_smul, sum_piece]
      rw [show (∑ m ∈ Finset.range (M + 1), FastF.bqVec q (toL2CFun (pieceFn (x k) (U k) m))) =
          LocalAux.bqVecL q (∑ m ∈ Finset.range (M + 1), toL2CFun (pieceFn (x k) (U k) m)) from
          (map_sum (LocalAux.bqVecL q) _ _).symm,
        LocalAux.toL2CFun_sum _ fun m _ => hpm k m]
      simp only [e]
    refine (Filter.tendsto_add_atTop_iff_nat 1).1 ?_
    exact (((LocalAux.bqVecL q).continuous.tendsto _).comp
      (LocalAux.tendsto_toL2CFun_cutR (x k) (hU k))).congr fun M => (hsum M).symm
  · choose wf hwf using fun k => hw k m
    choose K hK using fun k => (hwf k).1
    have hwc : ∀ k, HasCompactSupport (wf k) := fun k => (hwf k).2.1
    have hw0 : ∀ k y, y ∉ ann (x k) m → wf k y = 0 := fun k => (hwf k).2.2.1
    have hwL : ∀ k, MemLp (wf k) 2 := fun k => memLp_of_lipschitz (hK k) (hwc k)
    have hdL : ∀ k j, MemLp (pd (wf k) j) 2 := fun k j =>
      memLp_pd_of_lipschitz (hK k) (hwc k) j
    have hwd : ∀ k j, HasWeakDeriv j (toL2CFun (wf k)) (toL2CFun (pd (wf k) j)) :=
      fun k j => by
        rw [LocalAux.toL2CFun_eq (hwL k), LocalAux.toL2CFun_eq (hdL k j)]
        exact hasWeakDeriv_of_lipschitz (hK k) (hwc k) j
    rw [sum_smul_bqVec q (fun k => toL2CFun (pieceFn (x k) (U k) m)) c]
    refine (norm_bqVec_sum_sq_le q c (fun k => toL2CFun (pieceFn (x k) (U k) m))
      (fun k => toL2CFun (wf k)) (fun k j => toL2CFun (pd (wf k) j)) hwd
      (fun k => ann (x k) m) (M := (4 * (m : ℝ) + 5) ^ 2) (fun y => ?_) (fun k => ?_)
      (fun k j => ?_) (fun k => ?_)).trans ?_
    · classical
      refine (card_le_of_sep _ x y (ρ := (m : ℝ) + 1) (s := 1 / 2) (by norm_num)
        (fun i hi => ?_) (fun i _ j _ hij => hsep i j hij)).trans (le_of_eq (by ring))
      rw [dist_comm]
      exact (Finset.mem_filter.1 hi).2.2
    · filter_upwards [LocalAux.coeFn_toL2CFun (hwL k)] with y hy hyS
      rw [hy, hw0 k y hyS]
    · filter_upwards [LocalAux.coeFn_toL2CFun (hdL k j)] with y hy hyS
      rw [hy, pd, fderiv_eq_zero_of_notMem_tsupport
        (fun h => hyS (tsupport_subset_annulus (hw0 k) h))]
      rfl
    · filter_upwards [Lp.coeFn_sub (sqrtMulC q (toL2CFun (pieceFn (x k) (U k) m)))
          (sqrtMulC q (toL2CFun (wf k))),
        LocalAux.coeFn_sqrtMulC hqm hqb (toL2CFun (pieceFn (x k) (U k) m)),
        LocalAux.coeFn_sqrtMulC hqm hqb (toL2CFun (wf k)),
        LocalAux.coeFn_toL2CFun (hpm k m), LocalAux.coeFn_toL2CFun (hwL k)]
        with y h1 h2 h3 h4 h5 hyS
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, pieceFn_eq_zero hyS, hw0 k y hyS, mul_zero,
        sub_zero]
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
      have e : ∫ y, q y * ‖((toL2CFun (pieceFn (x k) (U k) m) - toL2CFun (wf k) : L2C) :
          Plane → ℂ) y‖ ^ 2 = ∫ y, q y * ‖pieceFn (x k) (U k) m y - wf k y‖ ^ 2 :=
        integral_congr_ae (by
          filter_upwards [Lp.coeFn_sub (toL2CFun (pieceFn (x k) (U k) m)) (toL2CFun (wf k)),
            LocalAux.coeFn_toL2CFun (hpm k m), LocalAux.coeFn_toL2CFun (hwL k)] with y h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3])
      rw [← map_sub, LocalAux.norm_sqrtMulC_sq hqm hq0 hqb, e,
        LocalAux.norm_toL2CFun_sq (hwL k), LocalAux.norm_toL2CFun_sq (hdL k 0),
        LocalAux.norm_toL2CFun_sq (hdL k 1)]
      have hD := (hwf k).2.2.2
      rw [Fin.sum_univ_two] at hD
      linarith

end LTSmallExp.Comparison.CubesBq
