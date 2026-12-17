import LTSmallExp.Local.Matrix.Iteration.Counts
import LTSmallExp.Local.Matrix.Iteration.Quantities

/-!
# Rows of the strip (paper, lines 779–784)

Blueprint `local-iteration.md` §5, step 2.

* `Hyp.pole_rpow_eq`, `Hyp.one_le_pole_rpow_add`, `Hyp.exp_raisedMark_le`: `p_i^r = e^{rσ_i}`,
  `1 ≤ p_i^r + 2ν` (since `g|σ_i| ≤ ν`), and `e^{r s̄_i} ≤ p_i^r + 2ν 1_{σ_i < -20T}`: a row paid
  at cost one, or a raised mark, costs at most `2ν`;
* `remove_site_le_one`: deleting one site costs at most `1` in `k₀^r + ∫_{(k₀,1]} d(k^r)`;
* `strip_err_le`: the error of (strip) for a row with `v_i = p_i d_i` is at most
  `C g T⁴ e^{-2v_i}/(1 + v_i)²`, up to `3 g e^{-10T}` (exponentially small for `v_i > 10T`);
* `exists_strip_le`: among `N` disjoint strips one carries at most a fraction `1/N` of a weight on
  `J(2R)`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

variable {m : ℕ}

section Hyp

variable {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

/-- `p_i^r = e^{r σ_i}`. -/
theorem Hyp.pole_rpow_eq (H : Hyp g ν b csep n Cs lam ε Z m x) (i : Fin m) :
    poleAt g b Z x i ^ r g = Real.exp (r g * markAt g b Z x i) := by
  have hp : 0 < poleAt g b Z x i := H.cores.pole_pos i
  rw [Real.rpow_def_of_pos hp, mul_comm]
  rfl

/-- `1 ≤ p_i^r + 2ν`, since `g |σ_i| ≤ ν`. -/
theorem Hyp.one_le_pole_rpow_add (H : Hyp g ν b csep n Cs lam ε Z m x) (hg : 0 ≤ g)
    (i : Fin m) : 1 ≤ poleAt g b Z x i ^ r g + 2 * ν := by
  rw [H.pole_rpow_eq i]
  have h1 := Real.add_one_le_exp (r g * markAt g b Z x i)
  have h2 : g * |markAt g b Z x i| ≤ ν := H.cores.log_pole i
  have h3 : g * (-|markAt g b Z x i|) ≤ g * markAt g b Z x i :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) hg
  have hr : r g = 2 * g := rfl
  rw [hr] at h1 ⊢
  linarith

/-- `e^{r s̄_i} ≤ p_i^r + 2ν 1_{σ_i < -20T}`. -/
theorem Hyp.exp_raisedMark_le (H : Hyp g ν b csep n Cs lam ε Z m x) (hg : 0 < g) (i : Fin m) :
    Real.exp (r g * raisedMark g b Z x i) ≤ poleAt g b Z x i ^ r g +
      2 * ν * (if markAt g b Z x i < -(20 * Scales.T g) then 1 else 0) := by
  by_cases h : markAt g b Z x i < -(20 * Scales.T g)
  · simp only [h, ite_true, mul_one]
    have h1 : raisedMark g b Z x i = -(20 * Scales.T g) := max_eq_right h.le
    rw [h1]
    have h2 : Real.exp (r g * -(20 * Scales.T g)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have := LTFixedRank.Exps.r_pos hg
      have := Scales.T_pos hg
      nlinarith
    linarith [H.one_le_pole_rpow_add hg.le i]
  · simp only [h, ite_false, mul_zero, add_zero]
    rw [H.pole_rpow_eq i, show raisedMark g b Z x i = markAt g b Z x i from
      max_eq_left (not_lt.1 h)]

end Hyp

/-- Deleting one site costs at most `1` in `k₀^ρ + ∫_{(k₀,1]} d(k^ρ)`. -/
theorem remove_site_le_one {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane)
    (K : Finset ι) (i : ι) {ρ k₀ : ℝ} (hρ : 0 < ρ) (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ 1) :
    k₀ ^ ρ + dkr ρ (fun k => subIdx (markMat s x k) K - subIdx (markMat s x k) (K.erase i))
      k₀ 1 ≤ 1 := by
  have hint : MeasureTheory.IntegrableOn (fun k => (subIdx (markMat s x k) K -
      subIdx (markMat s x k) (K.erase i)) * (ρ * k ^ (ρ - 1))) (Set.Ioc k₀ 1) :=
    ((integrableOn_dkr_subIdx_markMat s x K hk₀ 1).sub
      (integrableOn_dkr_subIdx_markMat s x (K.erase i) hk₀ 1)).congr_fun
      (fun k _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have h := dkr_le_one_sub hρ hk₀ hk₁ hint fun k _ => by
    have := subIdx_le_subIdx_erase_add_one (markMat_isHermitian s x k) K i
    linarith
  linarith

/-- The error of (strip) for a row: for `v ≥ 0` and `T ≥ 1`,
`g (T + (1 + v)²) e^{-2v} ≤ 14762 g T⁴ e^{-2v}/(1 + v)² + 3 g e^{-10T}`. -/
theorem strip_err_le {g T v : ℝ} (hg : 0 ≤ g) (hT : 1 ≤ T) (hv : 0 ≤ v) :
    g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) ≤
      14762 * g * T ^ 4 * (Real.exp (-(2 * v)) / (1 + v) ^ 2) +
        3 * g * Real.exp (-(10 * T)) := by
  have hY : 0 < (1 + v) ^ 2 := by positivity
  have hE : 0 ≤ Real.exp (-(2 * v)) / (1 + v) ^ 2 := by positivity
  have h6 : 0 ≤ 3 * g * Real.exp (-(10 * T)) := by positivity
  rcases le_or_gt v (10 * T) with hv10 | hv10
  · have h1 : (1 + v) ^ 2 ≤ 121 * T ^ 2 := by nlinarith
    have h2 : T + (1 + v) ^ 2 ≤ 122 * T ^ 2 := by nlinarith
    have h4 : (T + (1 + v) ^ 2) * (1 + v) ^ 2 ≤ 14762 * T ^ 4 :=
      calc (T + (1 + v) ^ 2) * (1 + v) ^ 2 ≤ (122 * T ^ 2) * (121 * T ^ 2) :=
            mul_le_mul h2 h1 hY.le (by positivity)
        _ = 14762 * T ^ 4 := by ring
    have h3 : g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) =
        g * ((T + (1 + v) ^ 2) * (1 + v) ^ 2) * (Real.exp (-(2 * v)) / (1 + v) ^ 2) := by
      field_simp
    have h5 : g * ((T + (1 + v) ^ 2) * (1 + v) ^ 2) * (Real.exp (-(2 * v)) / (1 + v) ^ 2) ≤
        g * (14762 * T ^ 4) * (Real.exp (-(2 * v)) / (1 + v) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hg) hE
    rw [h3]
    linarith
  · have h1 : (1 + v) ^ 2 ≤ 2 * Real.exp v := by
      have := Real.quadratic_le_exp_of_nonneg hv
      nlinarith
    have h2 : T ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have h3 : (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) ≤ 3 * Real.exp (-v) := by
      have he : Real.exp v * Real.exp (-(2 * v)) = Real.exp (-v) := by
        rw [← Real.exp_add]; ring_nf
      have := mul_le_mul_of_nonneg_right (by linarith : T + (1 + v) ^ 2 ≤ 3 * Real.exp v)
        (Real.exp_pos (-(2 * v))).le
      linarith
    have h4 : Real.exp (-v) ≤ Real.exp (-(10 * T)) := Real.exp_le_exp.2 (by linarith)
    have h5 : 0 ≤ 14762 * g * T ^ 4 * (Real.exp (-(2 * v)) / (1 + v) ^ 2) := by positivity
    have h7 : g * ((T + (1 + v) ^ 2) * Real.exp (-(2 * v))) ≤ g * (3 * Real.exp (-(10 * T))) :=
      mul_le_mul_of_nonneg_left (h3.trans (by linarith)) hg
    have h8 : g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) =
        g * ((T + (1 + v) ^ 2) * Real.exp (-(2 * v))) := by ring
    rw [h8]
    linarith

/-- **Choice of the strip** (line 783): among the strips
`(1 + (k - 1)/N) R < |x_i - c| ≤ (1 + k/N) R`, `1 ≤ k ≤ N`, one carries at most a fraction `1/N`
of a nonnegative weight on `J(2R)`. -/
theorem exists_strip_le (x : Fin m → Plane) (c : Plane) {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hN : 0 < N) (G : Finset (Fin m)) (hG : G ⊆ sitesNear x c (2 * R)) (e : Fin m → ℝ)
    (he : ∀ i ∈ G, 0 ≤ e i) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧
      ∑ i ∈ (sitesNear x c ((1 + (k : ℝ) / N) * R) \
          sitesNear x c ((1 + ((k : ℝ) - 1) / N) * R)) ∩ G, e i ≤ (∑ i ∈ G, e i) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set κ : Fin m → ℕ := fun i => ⌈(N : ℝ) * (dist (x i) c / R - 1)⌉₊ with hκ
  have hmaps : ∀ i ∈ G, κ i ∈ Finset.range (N + 1) := by
    intro i hi
    have h2 : dist (x i) c ≤ 2 * R := by
      have := hG hi
      simpa [sitesNear] using this
    have h3 : dist (x i) c / R ≤ 2 := (div_le_iff₀ hR).2 (by linarith)
    have h4 : (N : ℝ) * (dist (x i) c / R - 1) ≤ N := by
      have := mul_le_mul_of_nonneg_left (by linarith : dist (x i) c / R - 1 ≤ 1) hNpos.le
      linarith
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_le.2 h4))
  set F : ℕ → ℝ := fun k => ∑ i ∈ G with κ i = k, e i with hF
  have hfib : ∑ k ∈ Finset.range (N + 1), F k = ∑ i ∈ G, e i :=
    Finset.sum_fiberwise_of_maps_to hmaps e
  have hF0 : ∀ k, 0 ≤ F k := fun k =>
    Finset.sum_nonneg fun i hi => he i (Finset.mem_filter.1 hi).1
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2)
  have hle : ∑ k ∈ Finset.Icc 1 N, F k ≤ ∑ k ∈ Finset.Icc 1 N, (∑ i ∈ G, e i) / N := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_div_cancel₀ _ hNpos.ne', ← hfib]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hF0 k
  obtain ⟨k, hk, hkle⟩ := Finset.exists_le_of_sum_le
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩ hle
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.1 hk
  refine ⟨k, hk1, hkN, le_trans ?_ hkle⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
    fun i hi _ => he i (Finset.mem_filter.1 hi).1
  obtain ⟨hi1, hiG⟩ := Finset.mem_inter.1 hi
  obtain ⟨hi2, hi3⟩ := Finset.mem_sdiff.1 hi1
  simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi2 hi3
  refine Finset.mem_filter.2 ⟨hiG, ?_⟩
  rw [hκ]
  refine (Nat.ceil_eq_iff (by omega)).2 ⟨?_, ?_⟩
  · rw [Nat.cast_sub hk1, Nat.cast_one]
    have h1 : 1 + ((k : ℝ) - 1) / N < dist (x i) c / R := (lt_div_iff₀ hR).2 hi3
    have e1 : (N : ℝ) * (((k : ℝ) - 1) / N) = (k : ℝ) - 1 := by field_simp
    calc (k : ℝ) - 1 = N * (((k : ℝ) - 1) / N) := e1.symm
      _ < N * (dist (x i) c / R - 1) := mul_lt_mul_of_pos_left (by linarith) hNpos
  · have h2 : dist (x i) c / R ≤ 1 + (k : ℝ) / N := (div_le_iff₀ hR).2 hi2
    have e2 : (N : ℝ) * ((k : ℝ) / N) = k := by field_simp
    calc (N : ℝ) * (dist (x i) c / R - 1) ≤ N * ((k : ℝ) / N) :=
          mul_le_mul_of_nonneg_left (by linarith) hNpos.le
      _ = k := e2

end LTSmallExp.Local
