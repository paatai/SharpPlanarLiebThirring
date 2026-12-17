import LTFixedRank.Screen.Joining.FieldTools
import LTFixedRank.Screen.Component
import LTFixedRank.Spectral.Resolvent.Kernel
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# Wells at a fixed configuration and their kernel identities

Finitely many wells `W_i` (bounded, admissible, supported in `closedBall (x₀ i) (A i)`), with `-1`
off the spectrum of each well and of their sum. Write `Γ = Γ_1^{ΣW}`, `Γ_j = Γ_1^{W_j}`,
`T_j = Σ_{l ≠ j} W_l`. The identities used by the scattering argument, in "for a.e. `y`, for a.e.
`x`" form:

* `ae_free_identity`: `Γ(x,y) = G(x - y) + ∫ G(x - z) W(z) Γ(z,y) dz`, the integrand integrable;
* `ae_well_identity`: `Γ(x,y) = Γ_j(x,y) + ∫ Γ_j(x,w) T_j(w) Γ(w,y) dw`, integrable;
* `ae_single_identity`: for a.e. `x`, for a.e. `w`,
  `Γ_j(x,w) = G(x - w) + ∫ Γ_j(x,z) W_j(z) G(z - w) dz`, integrable.
-/

open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology

noncomputable section

namespace LTFixedRank

variable {m : ℕ}

/-- Iterated a.e. with the second variable outside, from a.e. on the product. -/
theorem ae_ae_swap_prod {P : Plane → Plane → Prop}
    (h : ∀ᵐ p ∂(volume.prod volume), P p.1 p.2) : ∀ᵐ y, ∀ᵐ z, P z y := by
  have h' : ∀ᵐ q : Plane × Plane ∂(volume.prod volume), P q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- Iterated a.e. with the second variable outside, for a predicate on pairs. -/
theorem ae_ae_swap_prod' {Q : Plane × Plane → Prop}
    (h : ∀ᵐ p ∂(volume.prod volume), Q p) : ∀ᵐ y, ∀ᵐ z, Q (z, y) :=
  ae_ae_swap_prod (P := fun z y => Q (z, y)) h

/-- The wells at a fixed configuration. -/
structure WellHyp (γ : ℝ) (W : Fin m → Plane → ℝ) (x₀ : Fin m → Plane) (A : Fin m → ℝ) :
    Prop where
  γ_pos : 0 < γ
  adm : ∀ i, Admissible γ (W i)
  supp : ∀ i x, W i x ≠ 0 → ‖x - x₀ i‖ ≤ A i
  A_pos : ∀ i, 0 < A i
  bdd : ∀ i, ∃ M, ∀ x, W i x ≤ M
  gap : NoEigenAt (∑ i, W i) 1
  gapi : ∀ i, NoEigenAt (W i) 1

namespace WellHyp

variable {γ : ℝ} {W : Fin m → Plane → ℝ} {x₀ : Fin m → Plane} {A : Fin m → ℝ}
  (H : WellHyp γ W x₀ A)
include H

lemma meas (i : Fin m) : Measurable (W i) := (H.adm i).1
lemma nonneg (i : Fin m) (x : Plane) : 0 ≤ W i x := (H.adm i).2.1 x
lemma memLp (i : Fin m) : MemLp (W i) (ENNReal.ofReal (1 + γ)) := (H.adm i).2.2.1

lemma eq_indicator (i : Fin m) : W i = (closedBall (x₀ i) (A i)).indicator (W i) := by
  funext x
  by_cases hx : x ∈ closedBall (x₀ i) (A i)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    by_contra h
    exact hx (by rw [mem_closedBall, dist_eq_norm]; exact H.supp i x h)

lemma integrable (i : Fin m) : Integrable (W i) := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + γ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [H.γ_pos])
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (x₀ i) (A i))) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hon : IntegrableOn (W i) (closedBall (x₀ i) (A i)) :=
    (H.memLp i).restrict _ |>.integrable h1
  rw [H.eq_indicator i]
  exact hon.integrable_indicator measurableSet_closedBall

/-- Finite sums of wells. -/
lemma sum_meas (s : Finset (Fin m)) : Measurable (∑ i ∈ s, W i) := by
  have := Finset.measurable_sum s fun i _ => H.meas i
  convert this using 1; funext a; exact Finset.sum_apply _ _ _

lemma sum_nonneg (s : Finset (Fin m)) (x : Plane) : 0 ≤ (∑ i ∈ s, W i) x := by
  rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ => H.nonneg i x

lemma sum_memLp (s : Finset (Fin m)) : MemLp (∑ i ∈ s, W i) (ENNReal.ofReal (1 + γ)) :=
  by
  have := memLp_finsetSum s fun i _ => H.memLp i
  convert this using 1; funext a; exact Finset.sum_apply _ _ _

lemma sum_integrable (s : Finset (Fin m)) : Integrable (∑ i ∈ s, W i) :=
  integrable_finsetSum' s fun i _ => H.integrable i

lemma sum_bdd (s : Finset (Fin m)) : ∃ M, ∀ x, (∑ i ∈ s, W i) x ≤ M := by
  choose M hM using H.bdd
  exact ⟨∑ i ∈ s, M i, fun x => by
    rw [Finset.sum_apply]; exact Finset.sum_le_sum fun i _ => hM i x⟩

lemma sum_le_total (s : Finset (Fin m)) (x : Plane) : (∑ i ∈ s, W i) x ≤ (∑ i, W i) x := by
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => H.nonneg i x

omit H in
lemma add_sum_erase_fun (j : Fin m) : W j + ∑ l ∈ Finset.univ.erase j, W l = ∑ i, W i :=
  Finset.add_sum_erase _ _ (Finset.mem_univ j)

/-- The free identity, base `0`, addition `W = Σ W_i`. -/
theorem ae_free_identity :
    ∀ᵐ y, ∀ᵐ x, Integrable (fun z => freeKernel 1 (x - z) * (∑ i, W i) z *
        resolventKernel (∑ i, W i) 1 z y) ∧
      resolventKernel (∑ i, W i) 1 x y = freeKernel 1 (x - y) +
        ∫ z, freeKernel 1 (x - z) * (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y := by
  obtain ⟨M, hM⟩ := H.sum_bdd Finset.univ
  have hid := resolventKernel_add (γ := γ) (W := 0) (u := 1) H.γ_pos MemLp.zero
    (integrable_zero _ _ _) measurable_zero (fun _ => le_rfl) (T := ∑ i, W i)
    (H.sum_meas Finset.univ) (H.sum_nonneg Finset.univ)
    (H.sum_integrable Finset.univ) (M := M) hM one_pos
    (Repulsive.noEigenAt_zero one_pos) (by rw [zero_add]; exact H.gap)
  rw [zero_add] at hid
  have h0 := resolventKernel_zero (u := 1) one_pos
  -- sections of the free kernel identity: for a.e. `x`, `Γ⁰(x,·) = G(x - ·)` a.e.
  have h0x : ∀ᵐ x, ∀ᵐ z, resolventKernel 0 1 x z = freeKernel 1 (x - z) :=
    Measure.ae_ae_of_ae_prod h0
  have hid' := ae_ae_swap_prod (P := fun x y =>
    Integrable (fun z => resolventKernel 0 1 x z * (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y) ∧
      resolventKernel (∑ i, W i) 1 x y = resolventKernel 0 1 x y +
        ∫ z, resolventKernel 0 1 x z * (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y) hid
  have h0' := ae_ae_swap_prod (P := fun x y => resolventKernel 0 1 x y = freeKernel 1 (x - y)) h0
  filter_upwards [hid', h0'] with y hy hy0
  filter_upwards [hy, hy0, h0x] with x hx hx0 hxz
  have hcongr : (fun z => resolventKernel 0 1 x z * (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y)
      =ᵐ[volume] fun z => freeKernel 1 (x - z) * (∑ i, W i) z * resolventKernel (∑ i, W i) 1 z y := by
    filter_upwards [hxz] with z hz; rw [hz]
  refine ⟨hx.1.congr hcongr, ?_⟩
  rw [hx.2, hx0, integral_congr_ae hcongr]

/-- The well identity, base `W_j`, addition `T_j = Σ_{l ≠ j} W_l`. -/
theorem ae_well_identity (j : Fin m) :
    ∀ᵐ y, ∀ᵐ x, Integrable (fun w => resolventKernel (W j) 1 x w *
        (∑ l ∈ Finset.univ.erase j, W l) w * resolventKernel (∑ i, W i) 1 w y) ∧
      resolventKernel (∑ i, W i) 1 x y = resolventKernel (W j) 1 x y +
        ∫ w, resolventKernel (W j) 1 x w * (∑ l ∈ Finset.univ.erase j, W l) w *
          resolventKernel (∑ i, W i) 1 w y := by
  obtain ⟨M, hM⟩ := H.sum_bdd (Finset.univ.erase j)
  have hg : NoEigenAt (W j + ∑ l ∈ Finset.univ.erase j, W l) 1 := by
    rw [add_sum_erase_fun]; exact H.gap
  have hid := resolventKernel_add (γ := γ) (W := W j) (u := 1) H.γ_pos (H.memLp j)
    (H.integrable j) (H.meas j) (H.nonneg j) (T := ∑ l ∈ Finset.univ.erase j, W l)
    (H.sum_meas _) (H.sum_nonneg _) (H.sum_integrable _) (M := M) hM one_pos (H.gapi j) hg
  have e : W j + ∑ l ∈ Finset.univ.erase j, W l = ∑ i, W i := add_sum_erase_fun j
  simp only [e] at hid
  filter_upwards [ae_ae_swap_prod' hid] with y hy
  filter_upwards [hy] with x hx
  exact hx

/-- The single-well identity with the full kernel on the left, base `0`, addition `W_j`. -/
theorem ae_single_identity (j : Fin m) :
    ∀ᵐ x, ∀ᵐ w, Integrable (fun z => resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w)) ∧
      resolventKernel (W j) 1 x w = freeKernel 1 (x - w) +
        ∫ z, resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w) := by
  obtain ⟨M, hM⟩ := H.bdd j
  have hid := resolventKernel_add' (γ := γ) (W := 0) (u := 1) H.γ_pos MemLp.zero
    (integrable_zero _ _ _) measurable_zero (fun _ => le_rfl) (T := W j) (H.meas j) (H.nonneg j)
    (H.integrable j) (M := M) hM one_pos (Repulsive.noEigenAt_zero one_pos)
    (by rw [zero_add]; exact H.gapi j)
  rw [zero_add] at hid
  have h0 := resolventKernel_zero (u := 1) one_pos
  have hpair := Measure.ae_ae_of_ae_prod hid
  have h0x := Measure.ae_ae_of_ae_prod h0
  -- for a.e. `w`, `Γ⁰(·, w) = G(· - w)` a.e. in the first variable
  have h0w := ae_ae_swap_prod (P := fun z w => resolventKernel 0 1 z w = freeKernel 1 (z - w)) h0
  filter_upwards [hpair, h0x] with x hx hx0
  filter_upwards [hx, hx0, h0w] with w hw hw0 hwz
  have hcongr : (fun z => resolventKernel (W j) 1 x z * W j z * resolventKernel 0 1 z w)
      =ᵐ[volume] fun z => resolventKernel (W j) 1 x z * W j z * freeKernel 1 (z - w) := by
    filter_upwards [hwz] with z hz; rw [hz]
  refine ⟨hw.1.congr hcongr, ?_⟩
  rw [hw.2, hw0, integral_congr_ae hcongr]

end WellHyp

end LTFixedRank
