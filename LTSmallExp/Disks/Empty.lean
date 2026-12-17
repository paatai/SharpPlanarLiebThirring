import LTSmallExp.Disks.LocDefs
import LTSmallExp.Disks.EmptyStep

/-!
# Mass on empty disks (paper, lines 333–369)

**(empty)**: for `t ≤ R_*` and `B(x, 4t) ∩ K = ∅`, `∫_{B(x,t)} Z ≤ A' g` with `A' = α^{-10}`,
`α = 1/log(1/g)`.

Induction over the doubling ranges `t ≤ 2^j`, starting at `t ≤ 1` (unit-disk mass `O(g)`). For
`2^j < t ≤ 2^{j+1}` the disks `B(y, t/2)` with `|y - x| < 7t/4` have quadruples inside
`B(x, 4t)`, so covering `B(x, 5t/4)` by them gives `∫_{B(x, 5t/4)} Z ≤ C A' g`, and the step
`empty_step` applies: there one cuts at a radius `a ∈ [t, 5t/4]` into `X` inside and `Y` outside;
since all centers miss `K`, `‖B_X(k)‖ ≤ 1 - α/2` for `k ≥ 1/t`, so the neutral gap persists. The
neutral inner inputs are eliminated at cost `C α^{-1} ∫ X ψ²`, `ψ = G_k(√Y f)`; killing the
angular modes `|j| < m` of `ψ` in the disk (at most `2m` conditions) leaves a cost covered by a
density `U` supported inside with `𝒫(U) = O(α^{-7})` for some cut. Integrating in `k` gives
`c α^{-10} ≤ λ₋ 𝒫(X) ≤ 2m + 1 + C α^{-7}`, impossible for `m = ⌈α^{-6}⌉` and small `g`.
Plan: `docs/blueprint/disks.md`, Section 4.2.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

/-- **(empty)** (paper, lines 333–369): disks of radius `t ≤ R_*` whose quadruple misses `K`
carry mass at most `log(1/g)^{10} g`. -/
theorem empty : ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
    LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
      ∀ (x : Plane) (t : ℝ), 0 < t → t ≤ Rstar g → Disjoint (ball x (4 * t)) (wellSet g Z) →
        ∫ z in ball x t, Z z ≤ Real.log (1 / g) ^ 10 * g := by
  obtain ⟨C, hC, hcov⟩ := integral_ball_le_of_cover
  obtain ⟨Cu, hCu, hdisk⟩ := unit_disk
  have hN₀ : (0 : ℝ) < C * (49 / 4) := by positivity
  have ev1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
  have ev2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Cu ≤ Real.log (1 / g) ^ 10 :=
    ((tendsto_pow_atTop (by norm_num : (10 : ℕ) ≠ 0)).comp tendsto_log_one_div).eventually_ge_atTop
      Cu
  filter_upwards [empty_step hN₀, ev1, ev2] with g hstep hgI hCuL n Cs lam ε Z hZ hε x t ht htR hK
  obtain ⟨hg, hg8⟩ := hgI
  set L := Real.log (1 / g) with hLdef
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hg1 : g ≤ 1 := by linarith
  have hε8 : ε ≤ 1 / 8 := by
    have : g ^ 10 ≤ g := pow_le_of_le_one hg.le hg1 (by norm_num)
    linarith
  obtain ⟨-, hU1⟩ := hdisk hg hg1 hZ hε8
  have hloc := hZp.locallyIntegrable hg
  have hint : ∀ y r, IntegrableOn Z (ball y r) := fun y r =>
    (hloc.integrableOn_isCompact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hM0 : 0 ≤ L ^ 10 * g := by positivity
  have key : ∀ j : ℕ, ∀ (y : Plane) (s : ℝ), 0 < s → s ≤ 2 ^ j → s ≤ Rstar g →
      Disjoint (ball y (4 * s)) (wellSet g Z) → ∫ z in ball y s, Z z ≤ L ^ 10 * g := by
    intro j
    induction j with
    | zero =>
      intro y s _ hs1 _ _
      rw [pow_zero] at hs1
      calc ∫ z in ball y s, Z z ≤ ∫ z in ball y 1, Z z :=
            setIntegral_mono_set (hint y 1) (Filter.Eventually.of_forall fun z => hZp.nonneg z)
              (Filter.Eventually.of_forall (ball_subset_ball hs1))
        _ ≤ Cu * g := hU1 y
        _ ≤ L ^ 10 * g := mul_le_mul_of_nonneg_right hCuL hg.le
    | succ j ih =>
      intro y s hs hsj hsR hsK
      by_cases hle : s ≤ 2 ^ j
      · exact ih y s hs hle hsR hsK
      push Not at hle
      have hs1 : 1 ≤ s := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hle.le
      have hs0 : s ≠ 0 := hs.ne'
      rw [pow_succ] at hsj
      refine hstep n Cs lam ε Z hZ hε y s hs1 hsR hsK ?_
      set H := (ball y (5 / 4 * s)).indicator Z with hH
      have hHi : Integrable H := (hint y (5 / 4 * s)).integrable_indicator measurableSet_ball
      have hHM : ∀ w, ∫ z in ball w (s / 2), H z ≤ L ^ 10 * g := by
        intro w
        by_cases hw : dist w y < 7 / 4 * s
        · have hsub : ball w (4 * (s / 2)) ⊆ ball y (4 * s) := by
            intro z hz
            rw [mem_ball] at hz ⊢
            calc dist z y ≤ dist z w + dist w y := dist_triangle _ _ _
              _ < 4 * (s / 2) + 7 / 4 * s := add_lt_add hz hw
              _ ≤ 4 * s := by linarith
          have h1 := ih w (s / 2) (by positivity) (by linarith) (by linarith)
            (hsK.mono_left hsub)
          refine le_trans ?_ h1
          exact setIntegral_mono_on hHi.integrableOn (hint w (s / 2)) measurableSet_ball
            (fun z _ => Set.indicator_le_self' (fun z _ => hZp.nonneg z) z)
        · push Not at hw
          have h0 : Set.EqOn H (fun _ => (0 : ℝ)) (ball w (s / 2)) := by
            intro z hz
            refine Set.indicator_of_notMem (fun hz' => ?_) Z
            rw [mem_ball] at hz hz'
            have := dist_triangle w z y
            rw [dist_comm] at hz
            linarith
          calc ∫ z in ball w (s / 2), H z = ∫ z in ball w (s / 2), (0 : ℝ) :=
                setIntegral_congr_fun measurableSet_ball h0
            _ = 0 := by simp
            _ ≤ L ^ 10 * g := hM0
      have hc := hcov (h := H) (Set.indicator_nonneg (fun z _ => hZp.nonneg z))
        hHi.locallyIntegrable (by positivity : (0 : ℝ) < s / 2)
        (by positivity : (0 : ℝ) ≤ 5 / 4 * s) hHM y
      have e1 : ∫ z in ball y (5 / 4 * s), H z = ∫ z in ball y (5 / 4 * s), Z z :=
        setIntegral_congr_fun measurableSet_ball fun z hz => Set.indicator_of_mem hz Z
      have e2 : 5 / 4 * s / (s / 2) + 1 = 7 / 2 := by
        field_simp
        ring
      rw [e1, e2] at hc
      calc ∫ z in ball y (5 / 4 * s), Z z ≤ C * (7 / 2) ^ 2 * (L ^ 10 * g) := hc
        _ = C * (49 / 4) * (L ^ 10 * g) := by norm_num
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  exact key j x t ht hj.le htR hK

end LTSmallExp.Disks
