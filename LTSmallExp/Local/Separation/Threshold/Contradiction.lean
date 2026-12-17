import LTSmallExp.Local.Separation.Threshold.Tail
import LTSmallExp.Local.Separation.Threshold.Numerics

/-!
# The final contradiction (paper, lines 973–983)

Plan: `docs/blueprint/local-separation.md` §2, steps 4–6. Suppose that around every site the
threshold inequality holds (`ThresholdAt`). With `κ = c/U`, the function `e^{κa} G(a)` has
derivative `e^{κa}(κ G(a) - e^{ra} H_I(a))`, so the threshold inequality integrates to
`G(a₂) ≤ e^{-κ(a₂ - a₁)} G(a₁) + (β/κ)(1 - e^{-κ(a₂ - a₁)})` whenever
`κ G - e^{ra} H_I ≤ β` on `[a₁, a₂]` (`sepTail_le_of_ineq`).

4. *Decay.* On `[-.30T', -.20T']` (hlocal) gives `E_{I_a} ≥ -e^{-F₀/3}`, hence
   `G(-.20T') ≤ 2T'^{20} e^{-cT'/(10U)} + (U/c)(e^{-T'/20} + r⁻¹ e^{-F₀/3}) ≤ e^{-F₀/4}`.
5. *Separation of high marks.* If `σ_i ≥ -.19T'` then `p_i |x_i - x_l| ≥ F₀/16` for all `l ≠ i`:
   otherwise centre at `i`; then `l ∈ I`, and (the excess of a near pair) on the test interval
   `[σ_i - 2, σ_i + 2]`, which lies above `-.20T'`, gives
   `G(-.20T') ≥ c e^{-F₀/8} / (2 (1 + F₀/16)² (1 + 2ν/g)) > e^{-F₀/4}`, using
   `|σ_i - σ_l| ≤ 2ν/g`.
6. *Contradiction.* Centre at a site with `p_i ≥ c_max`. On `[-.18T', -.10T']` every site of
   `I_a` is good by step 5 and `I_a` contains the centre, so `E_{I_a} ≥ e^{-3H₀}`; integrating,
   `G(-.10T') ≤ e^{-.08cT'/U} G(-.18T') - (U/2c)(e^{-3H₀}/r - e^{-T'/20}) < 0` since
   `T'/U ≫ H₀`, whereas `G ≥ 0` (`Trace.traceGap_nonneg`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

variable {m : ℕ}

theorem mem_sitesNear_self (x : Fin m → Plane) (i : Fin m) {u : ℝ} (hu : 0 ≤ u) :
    i ∈ sitesNear x (x i) u := by
  simp [sitesNear, hu]

theorem marksAbove_subset (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m))
    (a : ℝ) : marksAbove g b Z x I a ⊆ I :=
  Finset.filter_subset _ _

/-- The marks are `O(ν/g)` (Lemma `loc`). -/
theorem abs_markAt_le {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} (hg : 0 < g)
    (h : Disks.LocalCores g ν b csep Z m x) (i : Fin m) : |markAt g b Z x i| ≤ ν / g := by
  rw [le_div_iff₀ hg, mul_comm]
  exact h.log_pole i

/-- **The final contradiction** (lines 973–983): the threshold inequality cannot hold around every
site when some core has pole `≥ c_max`. -/
theorem threshold_contradiction : ∀ b csep cmax : ℝ, 0 < b → 0 < csep → 0 < cmax →
    ∀ c CU : ℝ, 0 < c → 0 < CU → ∃ ν₀ > 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → (∃ i, cmax ≤ poleAt g b Z x i) →
          ¬ ∀ i₀ : Fin m, ∃ I : Finset (Fin m), ThresholdAt c CU g b Z x i₀ I := by
  intro b csep cmax hb hcsep hcmax c CU hc hCU
  obtain ⟨νh, Ch, hνh, -, hloc⟩ := hlocal b csep hb hcsep
  obtain ⟨cpe, hcpe, hpe⟩ := pair_excess
  refine ⟨min νh 1, lt_min hνh one_pos, fun ν hν hνle => ?_⟩
  filter_upwards [hloc ν hν (hνle.trans (min_le_left _ _)), self_mem_nhdsWithin,
    eventually_le_sepT 201, eventually_thrClip_pos hCU, eventually_two_thrR_le_hlocal,
    eventually_decay_num hc hCU, eventually_near_num, eventually_exp_r_num,
    eventually_pair_num hcpe, eventually_cmax_num cmax, eventually_good_num,
    eventually_final_num hc hCU]
    with g hg (hg0 : 0 < g) ht hU hR hdec hnear hexpr hpair hcm hgood hfin
  intro n Cs lam ε Z m x hH ⟨i₁, hi₁⟩ hall
  have hν1 : ν ≤ 1 := hνle.trans (min_le_right _ _)
  have hx : Function.Injective x := injective_of_localCores hcsep hH.cores
  have hr : 0 < r g := LTFixedRank.Exps.r_pos hg0
  have hκ : 0 < c / thrClip CU g := div_pos hc hU
  have hRpos : 0 < thrR g := Real.exp_pos _
  have hF₀ : 0 < Scales.F₀ g := Scales.F₀_pos hg0
  have hsubK : ∀ i₀ I, ThresholdAt c CU g b Z x i₀ I →
      I ⊆ sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000)) := fun i₀ I hI =>
    hI.subset_near.trans (sitesNear_mono x (x i₀) hR)
  -- Step 4: the decay of the tail on `[-.30T', -.20T']`.
  have decay : ∀ i₀ I, ThresholdAt c CU g b Z x i₀ I →
      sepTail (thrClip CU g) g b Z x I (-(2 * sepT g / 10)) ≤ Real.exp (-(Scales.F₀ g / 4)) := by
    intro i₀ I hI
    have key := sepTail_le_of_ineq hU g b Z hx I (κ := c / thrClip CU g)
      (β := Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g)
      (a₁ := -(3 * sepT g / 10)) (a₂ := -(2 * sepT g / 10)) hκ (by linarith) (fun a ha1 ha2 => by
        have h := hI.ineq a ha1 (by linarith)
        have hE := (hg n Cs lam ε Z m x hH i₀).2 _
          ((marksAbove_subset g b Z x I a).trans (hsubK i₀ I hI))
        have hE' : -(Real.exp (-(Scales.F₀ g / 3)) / r g) ≤
            extraErr g b Z x (marksAbove g b Z x I a) / r g := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hE hr.le
        linarith)
    have hdiff : -(2 * sepT g / 10) - -(3 * sepT g / 10) = sepT g / 10 := by ring
    rw [hdiff] at key
    have hβ0 : 0 ≤ (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) /
        (c / thrClip CU g) := by positivity
    have he0 := Real.exp_pos (-(c / thrClip CU g * (sepT g / 10)))
    have h1 : (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) /
        (c / thrClip CU g) * (1 - Real.exp (-(c / thrClip CU g * (sepT g / 10)))) ≤
        (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) /
          (c / thrClip CU g) :=
      mul_le_of_le_one_right hβ0 (by linarith)
    have h2 : Real.exp (-(c / thrClip CU g * (sepT g / 10))) *
        sepTail (thrClip CU g) g b Z x I (-(3 * sepT g / 10)) ≤
        Real.exp (-(c / thrClip CU g * (sepT g / 10))) * (2 * sepT g ^ 20) :=
      mul_le_mul_of_nonneg_left hI.tail_start he0.le
    linarith
  -- Step 5: high marks are separated on the scale `F₀/p_i`.
  have hσabs : ∀ j, |markAt g b Z x j| ≤ 1 / g := fun j =>
    (abs_markAt_le hg0 hH.cores j).trans (div_le_div_of_nonneg_right hν1 hg0.le)
  have sep_high : ∀ i, -(19 * sepT g / 100) ≤ markAt g b Z x i → ∀ l, l ≠ i →
      Scales.F₀ g / 16 ≤ poleAt g b Z x i * dist (x i) (x l) := by
    intro i hi l hli
    by_contra hlt
    push Not at hlt
    obtain ⟨I, hI⟩ := hall i
    have hp : 0 < poleAt g b Z x i := hH.cores.pole_pos i
    have hpexp : Real.exp (markAt g b Z x i) = poleAt g b Z x i := Real.exp_log hp
    have hp_ge : Real.exp (-(19 * sepT g / 100)) ≤ poleAt g b Z x i := by
      rw [← hpexp]
      exact Real.exp_le_exp.2 hi
    have hd : dist (x l) (x i) ≤ thrR g / 2 := by
      have h1 : 1 ≤ Real.exp (19 * sepT g / 100) * poleAt g b Z x i := by
        calc (1 : ℝ) = Real.exp (19 * sepT g / 100) * Real.exp (-(19 * sepT g / 100)) := by
              rw [← Real.exp_add]; simp
          _ ≤ Real.exp (19 * sepT g / 100) * poleAt g b Z x i :=
              mul_le_mul_of_nonneg_left hp_ge (Real.exp_pos _).le
      have h2 : poleAt g b Z x i * dist (x i) (x l) * Real.exp (19 * sepT g / 100) ≤
          Scales.F₀ g / 16 * Real.exp (19 * sepT g / 100) :=
        mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
      have h3 : dist (x i) (x l) ≤
          dist (x i) (x l) * (Real.exp (19 * sepT g / 100) * poleAt g b Z x i) :=
        le_mul_of_one_le_right dist_nonneg h1
      rw [dist_comm]
      nlinarith
    have hlI : l ∈ I := hI.near_subset (by simp [sitesNear, hd])
    have hiI : i ∈ I := hI.near_subset (mem_sitesNear_self x i (by positivity))
    have hxI : Function.Injective (fun j : I => x j) := hx.comp Subtype.val_injective
    have hne : (⟨i, hiI⟩ : I) ≠ ⟨l, hlI⟩ := fun h => hli (congrArg Subtype.val h).symm
    have h1 := hpe (fun j : I => markAt g b Z x j) (fun j : I => x j) hxI (thrClip CU g) (r g)
      ⟨i, hiI⟩ ⟨l, hlI⟩ hne hU hr.le
    dsimp only at h1
    have hsub : Set.Icc (markAt g b Z x i - 2) (markAt g b Z x i + 2) ⊆
        Set.Ioi (-(2 * sepT g / 10)) := fun z hz => by
      have := hz.1
      simp only [Set.mem_Ioi]
      linarith
    have h2 : (∫ z in Set.Icc (markAt g b Z x i - 2) (markAt g b Z x i + 2),
        Real.exp (r g * z) * Trace.traceGap (thrClip CU g) (fun j : I => markAt g b Z x j)
          (fun j : I => x j) z) ≤ sepTail (thrClip CU g) g b Z x I (-(2 * sepT g / 10)) :=
      setIntegral_mono_set (integrableOn_sepGap hU g b Z hx I _)
        (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le
          (sepGap_nonneg _ _ _ _ _ _ _))
        (Eventually.of_forall hsub)
    have h3 := decay i I hI
    rw [hpexp] at h1
    set v := poleAt g b Z x i * dist (x i) (x l) with hv
    have hv0 : 0 ≤ v := mul_nonneg hp.le dist_nonneg
    have hE1 : 1 / 2 ≤ Real.exp (r g * (markAt g b Z x i - 2)) :=
      hexpr.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hr.le))
    have hE2 : Real.exp (-(Scales.F₀ g / 8)) ≤ Real.exp (-(2 * v)) :=
      Real.exp_le_exp.2 (by linarith)
    have hD1 : (1 + v) ^ 2 ≤ (1 + Scales.F₀ g / 16) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hD2 : 1 + |markAt g b Z x i - markAt g b Z x l| ≤ 1 + 2 / g := by
      have := abs_sub (markAt g b Z x i) (markAt g b Z x l)
      have h2g : 2 / g = 1 / g + 1 / g := by ring
      linarith [hσabs i, hσabs l]
    have hlow : cpe * (1 / 2) * Real.exp (-(Scales.F₀ g / 8)) /
        ((1 + Scales.F₀ g / 16) ^ 2 * (1 + 2 / g)) ≤
        cpe * Real.exp (r g * (markAt g b Z x i - 2)) * Real.exp (-(2 * v)) /
          ((1 + v) ^ 2 * (1 + |markAt g b Z x i - markAt g b Z x l|)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul hD1 hD2 (by positivity)
        (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hE1 hcpe.le) hE2 (Real.exp_pos _).le
        (by positivity)
    linarith
  -- Step 6: integration from `-.18T'` to `-.10T'` around a site with a large pole.
  obtain ⟨I, hI⟩ := hall i₁
  have hσ₁ : -(sepT g / 10) ≤ markAt g b Z x i₁ := hcm.trans (Real.log_le_log hcmax hi₁)
  have hi₁I : i₁ ∈ I := hI.near_subset (mem_sitesNear_self x i₁ (by positivity))
  have hgoodI : ∀ a, -(18 * sepT g / 100) ≤ a → ∀ i ∈ marksAbove g b Z x I a,
      IsGood g b Z x i := by
    intro a ha i hi
    have hσ : a ≤ markAt g b Z x i := (Finset.mem_filter.1 hi).2
    refine ⟨?_, fun j hj => hgood.trans (sep_high i (by linarith) j hj)⟩
    rw [T_eq_sepT]
    linarith
  have hE : ∀ a, -(18 * sepT g / 100) ≤ a → a ≤ -(sepT g / 10) →
      Real.exp (-(3 * Scales.H₀ g)) ≤ extraErr g b Z x (marksAbove g b Z x I a) := by
    intro a ha ha'
    have hmem : i₁ ∈ marksAbove g b Z x I a := Finset.mem_filter.2 ⟨hi₁I, by linarith⟩
    classical
    unfold extraErr
    rw [Finset.filter_true_of_mem (hgoodI a ha),
      Finset.filter_false_of_mem (fun i hi h => h (hgoodI a ha i hi))]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    have hcard : (1 : ℝ) ≤ (marksAbove g b Z x I a).card := by
      exact_mod_cast Finset.card_pos.2 ⟨i₁, hmem⟩
    have he := Real.exp_pos (-(3 * Scales.H₀ g))
    nlinarith
  have key := sepTail_le_of_ineq hU g b Z hx I (κ := c / thrClip CU g)
    (β := Real.exp (-(sepT g / 20)) - Real.exp (-(3 * Scales.H₀ g)) / r g)
    (a₁ := -(18 * sepT g / 100)) (a₂ := -(sepT g / 10)) hκ (by linarith) (fun a ha1 ha2 => by
      have h := hI.ineq a (by linarith) ha2
      have hE' : Real.exp (-(3 * Scales.H₀ g)) / r g ≤
          extraErr g b Z x (marksAbove g b Z x I a) / r g :=
        div_le_div_of_nonneg_right (hE a ha1 ha2) hr.le
      linarith)
  have hdiff : -(sepT g / 10) - -(18 * sepT g / 100) = 8 * sepT g / 100 := by ring
  rw [hdiff] at key
  have hG18 : sepTail (thrClip CU g) g b Z x I (-(18 * sepT g / 100)) ≤ 1 :=
    (sepTail_anti hU g b Z hx I (by linarith : -(2 * sepT g / 10) ≤ -(18 * sepT g / 100))).trans
      ((decay i₁ I hI).trans (Real.exp_le_one_iff.2 (by linarith)))
  have h2 : Real.exp (-(c / thrClip CU g * (8 * sepT g / 100))) *
      sepTail (thrClip CU g) g b Z x I (-(18 * sepT g / 100)) ≤
      Real.exp (-(c / thrClip CU g * (8 * sepT g / 100))) * 1 :=
    mul_le_mul_of_nonneg_left hG18 (Real.exp_pos _).le
  have hneg : sepTail (thrClip CU g) g b Z x I (-(sepT g / 10)) < 0 := by linarith
  exact absurd (sepTail_nonneg _ _ _ _ _ _ _) (not_le.2 hneg)

end LTSmallExp.Local
