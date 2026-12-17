import LTSmallExp.Local.Separation.Threshold.Cost
import LTSmallExp.Local.Separation.Threshold.Start
import LTSmallExp.Local.Separation.Threshold.Choice
import LTSmallExp.Local.Separation.Threshold.Interior
import LTSmallExp.Local.Separation.Threshold.IneqNumerics

/-!
# The threshold inequality (paper, lines 943–972)

Plan: `docs/blueprint/local-separation.md` §2, steps 1–3. Centre at a site `x_{i₀}`;
`R = e^{.6T'}`, `h = e^{-.12T'}`, `J = J(tR)`, `I = J((t - h)R)`, `S = J ∖ I`, `k₀ = e^{-25T}`.

1. *The strip.* The strips of `t = 1 + kh`, `1 ≤ k ≤ ⌊1/h⌋`, are disjoint, so one of them carries
   at most `2h` of the total cost of the candidates (`exists_strip`, `stripCost_sum_le`): the
   (strip) errors and the negative part of (extra) on `S` sum to `≤ 2h e^{T'/50}`.
2. *The interior.* For `-.30T' ≤ a ≤ -.10T'` delete `D = S ∪ I_a`. (extra), (drop), the cut at `k₀`
   (`dkr_dropPen_zero_le`) and (compare) give
   `Σ_D p_i^r + E_D ≤ |D| k₀^r + ∫_{k₀}^1 (n₊M - n₊M_{Dᶜ}) d(k^r) + 2e^{-c/g}`.
   The rows of `S` are deleted first, one at a time, by (strip) (`dkr_telescope`); then the
   deletion of `I_a` costs one per row up to `e^a` and at most the drop of deleting all of `I` above
   it (`interior_le`); the cross block between `I` and the sites beyond `tR` costs `O(e^{-T'})`
   since `e^a hR ≥ e^{.18T'}` (`decouple_sub`). Lemma `trace` for `I` (original marks, clipping
   level `U = C_U (log T')²`, admissible by (rough); `trace_sub`) turns the count of `I` into
   `Σ_{I_a} (p_i^r - e^{ra}) + r e^{ra} H_I(a) - r (c/U) G(a)`. The powers cancel and
   `(c/U) G(a) + E_{I_a}/r ≤ e^{ra} H_I(a) + e^{-T'/20}`.
3. *The start.* `G(-.30T') ≤ 2T'^{20}` (`tail_start`).
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

variable {m : ℕ}

open Classical in
theorem extraErr_union {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane} {S S' : Finset (Fin m)}
    (h : Disjoint S S') :
    extraErr g b Z x (S ∪ S') = extraErr g b Z x S + extraErr g b Z x S' := by
  unfold extraErr
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h),
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  push_cast
  ring

open Classical in
theorem neg_sum_bad_le_extraErr (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (S : Finset (Fin m)) :
    -∑ i ∈ S, (if IsGood g b Z x i then 0 else Real.exp (-(Scales.F₀ g / 2))) ≤
      extraErr g b Z x S := by
  have h1 : ∑ i ∈ S, (if IsGood g b Z x i then 0 else Real.exp (-(Scales.F₀ g / 2))) =
      ∑ i ∈ S.filter (fun i => ¬ IsGood g b Z x i), Real.exp (-(Scales.F₀ g / 2)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  unfold extraErr
  have h2 := Real.exp_pos (-(3 * Scales.H₀ g))
  have h3 : (0 : ℝ) ≤ (S.filter (IsGood g b Z x)).card := Nat.cast_nonneg _
  nlinarith

/-- The (strip) errors of the rows of `S` minus `E_S` are at most the costs of `S`. -/
theorem sum_err_sub_extraErr_le (C g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (S : Finset (Fin m)) :
    ∑ i ∈ S, C * g * (Scales.T g + (1 + nnPole g b Z x i) ^ 2) *
        Real.exp (-(2 * nnPole g b Z x i)) - extraErr g b Z x S ≤
      ∑ i ∈ S, stripCost C g b Z x i := by
  have h := neg_sum_bad_le_extraErr g b Z x S
  unfold stripCost
  rw [Finset.sum_add_distrib]
  linarith

/-- **The threshold inequality** (lines 943–972): around every site there is a collection `I`
with the conclusions `ThresholdAt` of the varying deletion threshold. -/
theorem threshold : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c CU : ℝ, 0 < ν₀ ∧ 0 < c ∧ 0 < CU ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ i₀ : Fin m, ∃ I : Finset (Fin m),
          ThresholdAt c CU g b Z x i₀ I := by
  intro b csep hb hcsep
  obtain ⟨νd, cd, hνd, hcd, hdrop⟩ := drop b csep hb hcsep
  obtain ⟨νc, cc, hνc, hcc, hcomp⟩ := compare b csep hb hcsep
  obtain ⟨Cst, hCst, hstrip⟩ := strip csep hcsep
  obtain ⟨Cd, hCd, hdec⟩ := decouple_sub csep hcsep
  obtain ⟨U₀, ctr, ε₀, hU₀, hctr, hε₀, htr⟩ := trace_sub
  obtain ⟨νr, C₀, hνr, hC₀, hrough⟩ := rough b csep hb hcsep
  obtain ⟨νs, hνs, hstat⟩ := pair_static b csep hb hcsep
  obtain ⟨C₁, hC₁, hstart⟩ := tail_start b csep hb hcsep
  obtain ⟨νk, hνk, hcost⟩ := stripCost_sum_le b csep hb hcsep Cst hCst
  obtain ⟨νt, hνt, hst⟩ := hstart (max C₁ (U₀ + C₀ + 1)) (le_max_left _ _)
  have hCU : 0 < max C₁ (U₀ + C₀ + 1) := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hCU' : U₀ + C₀ + 1 ≤ max C₁ (U₀ + C₀ + 1) := le_max_right _ _
  refine ⟨min (min (min νd νc) (min νr νs)) (min νk νt), ctr, max C₁ (U₀ + C₀ + 1),
    lt_min (lt_min (lt_min hνd hνc) (lt_min hνr hνs)) (lt_min hνk hνt), hctr, hCU,
    fun ν hν hνle => ?_⟩
  have hνd' : ν ≤ νd :=
    hνle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hνc' : ν ≤ νc :=
    hνle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hνr' : ν ≤ νr :=
    hνle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hνs' : ν ≤ νs :=
    hνle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hνk' : ν ≤ νk := hνle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hνt' : ν ≤ νt := hνle.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hdrop ν hν hνd', hcomp ν hν hνc', hstrip, hrough ν hν hνr', hstat ν hν hνs',
    hcost ν hν hνk', hst ν hν hνt', self_mem_nhdsWithin, eventually_le_sepT 40,
    eventually_pack_le_exp_T hcsep, eventually_two_thrR_le_sepT,
    eventually_four_thrR_le_rough, eventually_two_thrR_le_T, eventually_static_num,
    eventually_one_le_log_sq, eventually_r_le_one, eventually_r_thrClip_le hCU hε₀,
    eventually_two_le_exp_strip, eventually_cross_num hcsep, eventually_dec_num hcsep hCd,
    eventually_strip_budget_num, eventually_exp_budget_num hcd, eventually_exp_budget_num hcc]
    with g hgd hgc hgs hgr hgst hgk hgt (hg : 0 < g) ht40 hpack5 h2R h4R h2RT hstatn hlog
      hr1 hrU h2strip hcross hdecn hbs hbd hbc
  intro n Cs lam ε Z m x hH i₀
  have hr : 0 < r g := by rw [r_eq]; linarith
  have hR : 0 < thrR g := Real.exp_pos _
  have hT : Scales.T g = 1000 * sepT g := T_eq_sepT g
  have hTpos : 0 < Scales.T g := Scales.T_pos hg
  have hpole : ∀ i, 0 < poleAt g b Z x i := hH.cores.pole_pos
  have hsep : ∀ i j, i ≠ j → csep ≤ dist (x i) (x j) := hH.cores.sep
  have hinj : Function.Injective x := injective_of_localCores hcsep hH.cores
  /- the strip -/
  obtain ⟨hN0, hNh, hN2⟩ := floor_strip_facts h2strip
  rw [← Real.exp_neg] at hNh hN2
  have hcost0 : ∀ i, 0 ≤ stripCost Cst g b Z x i := fun i => by
    unfold stripCost
    have h0 : 0 ≤ Cst * g * (Scales.T g + (1 + nnPole g b Z x i) ^ 2) *
        Real.exp (-(2 * nnPole g b Z x i)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCst.le hg.le)
        (add_nonneg hTpos.le (sq_nonneg _))) (Real.exp_pos _).le
    split_ifs <;> linarith [Real.exp_pos (-(Scales.F₀ g / 2))]
  obtain ⟨tt, htt1, htt2, hSN⟩ := exists_strip x (x i₀) (stripCost Cst g b Z x) hcost0 hR.le
    (Real.exp_pos (-(12 * sepT g / 100))).le hN0 hNh
  obtain ⟨I, hIdef⟩ : ∃ I, I = sitesNear x (x i₀) ((tt - Real.exp (-(12 * sepT g / 100))) *
    thrR g) := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J, J = sitesNear x (x i₀) (tt * thrR g) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = J \ I := ⟨_, rfl⟩
  have hh0 := (Real.exp_pos (-(12 * sepT g / 100))).le
  have hnear : ∀ i ∈ sitesNear x (x i₀) (2 * thrR g), dist (x i) (x i₀) ≤ 2 * thrR g :=
    fun i hi => mem_sitesNear_iff.1 hi
  have hI2R : I ⊆ sitesNear x (x i₀) (2 * thrR g) := by
    rw [hIdef]
    exact sitesNear_mono x (x i₀) (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  have hS2 : ∑ i ∈ S, stripCost Cst g b Z x i ≤
      2 * Real.exp (-(12 * sepT g / 100)) * Real.exp (sepT g / 50) := by
    have hS1 : (⌊Real.exp (12 * sepT g / 100)⌋₊ : ℝ) * ∑ i ∈ S, stripCost Cst g b Z x i ≤
        Real.exp (sepT g / 50) := by
      rw [hSdef, hJdef, hIdef]
      refine hSN.trans ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hcost0 i).trans
        (hgk n Cs lam ε Z m x hH i₀))
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [Finset.mem_erase]
      refine ⟨fun h => hi.2 ?_, hi.1⟩
      rw [h, mem_sitesNear_iff, dist_self]
      exact hR.le
    have h0 : 0 ≤ ∑ i ∈ S, stripCost Cst g b Z x i := Finset.sum_nonneg fun i _ => hcost0 i
    calc ∑ i ∈ S, stripCost Cst g b Z x i
        ≤ (2 * Real.exp (-(12 * sepT g / 100)) * ⌊Real.exp (12 * sepT g / 100)⌋₊) *
            ∑ i ∈ S, stripCost Cst g b Z x i := le_mul_of_one_le_left h0 hN2
      _ = 2 * Real.exp (-(12 * sepT g / 100)) *
            ((⌊Real.exp (12 * sepT g / 100)⌋₊ : ℝ) * ∑ i ∈ S, stripCost Cst g b Z x i) := by ring
      _ ≤ 2 * Real.exp (-(12 * sepT g / 100)) * Real.exp (sepT g / 50) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
  refine ⟨I, ⟨?_, hI2R, hgt n Cs lam ε Z m x hH i₀ I hI2R, fun a ha1 ha2 => ?_⟩⟩
  · rw [hIdef]
    have := mul_le_mul_of_nonneg_right htt1 hR.le
    exact sitesNear_mono x (x i₀) (by linarith)
  /- the inequality at `a` -/
  have ha0 : a ≤ 0 := by linarith
  have hea1 : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha0
  have hk₀1 : Real.exp (-(25 * Scales.T g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hk₀a : Real.exp (-(25 * Scales.T g)) ≤ Real.exp a :=
    Real.exp_le_exp.2 (by rw [hT]; linarith)
  have hIJ : I ⊆ J := by
    rw [hIdef, hJdef]
    exact sitesNear_mono x (x i₀) (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  have hJ2R : J ⊆ sitesNear x (x i₀) (2 * thrR g) := by
    rw [hJdef]
    exact sitesNear_mono x (x i₀) (mul_le_mul_of_nonneg_right htt2 hR.le)
  have hi₀I : i₀ ∈ I := by
    rw [hIdef, mem_sitesNear_iff, dist_self]
    exact mul_nonneg (by linarith) hR.le
  obtain ⟨Ia, hIadef⟩ : ∃ Ia, Ia = marksAbove g b Z x I a := ⟨_, rfl⟩
  have hIaI : Ia ⊆ I := by rw [hIadef]; exact Finset.filter_subset _ _
  have hSJ : S ⊆ J := by rw [hSdef]; exact Finset.sdiff_subset
  have hSI : Disjoint S I := by rw [hSdef]; exact Finset.sdiff_disjoint
  have hSIa : Disjoint S Ia := hSI.mono_right hIaI
  obtain ⟨D, hDdef⟩ : ∃ D, D = S ∪ Ia := ⟨_, rfl⟩
  have hD2R : D ⊆ sitesNear x (x i₀) (2 * thrR g) := by
    rw [hDdef]
    exact Finset.union_subset (hSJ.trans hJ2R) (hIaI.trans hI2R)
  have hcard2R : ∀ A ⊆ sitesNear x (x i₀) (2 * thrR g),
      (A.card : ℝ) ≤ (2 * (2 * thrR g) / csep + 1) ^ 2 := fun A hA =>
    Selection.card_le_of_separated A x (x i₀) hcsep (fun i hi => hnear i (hA hi))
      fun i _ j _ hij => hsep i j hij
  have hDcard : (D.card : ℝ) ≤ Real.exp (5 * Scales.T g) := (hcard2R D hD2R).trans hpack5
  have hIcard : (I.card : ℝ) ≤ (2 * (2 * thrR g) / csep + 1) ^ 2 := hcard2R I hI2R
  /- (extra), (drop), the cut at `k₀`, (compare) -/
  have hext := hH.extra D (x i₀) fun i hi => (hnear i (hD2R hi)).trans h2RT
  have hdr := hgd n Cs lam ε Z m x hH.local_problem hH.eps_le hH.cores D hDcard
  have hcut := dkr_dropPen_zero_le (b := b) (x := x) (J := D) hg hH.local_problem.admissible
    (Real.exp_pos (-(25 * Scales.T g))) hk₀1
  have hcmp := hgc n Cs lam ε Z m x hH.local_problem hH.eps_le hH.cores D 0
    (Real.exp (-(25 * Scales.T g))) 1 hDcard Matrix.isSymm_zero (fun i j h => absurd rfl h)
    (by simpa using (Real.exp_pos (10 * Scales.T g)).le) le_rfl hk₀1 le_rfl
  simp only [sub_zero] at hcmp
  have hcmp' := (abs_sub_le_iff.1 hcmp).1
  /- splitting the count: the strip, then the interior -/
  have hint0 : ∀ K : Finset (Fin m), IntegrableOn
      (fun k => subIdx (markMat (markAt g b Z x) x k) K * (r g * k ^ (r g - 1)))
      (Ioc (Real.exp (-(25 * Scales.T g))) 1) := fun K =>
    integrableOn_dkr_subIdx _ x K (Real.exp_pos _)
  obtain ⟨K', hK'def⟩ : ∃ K' : Finset (Fin m), K' = Finset.univ \ S := ⟨_, rfl⟩
  have hDc : Dᶜ = K' \ Ia := by
    ext i
    simp only [hDdef, hK'def, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_or]
  have hsplit : dkr (r g) (fun k => posIdx (markMat (markAt g b Z x) x k) -
        subIdx (markMat (markAt g b Z x) x k) Dᶜ) (Real.exp (-(25 * Scales.T g))) 1 =
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) Finset.univ -
        subIdx (markMat (markAt g b Z x) x k) K') (Real.exp (-(25 * Scales.T g))) 1 +
      dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) K' -
        subIdx (markMat (markAt g b Z x) x k) (K' \ Ia)) (Real.exp (-(25 * Scales.T g))) 1 := by
    rw [← dkr_add (integrableOn_dkr_sub (hint0 _) (hint0 _))
      (integrableOn_dkr_sub (hint0 _) (hint0 _))]
    refine dkr_congr fun k _ => ?_
    rw [hDc, subIdx_univ (markMat_isHermitian _ x k)]
    ring
  /- the rows of the strip, by (strip) -/
  have hstrip_each : ∀ K : Finset (Fin m), ∀ i ∈ S, i ∈ K →
      Real.exp (-(25 * Scales.T g)) ^ r g +
          dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) K -
            subIdx (markMat (markAt g b Z x) x k) (K.erase i)) (Real.exp (-(25 * Scales.T g))) 1 ≤
        Real.exp (r g * markAt g b Z x i) + Cst * g * (Scales.T g + (1 + nnPole g b Z x i) ^ 2) *
          Real.exp (-(2 * nnPole g b Z x i)) := by
    intro K i hiS hiK
    have hiJ : i ∈ J := hSJ hiS
    have hiI : i ∉ I := Finset.disjoint_left.1 hSI hiS
    have hii₀ : i ≠ i₀ := fun h => hiI (h ▸ hi₀I)
    refine hgs (markAt g b Z x) x hsep K i (nnPole g b Z x i) hiK ?_ ?_ ?_
    · exact Real.iInf_nonneg fun j => mul_nonneg (hpole i).le dist_nonneg
    · intro j _ hji
      rw [show Real.exp (markAt g b Z x i) = poleAt g b Z x i from Real.exp_log (hpole i)]
      exact ciInf_le (Set.finite_range _).bddBelow (⟨j, hji⟩ : {j // j ≠ i})
    · have hd : dist (x i) (x i₀) ≤ 2 * thrR g := hnear i (hJ2R hiJ)
      have hdpos : 0 < dist (x i) (x i₀) := lt_of_lt_of_le hcsep (hsep i i₀ hii₀)
      have hst2 := hgst n Cs lam ε Z m x hH i i₀ hii₀ (hd.trans h2R)
      have hσ₀ : markAt g b Z x i₀ ≤ 0 :=
        Real.log_nonpos (hpole i₀).le (hH.cores.pole_le_one i₀)
      have hcB : 0 < cB := by unfold cB; positivity
      have hlog' : Real.log (cB / (2 * thrR g)) ≤ Real.log (cB / dist (x i) (x i₀)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hcB.le hdpos hd)
      linarith
  have hstr := dkr_telescope (fun K k => subIdx (markMat (markAt g b Z x) x k) K) hint0
    (fun i => Real.exp (r g * markAt g b Z x i) + Cst * g *
      (Scales.T g + (1 + nnPole g b Z x i) ^ 2) * Real.exp (-(2 * nnPole g b Z x i)))
    S hstrip_each Finset.univ (Finset.subset_univ S)
  beta_reduce at hstr
  rw [← hK'def, Finset.sum_add_distrib] at hstr
  /- the interior -/
  have hIK' : I ⊆ K' := fun i hi => by
    rw [hK'def, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ i, fun hiS => Finset.disjoint_left.1 hSI hiS hi⟩
  have hint := interior_le (markAt g b Z x) x hIaI hIK' hr (Real.exp_pos _) hk₀a hea1
  obtain ⟨hε'half, hcr⟩ := hcross
  obtain ⟨h4, hcq⟩ := hcr a ha1
  have hgap : ∀ i ∈ I, ∀ j ∈ K', j ∉ I →
      Real.exp (-(12 * sepT g / 100)) * thrR g ≤ dist (x i) (x j) := by
    intro i hi j hj hjI
    have hjS : j ∉ S := by
      rw [hK'def, Finset.mem_sdiff] at hj
      exact hj.2
    have hjJ : j ∉ J := fun hjJ => hjS (by rw [hSdef]; exact Finset.mem_sdiff.2 ⟨hjJ, hjI⟩)
    rw [hJdef, mem_sitesNear_iff, not_le] at hjJ
    rw [hIdef, mem_sitesNear_iff] at hi
    have htri := dist_triangle (x j) (x i) (x i₀)
    rw [dist_comm (x j) (x i)] at htri
    linarith
  have hdc := hdec (markAt g b Z x) x hsep K' I (r g) (Real.exp a)
    (Real.exp (-(12 * sepT g / 100)) * thrR g) (Real.exp (-(sepT g ^ 2 / 1000))) hIK' hgap hr hr1
    (Real.exp_pos a) hea1 h4 (Real.exp_pos _) hε'half (hcq I.card (Nat.cast_nonneg _) hIcard)
  have hEd := hdecn a ha1 ha0 I.card (Nat.cast_nonneg _) hIcard
  /- Lemma `trace` for `I` -/
  have hU₀U : U₀ ≤ thrClip (max C₁ (U₀ + C₀ + 1)) g := by
    unfold thrClip
    have := mul_le_mul_of_nonneg_left hlog hCU.le
    linarith
  have hadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → U₀ + Real.log (Real.exp (-markAt g b Z x i) /
      ‖x i - x j‖) ≤ thrClip (max C₁ (U₀ + C₀ + 1)) g := by
    intro i hi j hj hij
    have hdij : dist (x i) (x j) ≤ 4 * thrR g := by
      have h1 := hnear i (hI2R hi)
      have h2 := hnear j (hI2R hj)
      have := dist_triangle (x i) (x i₀) (x j)
      rw [dist_comm (x i₀) (x j)] at this
      linarith
    have hro := hgr n Cs lam ε Z m x hH i j (Ne.symm hij) (hdij.trans h4R) j (Ne.symm hij)
    have hdpos : 0 < dist (x i) (x j) := lt_of_lt_of_le hcsep (hsep i j hij)
    have h1 : -(C₀ * Real.log (sepT g) ^ 2) ≤
        markAt g b Z x i + Real.log (dist (x i) (x j)) := by
      have := Real.log_le_log (Real.exp_pos _) hro
      rwa [Real.log_exp, Real.log_mul (hpole i).ne' hdpos.ne'] at this
    rw [← dist_eq_norm, Real.log_div (Real.exp_pos _).ne' hdpos.ne', Real.log_exp]
    unfold thrClip
    have h2 := mul_le_mul_of_nonneg_right hCU' (sq_nonneg (Real.log (sepT g)))
    have h3 := mul_le_mul_of_nonneg_left hlog hU₀.le
    have h4 := sq_nonneg (Real.log (sepT g))
    linarith
  have htrI := htr (markAt g b Z x) x hinj I (thrClip (max C₁ (U₀ + C₀ + 1)) g) (r g) a hU₀U
    hadm hr hrU ha0
  have hIa' : I.filter (fun i => a ≤ markAt g b Z x i) = Ia := by rw [hIadef]; rfl
  rw [hIa', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at htrI
  /- collecting -/
  have hpow : ∀ i, poleAt g b Z x i ^ r g = Real.exp (r g * markAt g b Z x i) := fun i => by
    rw [Real.rpow_def_of_pos (hpole i), mul_comm]
    rfl
  have hea : Real.exp a ^ r g = Real.exp (r g * a) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp, mul_comm]
  rw [hea] at hint
  have hsumD : ∑ i ∈ D, poleAt g b Z x i ^ r g = ∑ i ∈ S, Real.exp (r g * markAt g b Z x i) +
      ∑ i ∈ Ia, Real.exp (r g * markAt g b Z x i) := by
    rw [hDdef, Finset.sum_union hSIa]
    simp only [hpow]
  have hcardD : (D.card : ℝ) = S.card + Ia.card := by
    rw [hDdef, Finset.card_union_of_disjoint hSIa]
    push_cast
    ring
  have hED : extraErr g b Z x D = extraErr g b Z x S + extraErr g b Z x Ia := by
    rw [hDdef]
    exact extraErr_union hSIa
  have hErrS := sum_err_sub_extraErr_le Cst g b Z x S
  unfold Extra at hext
  rw [hsumD, hED] at hext
  rw [hcardD] at hcut
  rw [← hIadef]
  change ctr / thrClip (max C₁ (U₀ + C₀ + 1)) g * (∫ z in Ioi a, Real.exp (r g * z) *
      Trace.traceGap (thrClip (max C₁ (U₀ + C₀ + 1)) g) (fun i : I => markAt g b Z x i)
        (fun i : I => x i) z) + extraErr g b Z x Ia / r g ≤
    Real.exp (r g * a) * Trace.traceGap (thrClip (max C₁ (U₀ + C₀ + 1)) g)
      (fun i : I => markAt g b Z x i) (fun i : I => x i) a + Real.exp (-(sepT g / 20))
  have key : extraErr g b Z x Ia + r g * (ctr / thrClip (max C₁ (U₀ + C₀ + 1)) g *
      ∫ z in Ioi a, Real.exp (r g * z) * Trace.traceGap (thrClip (max C₁ (U₀ + C₀ + 1)) g)
        (fun i : I => markAt g b Z x i) (fun i : I => x i) z) ≤
      r g * (Real.exp (r g * a) * Trace.traceGap (thrClip (max C₁ (U₀ + C₀ + 1)) g)
        (fun i : I => markAt g b Z x i) (fun i : I => x i) a) +
        r g * Real.exp (-(sepT g / 20)) := by
    linarith
  refine le_of_mul_le_mul_left ?_ hr
  rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_add]
  linarith

end LTSmallExp.Local
