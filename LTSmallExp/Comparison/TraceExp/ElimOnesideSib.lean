import LTSmallExp.Comparison.TraceExp.ElimOnesideCount

/-!
# Section 10, (oneside): bad squares of `R` near a site and the siblings

The bad squares of the residual within `T/3` of an active center (paper, lines 1694–1700).

* `card_mul_le_annulus`: `σ`-separated points in the annulus `A ≤ |z - c| < B` number at most
  `((B + σ/2)² - (A - σ/2)²)/(σ/2)²` (disjoint balls of radius `σ/2`).
* `sum_level_annulus_le`: for `σ`-separated points at distances `L + 9 ≤ w_s ≤ T_m` from `c`,
  `Σ_s e^{-2w_s}/(1 + w_s) ≤ 16 (2T_m + 1)/σ · e^{-2(L+9)}/(10 + L)` (grouping by the unit shells).
* `Lfun_sq_sib_le`: `L(λ(w - 3a))² ≤ 2e⁸ e^{(1-λ)T} e^{-2w}/(1 + w)`.
* `exists_gt_of_bad`: on a bad square of the band dilate of `R`, `R` exceeds every `R_d ≥ 0` of
  band price below `s^p/4` somewhere. With the sibling hypothesis (iii.c) this puts a sibling disk
  next to every bad square of `R` near the site (`near_bad_le`, in `ElimOnesideNear`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p r)

namespace Oneside

/-! ### Packing in an annulus -/

theorem volume_ball_eq (c : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball c ρ) = ENNReal.ofReal (ρ ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hρ,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **Packing in an annulus.** `σ`-separated points `x_i`, `i ∈ S`, with `A ≤ |x_i - c| < B`
and `σ/2 ≤ A ≤ B` satisfy `|S| (σ/2)² ≤ (B + σ/2)² - (A - σ/2)²`. -/
theorem card_mul_le_annulus {ι : Type*} (S : Finset ι) (x : ι → Plane) (c : Plane) {A B σ : ℝ}
    (hσ : 0 < σ) (hA : σ / 2 ≤ A) (hAB : A ≤ B)
    (hx : ∀ i ∈ S, A ≤ dist (x i) c ∧ dist (x i) c < B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → σ ≤ dist (x i) (x j)) :
    (S.card : ℝ) * (σ / 2) ^ 2 ≤ (B + σ / 2) ^ 2 - (A - σ / 2) ^ 2 := by
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => ball (x i) (σ / 2) := by
    intro i hi j hj hij
    exact ball_disjoint_ball (by linarith [hsep i hi j hj hij])
  have hdisj2 : Disjoint (⋃ i ∈ S, ball (x i) (σ / 2)) (ball c (A - σ / 2)) := by
    refine Set.disjoint_left.2 fun y hy hyc => ?_
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 hy
    rw [mem_ball] at hyi hyc
    linarith [dist_triangle (x i) y c, dist_comm y (x i), (hx i hi).1]
  have hsub : (⋃ i ∈ S, ball (x i) (σ / 2)) ∪ ball c (A - σ / 2) ⊆ ball c (B + σ / 2) := by
    refine Set.union_subset (Set.iUnion₂_subset fun i hi y hy => ?_)
      (ball_subset_ball (by linarith))
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y (x i) c, (hx i hi).2]
  have hle := measure_mono (μ := volume) hsub
  rw [measure_union hdisj2 measurableSet_ball,
    measure_biUnion_finset hdisj fun i _ => measurableSet_ball] at hle
  simp only [volume_ball_eq _ (by linarith : (0 : ℝ) ≤ σ / 2),
    volume_ball_eq _ (by linarith : (0 : ℝ) ≤ A - σ / 2),
    volume_ball_eq _ (by linarith : (0 : ℝ) ≤ B + σ / 2), Finset.sum_const, nsmul_eq_mul] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hπ := Real.pi_pos
  have h1 : ((S.card : ℝ) * (σ / 2) ^ 2 + (A - σ / 2) ^ 2) * Real.pi ≤
      (B + σ / 2) ^ 2 * Real.pi := by linarith
  have h2 := le_of_mul_le_mul_right h1 hπ
  linarith

/-- **Level sum over the siblings.** For `σ`-separated points `z_s` at distances
`L + 9 ≤ w_s = |z_s - c| ≤ T_m` with `1 ≤ σ ≤ 2(L + 9)`:
`Σ_s e^{-2w_s}/(1 + w_s) ≤ 2 · 8(2T_m + 1)/σ · e^{-2(L+9)}/(10 + L)`. -/
theorem sum_level_annulus_le {ι : Type*} (S : Finset ι) (z : ι → Plane) (c : Plane) {σ L Tm : ℝ}
    (hσ : 1 ≤ σ) (hσL : σ / 2 ≤ L + 9) (hL : 0 ≤ L) (hTm : 0 ≤ Tm)
    (hz : ∀ s ∈ S, L + 9 ≤ dist (z s) c ∧ dist (z s) c ≤ Tm)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → σ ≤ dist (z s) (z s')) :
    ∑ s ∈ S, Real.exp (-(2 * dist (z s) c)) / (1 + dist (z s) c) ≤
      2 * (8 * (2 * Tm + 1) / σ * Real.exp (-(2 * (L + 9))) / (10 + L)) := by
  classical
  set M := 8 * (2 * Tm + 1) / σ * Real.exp (-(2 * (L + 9))) / (10 + L) with hM
  set k : ι → ℕ := fun s => ⌊dist (z s) c - (L + 9)⌋₊ with hk
  have hq : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hq2 : Real.exp (-2) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 2
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ 2 * Tm + 1 := by linarith
    positivity
  have hlev : ∀ m : ℕ, ∑ s ∈ S.filter (fun s => k s = m),
      Real.exp (-(2 * dist (z s) c)) / (1 + dist (z s) c) ≤ M * Real.exp (-2) ^ m := by
    intro m
    set Sm := S.filter (fun s => k s = m) with hSm
    have hmem : ∀ s ∈ Sm, L + 9 + m ≤ dist (z s) c ∧ dist (z s) c < L + 9 + m + 1 := by
      intro s hs
      rw [hSm, Finset.mem_filter] at hs
      have h0 : 0 ≤ dist (z s) c - (L + 9) := by linarith [(hz s hs.1).1]
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one (dist (z s) c - (L + 9))
      rw [show ⌊dist (z s) c - (L + 9)⌋₊ = m from hs.2] at h1 h2
      constructor <;> linarith
    rcases Sm.eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
    · rw [he, Finset.sum_empty]; positivity
    have hATm : L + 9 + m ≤ Tm :=
      (hmem s₀ hs₀).1.trans (hz s₀ (Finset.mem_filter.1 hs₀).1).2
    have hcard := card_mul_le_annulus Sm z c (by linarith) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      (by linarith) hmem (fun s hs s' hs' h => hsep s (Finset.mem_filter.1 hs).1 s'
        (Finset.mem_filter.1 hs').1 h)
    have hcard' : (Sm.card : ℝ) ≤ 8 * (2 * Tm + 1) / σ := by
      rw [le_div_iff₀ (by linarith)]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e : (L + 9 + m + 1 + σ / 2) ^ 2 - (L + 9 + m - σ / 2) ^ 2 =
          (1 + σ) * (2 * (L + 9 + m) + 1) := by ring
      rw [e] at hcard
      have h3 : (1 + σ) * (2 * (L + 9 + m) + 1) ≤ 2 * σ * (2 * Tm + 1) := by
        have : 0 ≤ 2 * (L + 9 + m) + 1 := by linarith
        nlinarith
      have h4 : (Sm.card : ℝ) * σ * σ ≤ 8 * σ * (2 * Tm + 1) := by nlinarith
      have h5 : (Sm.card : ℝ) * σ ≤ 8 * (2 * Tm + 1) := by
        have := le_of_mul_le_mul_right (show (Sm.card : ℝ) * σ * σ ≤ 8 * (2 * Tm + 1) * σ by
          linarith) (by linarith : (0 : ℝ) < σ)
        linarith
      linarith
    have hterm : ∀ s ∈ Sm, Real.exp (-(2 * dist (z s) c)) / (1 + dist (z s) c) ≤
        Real.exp (-(2 * (L + 9))) * Real.exp (-2) ^ m / (10 + L) := by
      intro s hs
      obtain ⟨h1, -⟩ := hmem s hs
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by linarith)
        (by linarith)
    calc ∑ s ∈ Sm, Real.exp (-(2 * dist (z s) c)) / (1 + dist (z s) c)
        ≤ ∑ s ∈ Sm, Real.exp (-(2 * (L + 9))) * Real.exp (-2) ^ m / (10 + L) :=
          Finset.sum_le_sum hterm
      _ = Sm.card * (Real.exp (-(2 * (L + 9))) * Real.exp (-2) ^ m / (10 + L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (2 * Tm + 1) / σ) * (Real.exp (-(2 * (L + 9))) * Real.exp (-2) ^ m / (10 + L)) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = M * Real.exp (-2) ^ m := by rw [hM]; ring
  calc _ ≤ M / (1 - Real.exp (-2)) :=
        sum_le_of_level_sum S k _ (Real.exp_pos _).le hq hM0 hlev
    _ ≤ 2 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith

/-! ### The weight of one sibling -/

/-- `L(λ(w - 3a))² ≤ 2e⁸ e^{(1-λ)T} e^{-2w}/(1 + w)` for `w ≥ 9`, `a ≤ 4/3`,
`19/20 ≤ λ ≤ 1` and `w ≤ T/2`. -/
theorem Lfun_sq_sib_le {w a lam T : ℝ} (hw : 9 ≤ w) (ha1 : a ≤ 4 / 3)
    (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1) (hwT : w ≤ T / 2) :
    Lfun (lam * (w - 3 * a)) ^ 2 ≤
      2 * Real.exp 8 * Real.exp ((1 - lam) * T) * (Real.exp (-(2 * w)) / (1 + w)) := by
  have hv : 0 ≤ lam * (w - 3 * a) := mul_nonneg (by linarith) (by linarith)
  rw [Lfun_sq hv]
  have h1 : Real.exp (-(2 * (lam * (w - 3 * a)))) ≤
      Real.exp 8 * Real.exp ((1 - lam) * T) * Real.exp (-(2 * w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (by linarith : (0 : ℝ) ≤ T / 2 - w),
      mul_nonneg (by linarith : (0 : ℝ) ≤ lam) (by linarith : (0 : ℝ) ≤ 4 / 3 - a)]
  have h2 : (1 + w) / 2 ≤ 1 + lam * (w - 3 * a) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ lam - 19 / 20) (by linarith : (0 : ℝ) ≤ w - 4),
      mul_nonneg (by linarith : (0 : ℝ) ≤ lam) (by linarith : (0 : ℝ) ≤ 4 - 3 * a)]
  calc Real.exp (-(2 * (lam * (w - 3 * a)))) / (1 + lam * (w - 3 * a))
      ≤ (Real.exp 8 * Real.exp ((1 - lam) * T) * Real.exp (-(2 * w))) / ((1 + w) / 2) :=
        div_le_div₀ (by positivity) h1 (by linarith) h2
    _ = _ := by field_simp

/-! ### A bad square of the residual -/

/-- `κ² (κ^{-2})^{1+g} = κ^{-2g}`. -/
theorem band_rpow_eq {κ : ℝ} (hκ : 0 < κ) (g : ℝ) :
    κ ^ 2 * ((κ ^ 2)⁻¹) ^ (1 + g) = (κ ^ (2 * g))⁻¹ := by
  have h2 : (0 : ℝ) < κ ^ 2 := by positivity
  rw [Real.rpow_add (inv_pos.2 h2), Real.rpow_one, Real.inv_rpow h2.le,
    show (κ ^ 2) ^ g = κ ^ (2 * g) by rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num]
  have : 0 < κ ^ (2 * g) := Real.rpow_pos_of_pos hκ _
  field_simp

/-- `∫ (κ^{-2} X(·/κ))^{1+g} = κ^{-2g} ∫ X^{1+g}`. -/
theorem lintegral_bandScale_rpow {X : Plane → ℝ} (hX : ∀ y, 0 ≤ X y) {κ : ℝ} (hκ : 0 < κ)
    (g : ℝ) : ∫⁻ y, ENNReal.ofReal (Config.bandScale κ X y ^ (1 + g)) =
      ENNReal.ofReal ((κ ^ (2 * g))⁻¹) * ∫⁻ x, ENNReal.ofReal (X x ^ (1 + g)) := by
  calc ∫⁻ y, ENNReal.ofReal (Config.bandScale κ X y ^ (1 + g))
      = ENNReal.ofReal (κ ^ 2) * ∫⁻ x, ENNReal.ofReal (((κ ^ 2)⁻¹ * X x) ^ (1 + g)) := by
        rw [← lintegral_comp_inv_smul_eq hκ]; rfl
    _ = ENNReal.ofReal ((κ ^ (2 * g))⁻¹) * ∫⁻ x, ENNReal.ofReal (X x ^ (1 + g)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (hX x), ← mul_assoc, band_rpow_eq hκ g]

/-- **A bad square of the residual.** If `∫ R_d^{1+g} ≤ P₀` and `κ^{-2g} P₀ < s^{1+g}/4`, then on
every square where the band dilate of `R` has `L^{1+g/2}` norm `> s`, `R > R_d` somewhere. -/
theorem exists_gt_of_bad {R Rd : Plane → ℝ} (hR0 : ∀ y, 0 ≤ R y) (hRd0 : ∀ y, 0 ≤ Rd y)
    {κ s g P₀ : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hg : 0 < g) (hg2 : g ≤ 2) (hP₀ : 0 ≤ P₀)
    (hP : ∫⁻ x, ENNReal.ofReal (Rd x ^ (1 + g)) ≤ ENNReal.ofReal P₀)
    (hsmall : (κ ^ (2 * g))⁻¹ * P₀ < s ^ (1 + g) / 4)
    {Q : Fin 2 → ℤ} (hbad : s < sqLpNorm (1 + g / 2) (Config.bandScale κ R) Q) :
    ∃ y ∈ unitSquare Q, Rd (κ⁻¹ • y) < R (κ⁻¹ • y) := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have h1 := lintegral_gt_of_sqLpNorm_gt hs (by positivity) hbad
  have hRE : ∀ y, 0 ≤ Config.bandScale κ R y := fun y => mul_nonneg (by positivity) (hR0 _)
  have hRdE : ∀ y, 0 ≤ Config.bandScale κ Rd y := fun y => mul_nonneg (by positivity) (hRd0 _)
  simp only [abs_of_nonneg (hRE _)] at h1
  have h2 : ∫⁻ y in unitSquare Q, ENNReal.ofReal (Config.bandScale κ R y ^ (1 + g / 2)) ≤
      ∫⁻ y in unitSquare Q, ENNReal.ofReal (Config.bandScale κ Rd y ^ (1 + g / 2)) := by
    refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_unitSquare Q)).2
      (Eventually.of_forall fun y hy => ?_))
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hRE y) ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (hcon y hy) (by positivity)
  have h3 := lintegral_rpow_p_ge hRdE hs hg hg2 (h1.trans_le h2)
  have h4 : ∫⁻ y in unitSquare Q, ENNReal.ofReal (Config.bandScale κ Rd y ^ (1 + g)) ≤
      ENNReal.ofReal ((κ ^ (2 * g))⁻¹ * P₀) := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (Config.bandScale κ Rd y ^ (1 + g)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((κ ^ (2 * g))⁻¹) * ∫⁻ x, ENNReal.ofReal (Rd x ^ (1 + g)) :=
          lintegral_bandScale_rpow hRd0 hκ g
      _ ≤ ENNReal.ofReal ((κ ^ (2 * g))⁻¹) * ENNReal.ofReal P₀ := mul_le_mul_right hP _
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have h5 := h3.trans h4
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  linarith

/-- A point of a lattice unit square within `D` of `x` puts the whole square within `D + 2`. -/
theorem dist_lt_of_infDist_lt {Q : Fin 2 → ℤ} {x : Plane} {D : ℝ}
    (h : infDist x (unitSquare Q) < D) {y : Plane} (hy : y ∈ unitSquare Q) : dist y x < D + 2 := by
  obtain ⟨q, hq, hxq⟩ := (infDist_lt_iff ⟨y, hy⟩).1 h
  have := dist_le_two_of_mem_unitSquare hy hq
  linarith [dist_triangle y q x, dist_comm x q]

end Oneside

end LTSmallExp.Comparison
