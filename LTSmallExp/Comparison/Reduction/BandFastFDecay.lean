import LTSmallExp.Comparison.TraceExp.ElimCountCut
import LTSmallExp.Comparison.TraceExp.ElimOnesideBasic
import LTSmallExp.Comparison.Fields.OneSiteKernel
import LTFixedRank.Screen.Component.Exterior.Cutoff

/-!
# Section 10: (fastF), the diagonal: the cutoff near `ℬ₀` and the localized energy

(paper, lines 1589–1593.) For a finite set `F` of squares (in the application `F = ℬ₀`, the bad
squares far from the active centers) let `χ_F = 1_U ⋆ φ` be the smoothed indicator of the
neighbourhood of the squares within eleven of `F` (`FastF.cutF`). Then `χ_F = 1` within `21/2` of
`F` (`FastF.cutF_eq_one`), `0 ≤ χ_F ≤ 1` and `|∇χ_F| ≤ B₁` with an absolute `B₁`
(`FastF.cutoff_cutF`), and `χ_F`, `∇χ_F` vanish farther than `15` from `F`
(`FastF.cutF_eq_zero`, `FastF.fderiv_cutF_eq_zero`).

If a field `u` and a source `f` decay like `L(a|y − x|)` far from a center `x` at distance at
least `K/16` from every square of `F`, then the localized energy is controlled by the coupling sum
`b = Σ_{Q ∈ F} L(a dist(x, Q))²` (`FastF.loc_le_bSum`): on the `15`-neighbourhood `N_Q` of `Q`,
`|y − x| ≥ dist(x, Q) − 15`, so `L(a|y − x|) ≤ √2 e^{15a} L(a dist(x, Q))`, and `|N_Q| ≤ 31²`.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank.ExteriorBound (Cutoff)

/-- The squares within eleven of a square of `F`. -/
def nearSq (F : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) :=
  {n | ∃ m ∈ F, ∃ z ∈ unitSquare n, infDist z (unitSquare m) < 11}

/-- The cutoff `χ_F`: the smoothed indicator of the neighbourhood of the squares within eleven of
`F`. -/
def cutF (F : Set (Fin 2 → ℤ)) : Plane → ℝ := ElimCut.chi (nearSq F)

theorem cutF_nonneg (F : Set (Fin 2 → ℤ)) (y : Plane) : 0 ≤ cutF F y :=
  (ElimCut.chi_mem _ y).1

/-- `χ_F` is a cutoff with values in `[0, 1]` and a gradient bound independent of `F`. -/
theorem cutoff_cutF : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ F : Set (Fin 2 → ℤ), Cutoff (cutF F) 1 B₁ := by
  obtain ⟨B₁, B₂, hB⟩ := ElimCut.exists_bound_deriv_chi
  refine ⟨B₁, (norm_nonneg _).trans (hB ∅ 0).1, fun F =>
    ⟨ElimCut.contDiff_chi _, fun y => ?_, fun y => (hB _ y).1⟩⟩
  have h0 := cutF_nonneg F y
  exact abs_le.2 ⟨by linarith, (ElimCut.chi_mem (nearSq F) y).2⟩

/-- `χ_F = 1` within `21/2` of a square of `F`. -/
theorem cutF_eq_one {F : Set (Fin 2 → ℤ)} {m : Fin 2 → ℤ} (hm : m ∈ F) {y : Plane}
    (hy : infDist y (unitSquare m) < 21 / 2) : cutF F y = 1 := by
  have hy' : y ∈ unitSquare fun a => ⌊y a⌋ := Oneside.mem_unitSquare_iff.2 rfl
  have hn : (fun a => ⌊y a⌋) ∈ nearSq F := ⟨m, hm, y, hy', by linarith⟩
  refine ElimCut.chi_eq_one hn ?_
  rw [infDist_zero_of_mem hy']
  norm_num

/-! ### The support of `χ_F` and the neighbourhoods `N_Q` -/

/-- Two points of a unit square are at distance less than `3/2` (in fact at most `√2`). -/
private theorem dist_lt_of_mem_unitSquare {n : Fin 2 → ℤ} {y y' : Plane} (hy : y ∈ unitSquare n)
    (hy' : y' ∈ unitSquare n) : dist y y' < 3 / 2 := by
  have h : ∀ a, dist (y a) (y' a) ^ 2 ≤ 1 := fun a => by
    obtain ⟨h1, h2⟩ := hy a
    obtain ⟨h3, h4⟩ := hy' a
    rw [Real.dist_eq, sq_abs]
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' (by norm_num)]
  linarith [h 0, h 1]

/-- `χ_F` vanishes at distance at least `29/2` from every square of `F`: a square within eleven
of `F` and within two of `y` brings `y` within `2 + 3/2 + 11` of `F`. -/
theorem cutF_eq_zero {F : Set (Fin 2 → ℤ)} {y : Plane}
    (hy : ∀ m ∈ F, 29 / 2 ≤ infDist y (unitSquare m)) : cutF F y = 0 := by
  refine ElimCut.chi_eq_zero fun n hn => ?_
  obtain ⟨m, hm, z, hz, hzm⟩ := hn
  by_contra hlt
  obtain ⟨z', hz', hyz'⟩ := (infDist_lt_iff ⟨z, hz⟩).1 (not_le.1 hlt)
  have h1 := dist_lt_of_mem_unitSquare hz' hz
  have h2 := infDist_le_infDist_add_dist (s := unitSquare m) (x := y) (y := z)
  have h3 := dist_triangle y z' z
  linarith [hy m hm]

/-- The gradient of `χ_F` vanishes at distance at least `15` from every square of `F`, since
`χ_F` vanishes on the ball of radius `1/2` about such a point. -/
theorem fderiv_cutF_eq_zero {F : Set (Fin 2 → ℤ)} {y : Plane}
    (hy : ∀ m ∈ F, 15 ≤ infDist y (unitSquare m)) : fderiv ℝ (cutF F) y = 0 := by
  have h : cutF F =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)] with y' hy'
    refine cutF_eq_zero fun m hm => ?_
    have h1 := infDist_le_infDist_add_dist (s := unitSquare m) (x := y) (y := y')
    have h2 : dist y y' < 1 / 2 := by rw [dist_comm]; exact hy'
    linarith [hy m hm]
  rw [h.fderiv_eq, fderiv_const_apply]

/-- The `15`-neighbourhood `N_Q` of a unit square lies in a box of side `31`, so `|N_Q| ≤ 31²`. -/
private theorem volume_nbhd_le (m : Fin 2 → ℤ) :
    volume {y : Plane | infDist y (unitSquare m) < 15} ≤ 961 := by
  have hne : (unitSquare m).Nonempty := nonempty_of_measure_ne_zero (μ := volume)
    (by rw [Oneside.volume_unitSquare]; exact one_ne_zero)
  have hsub : {y : Plane | infDist y (unitSquare m) < 15} ⊆ (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      Icc (fun a => (m a : ℝ) - 15) (fun a => (m a : ℝ) + 16) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (infDist_lt_iff hne).1 hy
    have hc : ∀ a, |y a - z a| < 15 := fun a =>
      lt_of_le_of_lt (by rw [← Real.dist_eq]; exact PiLp.dist_apply_le y z a) hyz
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 := (abs_lt.1 (hc a)).1
      obtain ⟨h2, h3⟩ := hz a
      show (m a : ℝ) - 15 ≤ y a
      linarith
    · have h1 := (abs_lt.1 (hc a)).2
      obtain ⟨h2, h3⟩ := hz a
      show y a ≤ (m a : ℝ) + 16
      linarith
  calc volume {y : Plane | infDist y (unitSquare m) < 15}
      ≤ volume ((WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
          Icc (fun a => (m a : ℝ) - 15) (fun a => (m a : ℝ) + 16)) := measure_mono hsub
    _ = 961 := by
      rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
      have e : ∀ a : Fin 2, ((m a : ℝ) + 16) - ((m a : ℝ) - 15) = 31 := fun a => by ring
      simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by norm_num)]
      norm_num

/-- If `g ≤ Σ_i c_i 1_{N_{q_i}}` almost everywhere, with `c_i ≥ 0` and `N_Q` the
`15`-neighbourhood of `Q`, then `∫ g ≤ 961 Σ_i c_i`. -/
private theorem integral_le_of_ae_le_sum {ι : Type*} [Fintype ι] (q : ι → Fin 2 → ℤ) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) {g : Plane → ℝ}
    (hg : ∀ᵐ y, g y ≤ ∑ i, {y : Plane | infDist y (unitSquare (q i)) < 15}.indicator
      (fun _ => c i) y) :
    ∫ y, g y ≤ 961 * ∑ i, c i := by
  have hmeas : ∀ i, MeasurableSet {y : Plane | infDist y (unitSquare (q i)) < 15} := fun i =>
    (isOpen_lt (continuous_infDist_pt _) continuous_const).measurableSet
  have hvol : ∀ i, volume {y : Plane | infDist y (unitSquare (q i)) < 15} ≠ ⊤ := fun i =>
    ((volume_nbhd_le (q i)).trans_lt (by norm_num)).ne
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable ({y : Plane | infDist y (unitSquare (q i)) < 15}.indicator (fun _ => c i)) :=
    fun i _ => (integrableOn_const (hvol i)).integrable_indicator (hmeas i)
  have hsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
  by_cases hgi : Integrable g
  · calc ∫ y, g y ≤ ∫ y, ∑ i, {y : Plane | infDist y (unitSquare (q i)) < 15}.indicator
          (fun _ => c i) y := integral_mono_ae hgi (integrable_finsetSum _ hint) hg
      _ = ∑ i, volume.real {y : Plane | infDist y (unitSquare (q i)) < 15} * c i := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_indicator_const _ (hmeas i), smul_eq_mul]
      _ ≤ ∑ i, 961 * c i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hc i)
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
            ((volume_nbhd_le _).trans_eq (by norm_num))
      _ = 961 * ∑ i, c i := (Finset.mul_sum _ _ _).symm
  · rw [integral_undef hgi]
    exact mul_nonneg (by norm_num) hsum

/-- On the `15`-neighbourhood of a set `Q` at distance `D ≥ K/16 ≥ 125` from `x`, we have
`a|y − x| ≥ 20` and `L(a|y − x|) ≤ L(aD − 15a) ≤ √2 e^{30} L(aD)`. -/
private theorem decay_on_nbhd {a K : ℝ} {x y : Plane} {Q : Set Plane} (ha1 : 1 / 2 ≤ a)
    (ha2 : a ≤ 2) (hK : 2000 ≤ K) (hD : K / 16 ≤ infDist x Q) (hy : infDist y Q < 15) :
    20 ≤ a * dist y x ∧ Lfun (a * dist y x) ≤ √2 * Real.exp 30 * Lfun (a * infDist x Q) := by
  have h1 := infDist_le_infDist_add_dist (s := Q) (x := x) (y := y)
  rw [dist_comm] at h1
  set D := infDist x Q
  have hD125 : 125 ≤ D := by linarith
  have hyx : D - 15 ≤ dist y x := by linarith
  have ha0 : 0 ≤ a := by linarith
  refine ⟨by nlinarith, ?_⟩
  calc Lfun (a * dist y x) ≤ Lfun (a * D - 15 * a) :=
        OneSiteKernel.Lfun_anti (by nlinarith) (by nlinarith)
    _ ≤ √2 * Real.exp (15 * a) * Lfun (a * D) :=
        OneSiteKernel.Lfun_sub_le (by linarith) (by nlinarith)
    _ ≤ √2 * Real.exp 30 * Lfun (a * D) := by
        have := OneSiteKernel.Lfun_nonneg (a * D)
        gcongr
        linarith

/-- **The localized energy near `F`** (lines 1589–1593): if `u` and `f` decay like
`L(a|y − x|)` where `a|y − x| ≥ 20`, and every square of the finite set `F` is at distance at least
`K/16` from `x`, then `∫ χ_F² f u + ∫ |∇χ_F|² u² ≤ A (C₁C₂ + C₁²) Σ_{Q ∈ F} L(a dist(x, Q))²`. -/
theorem loc_le_bSum : ∃ A : ℝ, 0 < A ∧ ∀ (a K C₁ C₂ : ℝ) (x : Plane) (F : Set (Fin 2 → ℤ)),
    1 / 2 ≤ a → a ≤ 2 → 0 ≤ C₁ → 0 ≤ C₂ → F.Finite →
    (∀ m ∈ F, K / 16 ≤ infDist x (unitSquare m)) → 2000 ≤ K →
    ∀ u f : Lp ℝ 2 (volume : Measure Plane),
    (∀ᵐ y, 20 ≤ a * dist y x → |u y| ≤ C₁ * Lfun (a * dist y x)) →
    (∀ᵐ y, 20 ≤ a * dist y x → |f y| ≤ C₂ * Lfun (a * dist y x)) →
    (∫ y, cutF F y ^ 2 * f y * u y) + ∫ y, ‖fderiv ℝ (cutF F) y‖ ^ 2 * u y ^ 2 ≤
      A * (C₁ * C₂ + C₁ ^ 2) *
        ∑' m : {m : Fin 2 → ℤ // m ∈ F}, Lfun (a * infDist x (unitSquare m.1)) ^ 2 := by
  obtain ⟨B₁, -, hB⟩ := cutoff_cutF
  refine ⟨961 * (2 * Real.exp 60) * (1 + B₁ ^ 2), by positivity, ?_⟩
  intro a K C₁ C₂ x F ha1 ha2 hC₁ hC₂ hF hFK hK u f hu hf
  have : Fintype {m : Fin 2 → ℤ // m ∈ F} := hF.fintype
  rw [tsum_fintype]
  have hM : (√2 * Real.exp 30) ^ 2 = 2 * Real.exp 60 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.exp_add]
    norm_num
  set S := ∑ m : {m : Fin 2 → ℤ // m ∈ F}, Lfun (a * infDist x (unitSquare m.1)) ^ 2 with hS_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ => sq_nonneg _
  have h1 : ∫ y, cutF F y ^ 2 * f y * u y ≤ 961 * (2 * Real.exp 60 * (C₁ * C₂) * S) := by
    rw [hS_def, Finset.mul_sum]
    refine integral_le_of_ae_le_sum Subtype.val (fun m => by positivity) ?_
    filter_upwards [hu, hf] with y hyu hyf
    have hsum0 : 0 ≤ ∑ m : {m : Fin 2 → ℤ // m ∈ F},
        {y : Plane | infDist y (unitSquare m.1) < 15}.indicator
          (fun _ => 2 * Real.exp 60 * (C₁ * C₂) * Lfun (a * infDist x (unitSquare m.1)) ^ 2) y :=
      Finset.sum_nonneg fun m _ => indicator_nonneg (fun _ _ => by positivity) _
    by_cases hy : ∃ m ∈ F, infDist y (unitSquare m) < 29 / 2
    · obtain ⟨m, hm, hym⟩ := hy
      have hym' : infDist y (unitSquare m) < 15 := by linarith
      obtain ⟨h20, hLy⟩ := decay_on_nbhd ha1 ha2 hK (hFK m hm) hym'
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ => indicator_nonneg (fun _ _ => by positivity) _) (Finset.mem_univ ⟨m, hm⟩))
      rw [indicator_of_mem (show y ∈ {y : Plane | infDist y (unitSquare m) < 15} from hym')]
      have hc := ElimCut.chi_mem (nearSq F) y
      have hc2 : cutF F y ^ 2 ≤ 1 := pow_le_one₀ hc.1 hc.2
      have hfu : |f y| * |u y| ≤ (C₂ * (√2 * Real.exp 30 * Lfun (a * infDist x (unitSquare m)))) *
          (C₁ * (√2 * Real.exp 30 * Lfun (a * infDist x (unitSquare m)))) :=
        mul_le_mul ((hyf h20).trans (by gcongr)) ((hyu h20).trans (by gcongr)) (abs_nonneg _)
          (by have := OneSiteKernel.Lfun_nonneg (a * infDist x (unitSquare m)); positivity)
      calc cutF F y ^ 2 * f y * u y ≤ |cutF F y ^ 2 * f y * u y| := le_abs_self _
        _ = cutF F y ^ 2 * (|f y| * |u y|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
        _ ≤ |f y| * |u y| := mul_le_of_le_one_left (by positivity) hc2
        _ ≤ (C₂ * (√2 * Real.exp 30 * Lfun (a * infDist x (unitSquare m)))) *
              (C₁ * (√2 * Real.exp 30 * Lfun (a * infDist x (unitSquare m)))) := hfu
        _ = 2 * Real.exp 60 * (C₁ * C₂) * Lfun (a * infDist x (unitSquare m)) ^ 2 := by
            rw [← hM]
            ring
    · push Not at hy
      exact (by rw [cutF_eq_zero hy]; ring : cutF F y ^ 2 * f y * u y = 0).trans_le hsum0
  have h2 : ∫ y, ‖fderiv ℝ (cutF F) y‖ ^ 2 * u y ^ 2 ≤
      961 * (2 * Real.exp 60 * (B₁ ^ 2 * C₁ ^ 2) * S) := by
    rw [hS_def, Finset.mul_sum]
    refine integral_le_of_ae_le_sum Subtype.val (fun m => by positivity) ?_
    filter_upwards [hu] with y hyu
    have hsum0 : 0 ≤ ∑ m : {m : Fin 2 → ℤ // m ∈ F},
        {y : Plane | infDist y (unitSquare m.1) < 15}.indicator
          (fun _ => 2 * Real.exp 60 * (B₁ ^ 2 * C₁ ^ 2) *
            Lfun (a * infDist x (unitSquare m.1)) ^ 2) y :=
      Finset.sum_nonneg fun m _ => indicator_nonneg (fun _ _ => by positivity) _
    by_cases hy : ∃ m ∈ F, infDist y (unitSquare m) < 15
    · obtain ⟨m, hm, hym⟩ := hy
      obtain ⟨h20, hLy⟩ := decay_on_nbhd ha1 ha2 hK (hFK m hm) hym
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ => indicator_nonneg (fun _ _ => by positivity) _) (Finset.mem_univ ⟨m, hm⟩))
      rw [indicator_of_mem (show y ∈ {y : Plane | infDist y (unitSquare m) < 15} from hym)]
      have hu' : |u y| ≤ C₁ * (√2 * Real.exp 30 * Lfun (a * infDist x (unitSquare m))) :=
        (hyu h20).trans (by gcongr)
      have hg := (hB F).grad_bdd y
      calc ‖fderiv ℝ (cutF F) y‖ ^ 2 * u y ^ 2 = ‖fderiv ℝ (cutF F) y‖ ^ 2 * |u y| ^ 2 := by
            rw [sq_abs]
        _ ≤ B₁ ^ 2 * (C₁ * (√2 * Real.exp 30 * Lfun (a * infDist x (unitSquare m)))) ^ 2 := by
            gcongr
        _ = _ := by rw [mul_pow, mul_pow, hM]; ring
    · push Not at hy
      exact (by rw [fderiv_cutF_eq_zero hy]; simp :
        ‖fderiv ℝ (cutF F) y‖ ^ 2 * u y ^ 2 = 0).trans_le hsum0
  have key : 961 * (2 * Real.exp 60) * (1 + B₁ ^ 2) * (C₁ * C₂ + C₁ ^ 2) * S -
      (961 * (2 * Real.exp 60 * (C₁ * C₂) * S) + 961 * (2 * Real.exp 60 * (B₁ ^ 2 * C₁ ^ 2) * S)) =
      961 * (2 * Real.exp 60) * S * (C₁ ^ 2 + B₁ ^ 2 * C₁ * C₂) := by
    ring
  have hpos : 0 ≤ 961 * (2 * Real.exp 60) * S * (C₁ ^ 2 + B₁ ^ 2 * C₁ * C₂) := by positivity
  linarith

end LTSmallExp.Comparison.FastF
