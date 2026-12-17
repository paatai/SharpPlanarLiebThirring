import LTSmallExp.Statement

/-!
# The Hardy–Littlewood maximal theorem on the plane

For `f : ℝ² → ℝ` the centered maximal function is `M f (x) = sup_{r > 0} ⨍_{B(x,r)} |f|`, with
values in `[0, ∞]` (`maxFn`). Areas of discs scale as `|B(x, r)| = r² |B(0, 1)|`.

* `M f` is lower semicontinuous, hence measurable, for every `f`: if `t < ⨍_{B(x,r)} |f|` and
  `|x' - x| < δ`, then `B(x, r) ⊆ B(x', r + δ)`, so
  `⨍_{B(x', r+δ)} |f| ≥ (r/(r+δ))² ⨍_{B(x,r)} |f| > t` for small `δ > 0`.
* A disc of radius `ρ` containing `y` lies in `B(y, 2ρ)`, which has four times its area, so the
  average of `|f|` over a disc containing `y` is at most `4 M f (y)`.
* Weak type `(1,1)`: `|{M f > t}| ≤ 25 ‖f‖₁ / t`. The set `{M f > t}` is open, so it suffices to
  bound `|K|` for compact `K ⊆ {M f > t}`. Cover `K` by finitely many discs `B` with
  `t |B| < ∫_B |f|`; the Vitali covering lemma gives a disjoint subfamily whose concentric
  enlargements by the factor `5` cover `K`, whence `|K| ≤ 25 ∑ |B| ≤ (25/t) ∫ |f|`.
* Strong type `(q,q)`, uniformly in `q ≥ 2`: `‖M f‖_q ≤ 15 ‖f‖_q`. Splitting `f` at height `t/2`
  gives `M f ≤ M (f 1_{|f| > t/2}) + t/2`, hence `|{M f > t}| ≤ (50/t) ∫_{|f| > t/2} |f|`. The layer
  cake formula `∫ (M f)^q = q ∫_0^∞ t^{q-1} |{M f > t}| dt` and Tonelli's theorem then give
  `∫ (M f)^q ≤ 50 · 2^{q-1} q/(q-1) ∫ |f|^q ≤ 15^q ∫ |f|^q`. In particular, for `f ∈ Lᵠ` the
  maximal function lies in `Lᵠ` and is finite almost everywhere.

These are the properties of the maximal function used in the paper (lines 1166–1168, 1336 and
1396): measurability (M1), boundedness on `Lᵠ` uniformly in `q ≥ 2` (M2), and the comparison of
averages over discs containing a point with the maximal function at that point (M3).
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp

/-! ### Areas of discs -/

/-- `|B(x, r)| = r² |B(0, 1)|`. -/
theorem volume_ball_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (r ^ 2) * volume (ball (0 : Plane) 1) := by
  rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin]

/-- Discs of positive radius have positive area. -/
theorem volume_ball_plane_pos (x : Plane) {r : ℝ} (hr : 0 < r) : 0 < volume (ball x r) :=
  measure_ball_pos volume x hr

/-- Discs have finite area. -/
theorem volume_ball_plane_ne_top (x : Plane) (r : ℝ) : volume (ball x r) ≠ ∞ :=
  measure_ball_lt_top.ne

/-- Dilating a disc by the factor `a ≥ 0` multiplies its area by `a²`, whatever the centres. -/
theorem volume_ball_plane_mul (x y : Plane) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    volume (ball y (a * r)) = ENNReal.ofReal (a ^ 2) * volume (ball x r) := by
  rw [volume_ball_plane y (mul_nonneg ha hr), volume_ball_plane x hr, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg a), mul_assoc]

/-! ### The maximal function -/

/-- The centered Hardy–Littlewood maximal function `M f (x) = sup_{r>0} ⨍_{B(x,r)} |f|`. -/
def maxFn (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖f y‖ₑ

/-- The average of `|f|` over a disc centred at `x` is at most `M f (x)`. -/
theorem laverage_ball_le_maxFn (f : Plane → ℝ) (x : Plane) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in ball x r, ‖f y‖ₑ ≤ maxFn f x :=
  le_iSup₂ (f := fun r (_ : 0 < r) => ⨍⁻ y in ball x r, ‖f y‖ₑ) r hr

/-- `M f` depends only on the a.e. class of `f`. -/
theorem maxFn_congr_ae {f g : Plane → ℝ} (h : f =ᵐ[volume] g) : maxFn f = maxFn g := by
  funext x
  have hfg : ∀ r : ℝ, ⨍⁻ y in ball x r, ‖f y‖ₑ = ⨍⁻ y in ball x r, ‖g y‖ₑ := fun r =>
    laverage_congr (ae_restrict_of_ae (h.mono fun y hy => by simp only [hy]))
  simp only [maxFn, hfg]

/-- If `|f| ≤ |g| + c` pointwise, then `M f ≤ M g + c`. -/
theorem maxFn_le_maxFn_add {f g : Plane → ℝ} {c : ℝ≥0∞} (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ + c)
    (x : Plane) : maxFn f x ≤ maxFn g x + c := by
  refine iSup₂_le fun r hr => ?_
  calc ⨍⁻ y in ball x r, ‖f y‖ₑ ≤ ⨍⁻ y in ball x r, (‖g y‖ₑ + c) :=
        laverage_mono_ae (Filter.Eventually.of_forall h)
    _ = (⨍⁻ y in ball x r, ‖g y‖ₑ) + c := by
        rw [setLAverage_eq, setLAverage_eq, lintegral_add_right _ measurable_const,
          setLIntegral_const, ENNReal.add_div,
          ENNReal.mul_div_cancel_right (volume_ball_plane_pos x hr).ne'
            (volume_ball_plane_ne_top x r)]
    _ ≤ maxFn g x + c := by
        gcongr
        exact laverage_ball_le_maxFn g x hr

/-- `∫_s |f| ≤ |B(y, R)| M f (y)` whenever `s ⊆ B(y, R)`. -/
theorem setLIntegral_le_volume_ball_mul_maxFn (f : Plane → ℝ) {s : Set Plane} {y : Plane}
    {R : ℝ} (hR : 0 < R) (hs : s ⊆ ball y R) :
    ∫⁻ z in s, ‖f z‖ₑ ≤ volume (ball y R) * maxFn f y := by
  calc ∫⁻ z in s, ‖f z‖ₑ ≤ ∫⁻ z in ball y R, ‖f z‖ₑ := lintegral_mono_set hs
    _ = volume (ball y R) * ⨍⁻ z in ball y R, ‖f z‖ₑ :=
        (measure_mul_setLAverage _ (volume_ball_plane_ne_top y R)).symm
    _ ≤ volume (ball y R) * maxFn f y := by
        gcongr
        exact laverage_ball_le_maxFn f y hR

/-- (M3) The average of `|f|` over a disc `B(x, ρ)` containing `y` is at most `4 M f (y)`: the
disc lies in `B(y, 2ρ)`, which has four times its area. -/
theorem laverage_ball_le_four_maxFn (f : Plane → ℝ) {x y : Plane} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : y ∈ ball x ρ) : ⨍⁻ z in ball x ρ, ‖f z‖ₑ ≤ 4 * maxFn f y := by
  have hsub : ball x ρ ⊆ ball y (2 * ρ) := by
    intro z hz
    rw [mem_ball] at hz hy ⊢
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ < ρ + ρ := add_lt_add hz (by rwa [dist_comm])
      _ = 2 * ρ := by ring
  have h := setLIntegral_le_volume_ball_mul_maxFn f (by positivity) hsub
  rw [volume_ball_plane_mul x y zero_le_two hρ.le] at h
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul (h.trans_eq ?_)
  rw [show ENNReal.ofReal (2 ^ 2) = 4 by norm_num]
  ring

/-- `M f` is lower semicontinuous. -/
theorem lowerSemicontinuous_maxFn (f : Plane → ℝ) : LowerSemicontinuous (maxFn f) := by
  intro x t ht
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ht
  obtain ⟨hr0, hrt⟩ := lt_iSup_iff.1 hr
  have htop : t ≠ ∞ := ne_top_of_lt hrt
  have hc : volume (ball (0 : Plane) 1) ≠ ∞ := volume_ball_plane_ne_top 0 1
  rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (volume_ball_plane_pos x hr0).ne')
    (Or.inl (volume_ball_plane_ne_top x r)), volume_ball_plane x hr0.le] at hrt
  have hcont : Continuous fun s : ℝ =>
      t * (ENNReal.ofReal (s ^ 2) * volume (ball (0 : Plane) 1)) :=
    (ENNReal.continuous_const_mul htop).comp
      ((ENNReal.continuous_mul_const hc).comp (ENNReal.continuous_ofReal.comp (continuous_pow 2)))
  obtain ⟨s, hrs, hs⟩ := ((hcont.tendsto r).eventually (gt_mem_nhds hrt)).exists_gt
  have hs0 : 0 < s := hr0.trans hrs
  filter_upwards [ball_mem_nhds x (sub_pos.2 hrs)] with x' hx'
  have hsub : ball x r ⊆ ball x' s := by
    intro z hz
    rw [mem_ball] at hz hx' ⊢
    calc dist z x' ≤ dist z x + dist x x' := dist_triangle z x x'
      _ < r + (s - r) := add_lt_add hz (by rwa [dist_comm])
      _ = s := by ring
  calc t < (∫⁻ y in ball x' s, ‖f y‖ₑ) / volume (ball x' s) := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (volume_ball_plane_pos x' hs0).ne')
          (Or.inl (volume_ball_plane_ne_top x' s)), volume_ball_plane x' hs0.le]
        exact hs.trans_le (lintegral_mono_set hsub)
    _ = ⨍⁻ y in ball x' s, ‖f y‖ₑ := (setLAverage_eq _ _ _).symm
    _ ≤ maxFn f x' := laverage_ball_le_maxFn f x' hs0

/-- (M1) `M f` is measurable, for every `f`. -/
theorem measurable_maxFn (f : Plane → ℝ) : Measurable (maxFn f) :=
  (lowerSemicontinuous_maxFn f).measurable

/-! ### Weak type `(1,1)` -/

/-- The weak type `(1,1)` estimate `|{M f > t}| ≤ 25 ‖f‖₁ / t`, for every `f`. -/
theorem meas_lt_maxFn_le' (f : Plane → ℝ) {t : ℝ≥0∞} (ht : t ≠ 0) :
    volume {x | t < maxFn f x} ≤ 25 * (∫⁻ y, ‖f y‖ₑ) / t := by
  rcases eq_or_ne t ∞ with rfl | htop
  · simp
  have hopen : IsOpen {x | t < maxFn f x} := (lowerSemicontinuous_maxFn f).isOpen_preimage t
  rw [hopen.measure_eq_iSup_isCompact volume]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  have hex : ∀ x ∈ K, ∃ r, 0 < r ∧ t < ⨍⁻ y in ball x r, ‖f y‖ₑ := by
    intro x hx
    have hx' : t < maxFn f x := hKU hx
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 hx'
    obtain ⟨hr0, hrt⟩ := lt_iSup_iff.1 hr
    exact ⟨r, hr0, hrt⟩
  choose! r hr0 hrt using hex
  obtain ⟨S, hSK, hKS⟩ := hK.elim_nhds_subcover (fun x => ball x (r x))
    fun x hx => ball_mem_nhds x (hr0 x hx)
  obtain ⟨R, hR⟩ := (S.finite_toSet.image r).bddAbove
  obtain ⟨u, huS, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (S : Set Plane) id r R (fun a ha => hR (Set.mem_image_of_mem r ha)) 5 (by norm_num)
  obtain ⟨u, rfl⟩ := (S.finite_toSet.subset huS).exists_finset_coe
  have hdisj : (u : Set Plane).PairwiseDisjoint fun b => ball b (r b) := hudisj
  have huK : ∀ b ∈ u, b ∈ K := fun b hb => hSK b (huS hb)
  have hball : ∀ b ∈ u, volume (ball b (r b)) ≤ (∫⁻ y in ball b (r b), ‖f y‖ₑ) / t := by
    intro b hb
    have h1 := hrt b (huK b hb)
    rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt
      (Or.inl (volume_ball_plane_pos b (hr0 b (huK b hb))).ne')
      (Or.inl (volume_ball_plane_ne_top b _))] at h1
    rw [ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl htop), mul_comm]
    exact h1.le
  calc volume K ≤ volume (⋃ b ∈ u, ball b (5 * r b)) := by
        refine measure_mono fun z hz => ?_
        obtain ⟨a, haS, hza⟩ := Set.mem_iUnion₂.1 (hKS hz)
        obtain ⟨b, hbu, hab⟩ := hucov a haS
        exact Set.mem_iUnion₂.2 ⟨b, hbu, hab hza⟩
    _ ≤ ∑ b ∈ u, volume (ball b (5 * r b)) := measure_biUnion_finset_le u _
    _ = ∑ b ∈ u, 25 * volume (ball b (r b)) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [volume_ball_plane_mul b b (by norm_num) (hr0 b (huK b hb)).le]
        norm_num
    _ ≤ ∑ b ∈ u, 25 * ((∫⁻ y in ball b (r b), ‖f y‖ₑ) / t) := by
        gcongr with b hb
        exact hball b hb
    _ = 25 * (∫⁻ y in ⋃ b ∈ u, ball b (r b), ‖f y‖ₑ) / t := by
        rw [lintegral_biUnion_finset hdisj (fun b _ => measurableSet_ball)]
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ 25 * (∫⁻ y, ‖f y‖ₑ) / t := by
        gcongr
        exact Measure.restrict_le_self

/-- Weak type `(1,1)`: `|{M f > t}| ≤ C ‖f‖₁ / t` (with `C = 25`). -/
theorem meas_lt_maxFn_le : ∃ C : NNReal, ∀ f : Plane → ℝ, AEStronglyMeasurable f volume →
    ∀ t : ℝ≥0∞, t ≠ 0 → volume {x | t < maxFn f x} ≤ C * (∫⁻ y, ‖f y‖ₑ) / t :=
  ⟨25, fun f _ _ ht => by simpa using meas_lt_maxFn_le' f ht⟩

/-! ### The layer cake formula in `[0, ∞]` -/

/-- `∫_0^b s^{p-1} ds = b^p / p` for `b ≥ 0` and `p > 0`. -/
theorem lintegral_Ioi_indicator_Iio_rpow {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) :
    ∫⁻ s in Set.Ioi 0, (Set.Iio b).indicator (fun s => ENNReal.ofReal (s ^ (p - 1))) s =
      ENNReal.ofReal (b ^ p / p) := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.mono_set
      Set.Ioo_subset_Ioc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _

/-- `a^p = p ∫_0^∞ s^{p-1} 1_{s < a} ds` for `a ∈ [0, ∞]` and `p > 0`. -/
theorem rpow_eq_mul_lintegral_indicator (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ENNReal.ofReal p * ∫⁻ s in Set.Ioi 0,
      {s : ℝ | ENNReal.ofReal s < a}.indicator (fun s => ENNReal.ofReal (s ^ (p - 1))) s := by
  rcases eq_or_ne a ∞ with rfl | ha
  · have hinf : ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (s ^ (p - 1)) = ∞ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
      have hpc : 0 ≤ p * c := mul_nonneg hp.le c.2
      have hb : 0 ≤ (p * c) ^ p⁻¹ := Real.rpow_nonneg hpc _
      calc (c : ℝ≥0∞) = ENNReal.ofReal (((p * c) ^ p⁻¹) ^ p / p) := by
            rw [Real.rpow_inv_rpow hpc hp.ne', mul_div_cancel_left₀ _ hp.ne',
              ENNReal.ofReal_coe_nnreal]
        _ = ∫⁻ s in Set.Ioi 0,
              (Set.Iio ((p * c) ^ p⁻¹)).indicator (fun s => ENNReal.ofReal (s ^ (p - 1))) s :=
            (lintegral_Ioi_indicator_Iio_rpow hb hp).symm
        _ ≤ ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (s ^ (p - 1)) :=
            lintegral_mono (Set.indicator_le_self _ _)
    simp only [ENNReal.ofReal_lt_top, Set.ofPred_true, Set.indicator_univ, hinf,
      ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']
  · obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ ENNReal.ofReal b = a :=
      ⟨a.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha⟩
    have heq : ∫⁻ s in Set.Ioi 0, {s : ℝ | ENNReal.ofReal s < ENNReal.ofReal b}.indicator
          (fun s => ENNReal.ofReal (s ^ (p - 1))) s =
        ∫⁻ s in Set.Ioi 0, (Set.Iio b).indicator (fun s => ENNReal.ofReal (s ^ (p - 1))) s := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hsb : ENNReal.ofReal s < ENNReal.ofReal b ↔ s < b := by
        rw [ENNReal.ofReal_lt_ofReal_iff']
        exact ⟨fun h => h.1, fun h => ⟨h, (Set.mem_Ioi.1 hs).trans h⟩⟩
      by_cases h : s < b
      · rw [Set.indicator_of_mem (hsb.2 h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt hsb.1 h), Set.indicator_of_notMem h]
    rw [heq, lintegral_Ioi_indicator_Iio_rpow hb hp, ← ENNReal.ofReal_mul hp.le,
      mul_div_cancel₀ _ hp.ne', ENNReal.ofReal_rpow_of_nonneg hb hp.le]

/-- The layer cake formula `∫ F^p = p ∫_0^∞ s^{p-1} |{F > s}| ds` for measurable
`F : ℝ² → [0, ∞]` and `p > 0`. -/
theorem lintegral_rpow_eq_lintegral_volume_lt {F : Plane → ℝ≥0∞} (hF : Measurable F) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ x, F x ^ p = ENNReal.ofReal p *
      ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (s ^ (p - 1)) * volume {x | ENNReal.ofReal s < F x} := by
  simp_rw [rpow_eq_mul_lintegral_indicator _ hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
  · congr 1
    refine lintegral_congr fun s => ?_
    rw [← lintegral_indicator_const (measurableSet_lt measurable_const hF)]
    refine lintegral_congr fun x => ?_
    by_cases h : ENNReal.ofReal s < F x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  · have hE : MeasurableSet {z : Plane × ℝ | ENNReal.ofReal z.2 < F z.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
    have h : Function.uncurry (fun x s => {s : ℝ | ENNReal.ofReal s < F x}.indicator
        (fun s => ENNReal.ofReal (s ^ (p - 1))) s) =
        {z : Plane × ℝ | ENNReal.ofReal z.2 < F z.1}.indicator
          (fun z => ENNReal.ofReal (z.2 ^ (p - 1))) := by
      funext z
      by_cases hz : ENNReal.ofReal z.2 < F z.1
      · simp only [Function.uncurry,
          Set.indicator_of_mem (show z.2 ∈ {s : ℝ | ENNReal.ofReal s < F z.1} from hz),
          Set.indicator_of_mem (show z ∈ {z : Plane × ℝ | ENNReal.ofReal z.2 < F z.1} from hz)]
      · simp only [Function.uncurry,
          Set.indicator_of_notMem (show z.2 ∉ {s : ℝ | ENNReal.ofReal s < F z.1} from hz),
          Set.indicator_of_notMem (show z ∉ {z : Plane × ℝ | ENNReal.ofReal z.2 < F z.1} from hz)]
    rw [h]
    exact (((measurable_snd.pow_const _).ennreal_ofReal).indicator hE).aemeasurable

/-! ### Strong type `(q,q)` -/

/-- Splitting `f` at height `s/2`: `|{M f > s}| ≤ 25 ∫_{|f| > s/2} |f| / (s/2)` for `s > 0`. -/
theorem volume_lt_maxFn_le_of_pos (f : Plane → ℝ) {s : ℝ} (hs : 0 < s) :
    volume {x | ENNReal.ofReal s < maxFn f x} ≤
      25 * (∫⁻ y, {y | s < 2 * ‖f y‖}.indicator (fun y => ‖f y‖ₑ) y) /
        ENNReal.ofReal (s / 2) := by
  have hle : ∀ y, ‖f y‖ₑ ≤ ‖{y | s < 2 * ‖f y‖}.indicator f y‖ₑ + ENNReal.ofReal (s / 2) := by
    intro y
    by_cases hy : s < 2 * ‖f y‖
    · rw [Set.indicator_of_mem (show y ∈ {y | s < 2 * ‖f y‖} from hy)]
      exact le_self_add
    · rw [Set.indicator_of_notMem (show y ∉ {y | s < 2 * ‖f y‖} from hy), eNorm_zero, zero_add,
        ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hs2 : ENNReal.ofReal s = ENNReal.ofReal (s / 2) + ENNReal.ofReal (s / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hsub : {x | ENNReal.ofReal s < maxFn f x} ⊆
      {x | ENNReal.ofReal (s / 2) < maxFn ({y | s < 2 * ‖f y‖}.indicator f) x} := by
    intro x hx
    have h1 := (show ENNReal.ofReal s < maxFn f x from hx).trans_le (maxFn_le_maxFn_add hle x)
    rwa [hs2, ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top] at h1
  calc volume {x | ENNReal.ofReal s < maxFn f x}
      ≤ volume {x | ENNReal.ofReal (s / 2) < maxFn ({y | s < 2 * ‖f y‖}.indicator f) x} :=
        measure_mono hsub
    _ ≤ 25 * (∫⁻ y, ‖{y | s < 2 * ‖f y‖}.indicator f y‖ₑ) / ENNReal.ofReal (s / 2) :=
        meas_lt_maxFn_le' _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ = 25 * (∫⁻ y, {y | s < 2 * ‖f y‖}.indicator (fun y => ‖f y‖ₑ) y) /
          ENNReal.ofReal (s / 2) := by
        simp_rw [eNorm_indicator_eq_indicator_eNorm]

/-- `q · 50 · 2^{q-1}/(q-1) ≤ 15^q` for `q ≥ 2`. -/
private theorem maximal_constant_le {q : ℝ} (hq : 2 ≤ q) :
    q * 50 * (2 ^ (q - 1) / (q - 1)) ≤ 15 ^ q := by
  have hq1 : 0 < q - 1 := by linarith
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have h75 : (225 / 4 : ℝ) ≤ (15 / 2) ^ q := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 15 / 2 by norm_num) hq
    rw [Real.rpow_two] at h
    linarith
  have h15 : (15 : ℝ) ^ q = 2 ^ q * (15 / 2) ^ q := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [Real.rpow_sub_one two_ne_zero, h15, div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg h2q.le hq1.le) (sub_nonneg.2 h75),
    mul_nonneg h2q.le (sub_nonneg.2 hq)]

/-- `∫ (M f)^q ≤ 15^q ∫ |f|^q` for measurable `f` and `q ≥ 2`. -/
theorem lintegral_maxFn_rpow_le {f : Plane → ℝ} (hf : Measurable f) {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ x, maxFn f x ^ q ≤ 15 ^ q * ∫⁻ y, ‖f y‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  let Ψ : ℝ → Plane → ℝ≥0∞ := fun s y =>
    ENNReal.ofReal (s ^ (q - 1 - 1)) * {y | s < 2 * ‖f y‖}.indicator (fun y => ‖f y‖ₑ) y
  have hΨm : Measurable (Function.uncurry Ψ) := by
    have hE : MeasurableSet {z : ℝ × Plane | z.1 < 2 * ‖f z.2‖} :=
      measurableSet_lt measurable_fst (measurable_const.mul (hf.comp measurable_snd).norm)
    have h : Function.uncurry Ψ = fun z : ℝ × Plane => ENNReal.ofReal (z.1 ^ (q - 1 - 1)) *
        {z : ℝ × Plane | z.1 < 2 * ‖f z.2‖}.indicator (fun z => ‖f z.2‖ₑ) z := by
      funext z
      by_cases hz : z.1 < 2 * ‖f z.2‖
      · simp only [Ψ, Function.uncurry,
          Set.indicator_of_mem (show z.2 ∈ {y | z.1 < 2 * ‖f y‖} from hz),
          Set.indicator_of_mem (show z ∈ {z : ℝ × Plane | z.1 < 2 * ‖f z.2‖} from hz)]
      · simp only [Ψ, Function.uncurry,
          Set.indicator_of_notMem (show z.2 ∉ {y | z.1 < 2 * ‖f y‖} from hz),
          Set.indicator_of_notMem (show z ∉ {z : ℝ × Plane | z.1 < 2 * ‖f z.2‖} from hz)]
    rw [h]
    exact (measurable_fst.pow_const _).ennreal_ofReal.mul
      (((hf.comp measurable_snd).eNorm).indicator hE)
  have hstep : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (q - 1)) * volume {x | ENNReal.ofReal s < maxFn f x} ≤
        50 * ∫⁻ y, Ψ s y := by
    intro s hs
    have hs0 : 0 < s := hs
    have h2 : ENNReal.ofReal (s / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hsq : ENNReal.ofReal (s ^ (q - 1)) =
        ENNReal.ofReal (s / 2) * (2 * ENNReal.ofReal (s ^ (q - 1 - 1))) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hs0.ne' (q - 1)]
      congr 1
      field_simp
    calc ENNReal.ofReal (s ^ (q - 1)) * volume {x | ENNReal.ofReal s < maxFn f x}
        ≤ ENNReal.ofReal (s ^ (q - 1)) *
            (25 * (∫⁻ y, {y | s < 2 * ‖f y‖}.indicator (fun y => ‖f y‖ₑ) y) /
              ENNReal.ofReal (s / 2)) := by
          gcongr
          exact volume_lt_maxFn_le_of_pos f hs0
      _ = 50 * (ENNReal.ofReal (s ^ (q - 1 - 1)) *
            ∫⁻ y, {y | s < 2 * ‖f y‖}.indicator (fun y => ‖f y‖ₑ) y) *
            (ENNReal.ofReal (s / 2) * (ENNReal.ofReal (s / 2))⁻¹) := by
          rw [hsq, ENNReal.div_eq_inv_mul]
          ring
      _ = 50 * ∫⁻ y, Ψ s y := by
          rw [ENNReal.mul_inv_cancel h2 ENNReal.ofReal_ne_top, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hinner : ∀ y, ∫⁻ s in Set.Ioi 0, Ψ s y =
      ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) * ‖f y‖ₑ ^ q := by
    intro y
    have h1 : ∀ s, Ψ s y = ‖f y‖ₑ *
        (Set.Iio (2 * ‖f y‖)).indicator (fun s => ENNReal.ofReal (s ^ (q - 1 - 1))) s := by
      intro s
      by_cases h : s < 2 * ‖f y‖
      · simp only [Ψ, Set.indicator_of_mem (show y ∈ {y | s < 2 * ‖f y‖} from h),
          Set.indicator_of_mem (show s ∈ Set.Iio (2 * ‖f y‖) from h)]
        exact mul_comm _ _
      · simp only [Ψ, Set.indicator_of_notMem (show y ∉ {y | s < 2 * ‖f y‖} from h),
          Set.indicator_of_notMem (show s ∉ Set.Iio (2 * ‖f y‖) from h), mul_zero]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ eNorm_ne_top,
      lintegral_Ioi_indicator_Iio_rpow (by positivity) hq1, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : ‖f y‖ ^ q = ‖f y‖ * ‖f y‖ ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]
    rw [Real.mul_rpow zero_le_two (norm_nonneg _), hpow]
    ring
  calc ∫⁻ x, maxFn f x ^ q
      = ENNReal.ofReal q * ∫⁻ s in Set.Ioi 0,
          ENNReal.ofReal (s ^ (q - 1)) * volume {x | ENNReal.ofReal s < maxFn f x} :=
        lintegral_rpow_eq_lintegral_volume_lt (measurable_maxFn f) hq0
    _ ≤ ENNReal.ofReal q * ∫⁻ s in Set.Ioi 0, 50 * ∫⁻ y, Ψ s y :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hstep) _
    _ = ENNReal.ofReal q * 50 * ∫⁻ y, ∫⁻ s in Set.Ioi 0, Ψ s y := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_lintegral_swap hΨm.aemeasurable,
          mul_assoc]
    _ = ENNReal.ofReal q * 50 * ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) *
          ∫⁻ y, ‖f y‖ₑ ^ q := by
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ 15 ^ q * ∫⁻ y, ‖f y‖ₑ ^ q := by
        gcongr
        rw [← ENNReal.ofReal_ofNat 50, ← ENNReal.ofReal_mul hq0.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 15,
          ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq0.le]
        exact ENNReal.ofReal_le_ofReal (maximal_constant_le hq)

/-- The strong type `(q,q)` estimate `‖M f‖_q ≤ 15 ‖f‖_q`, for `q ≥ 2`. -/
theorem eLpNorm_maxFn_le' {q : ℝ} (hq : 2 ≤ q) {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (maxFn f) (ENNReal.ofReal q) volume ≤ 15 * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  rw [maxFn_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  have hg : Measurable (hf.mk f) := hf.stronglyMeasurable_mk.measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_maxFn _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, maxFn (hf.mk f) x ^ q) ^ (1 / q)
      ≤ (15 ^ q * ∫⁻ y, ‖hf.mk f y‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_maxFn_rpow_le hg hq) (by positivity)
    _ = 15 * (∫⁻ y, ‖hf.mk f y‖ₑ ^ q) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- (M2) Strong type `(q,q)`: `‖M f‖_q ≤ C ‖f‖_q` with `C` uniform in `q ≥ 2` (`C = 15`). -/
theorem eLpNorm_maxFn_le : ∃ C : NNReal, ∀ q : ℝ, 2 ≤ q → ∀ f : Plane → ℝ,
    AEStronglyMeasurable f volume →
    eLpNorm (maxFn f) (ENNReal.ofReal q) volume ≤ C * eLpNorm f (ENNReal.ofReal q) volume :=
  ⟨15, fun _ hq _ hf => by simpa using eLpNorm_maxFn_le' hq hf⟩

/-- (M2) Strong type `(q,q)` on `Lᵠ`, with a constant uniform in `q ≥ 2` (`C = 15`). -/
theorem eLpNorm_maxFn_le_of_memLp : ∃ C : NNReal, ∀ q : ℝ, 2 ≤ q → ∀ f : Plane → ℝ,
    MemLp f (ENNReal.ofReal q) volume →
    eLpNorm (maxFn f) (ENNReal.ofReal q) volume ≤ C * eLpNorm f (ENNReal.ofReal q) volume :=
  ⟨15, fun _ hq _ hf => by simpa using eLpNorm_maxFn_le' hq hf.aestronglyMeasurable⟩

/-- `M f ∈ Lᵠ` whenever `f ∈ Lᵠ`, for `q ≥ 2`. -/
theorem memLp_maxFn {q : ℝ} (hq : 2 ≤ q) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) : MemLp (maxFn f) (ENNReal.ofReal q) volume :=
  memLp_iff.2 ((eLpNorm_maxFn_le' hq hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (memLp_iff.1 hf)))

/-- `M f < ∞` almost everywhere for `f ∈ Lᵠ`, `q ≥ 2`. -/
theorem ae_maxFn_ne_top {q : ℝ} (hq : 2 ≤ q) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) : ∀ᵐ y, maxFn f y ≠ ∞ := by
  have hq0 : 0 < q := by linarith
  have h := memLp_iff.1 (memLp_maxFn hq hf)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    (measurable_maxFn f).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h
  simp only [eNorm_eq_self] at h
  have hint : ∫⁻ y, maxFn f y ^ q ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h
    exact lt_irrefl _ h
  filter_upwards [ae_lt_top ((measurable_maxFn f).pow_const q) hint] with y hy
  exact ((ENNReal.rpow_lt_top_iff_of_pos hq0).1 hy).ne

/-- The strong type estimate `‖M f‖_q ≤ 15 ‖f‖_q` for the real-valued `y ↦ (M f (y)).toReal`,
`q ≥ 2`. -/
theorem eLpNorm_toReal_maxFn_le {q : ℝ} (hq : 2 ≤ q) {f : Plane → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun y => (maxFn f y).toReal) (ENNReal.ofReal q) volume ≤
      15 * eLpNorm f (ENNReal.ofReal q) volume := by
  refine le_trans ?_ (eLpNorm_maxFn_le' hq hf)
  refine eLpNorm_mono_eNorm (measurable_maxFn f).ennreal_toReal.aestronglyMeasurable fun y => ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self]
  exact ENNReal.ofReal_toReal_le

end LTSmallExp
