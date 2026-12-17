import LTSmallExp.Comparison.Fields.Band
import LTSmallExp.Comparison.Fields.Affine
import LTFixedRank.Shallow.Blocks.Resolvent.CutoffH1
import LTFixedRank.Spectral.BirmanSchwinger

/-!
# The local Sobolev bound (B3) and form bounds by unit squares (paper, lines 1209–1211)

(Blueprint: `docs/blueprint/comparison.md`, §4.1 (B3), §5.2, §6.1.) Paper, lines 1209–1211: for
`q = p` or `q = 1 + g/2`, `‖h‖²_{2q/(q-1)} ≤ C g^{-1} ‖h‖²_{H¹}` on unit squares, by extension,
Hausdorff–Young and Hölder with `(1+|ξ|²)^{-1/2} ∈ L^{2q}`. With `s = 2q/(q-1)` this is the local
Sobolev bound `‖h‖²_{L^s(Q)} ≤ C s ‖h‖²_{H¹}`, whose constant grows like `s` (`s ≤ 6/g` for both
values of `q`). Here the right side is taken over the `3 × 3` enlargement of the square, and no
extension operator is used: with a cutoff `χ = 1` on `Q`, supported in the enlargement, with
`|∇χ| ≤ C`, the global inequality `sobolev_sharp` (`Fields/Affine.lean`) applied to `χ h` gives the
bound. The enlargements overlap nine times, which is all that the summation over squares needs.

Consumers: the form bound `C g^{19}` of `Y₀` (line 1611, `q = 1 + g/2`), the bound
`∫ D_m |w|² ≤ e^{-cJ} ‖w‖²_{H¹}` (line 1443, `q = p`), `I_i ≤ e^{-cJ}` (line 1469) and (res)
(lines 1472–1506).

## Main statements
* `sobolev_H1`: `sobolev_sharp` extended from test functions to `H¹` (density and Fatou):
  `∫ |f|^s ≤ (A s)^{s/2} ‖f‖₂² ‖∇f‖₂^{s-2}` for `s ≥ 2`.
* `LocalSobolevBound C`: for `s ≥ 2`, `f ∈ H¹` and every lattice unit square `Q_n`,
  `‖f‖²_{L^s(Q_n)} ≤ C s (‖f‖²_{L²(Q_n^*)} + ‖∇f‖²_{L²(Q_n^*)})`, `Q_n^* = bigSquare n`.
* `local_sobolev`: (B3), some `C > 0` satisfies `LocalSobolevBound C`. Real form:
  `LocalSobolevBound.integral_rpow_le`; for test functions: `LocalSobolevBound.test`.
* `LocalSobolevBound.form_bound`: for `q > 1`, `ε ≥ 0` and `Y` with `‖Y‖_{L^q(Q_n)} ≤ ε` on every
  lattice unit square, `Y (toL2 f)²` is integrable and `∫ Y f² ≤ 9 C (2q/(q-1)) ε ‖f‖²_{H¹}`;
  `form_bound` is the same with the constant packaged, `integral_mul_sq_le_of_unitSquare` with the
  explicit constant `formBoundConst`.
* Under the same hypotheses: `formBounded_of_unitSquare` (`Y` is `FormBounded`, so `formV Y` is
  the form `∫ Y f g`), `abs_formV_le_of_unitSquare`
  (`|formV Y f g| ≤ formBoundConst (q/(q-1)) ε ‖f‖ ‖g‖`) and `norm_bsAdd_le_of_unitSquare`
  (`‖bsAdd Y u‖ ≤ formBoundConst (q/(q-1)) ε max(1, u⁻²)` for `u > 0`).

## Tools
* `lintegral_eq_tsum_unitSquare`: the lattice unit squares partition the plane.
* `tsum_lintegral_bigSquare`: `Σ_n ∫_{Q_n^*} φ = 9 ∫ φ`.
* `lintegral_mul_le_tsum_unitSquare`: Hölder by unit squares,
  `∫ |Y φ| ≤ Σ_n ‖Y‖_{L^q(Q_n)} ‖φ‖_{L^{q'}(Q_n)}`.
* `aestronglyMeasurable_of_eLpNorm_unitSquare_le`: the bounds `‖Y‖_{L^q(Q_n)} ≤ ε` make `Y`
  a.e. strongly measurable (`eLpNorm` is `∞` at functions which are not).
* `eLpNorm_restrict_le_of_integral`: `‖Y‖_{L^q(E)} ≤ ε` from `∫_E |Y|^q ≤ ε^q`.
* `squareCutoff n`: a translated bump, `= 1` on `unitSquare n`, `0 ≤ · ≤ 1`, vanishing near every
  point outside `bigSquare n`, with gradient bounded uniformly in `n`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank

/-! ### Unit squares -/

/-- The `3 × 3` enlargement `n + [-1, 2)²` of the lattice unit square `n + [0, 1)²`: the union of
the nine lattice unit squares `unitSquare m` with `|m a - n a| ≤ 1`. -/
def bigSquare (n : Fin 2 → ℤ) : Set Plane := {y | ∀ a, (n a : ℝ) - 1 ≤ y a ∧ y a < n a + 2}

theorem measurableSet_unitSquare (n : Fin 2 → ℤ) : MeasurableSet (unitSquare n) := by
  have e : unitSquare n = ⋂ a, (fun y : Plane => y a) ⁻¹' Ico (n a : ℝ) (n a + 1) := by
    ext y; simp [unitSquare]
  rw [e]
  exact MeasurableSet.iInter fun a =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) a).measurable measurableSet_Ico

theorem measurableSet_bigSquare (n : Fin 2 → ℤ) : MeasurableSet (bigSquare n) := by
  have e : bigSquare n = ⋂ a, (fun y : Plane => y a) ⁻¹' Ico ((n a : ℝ) - 1) (n a + 2) := by
    ext y; simp [bigSquare]
  rw [e]
  exact MeasurableSet.iInter fun a =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) a).measurable measurableSet_Ico

theorem mem_unitSquare_iff {y : Plane} {n : Fin 2 → ℤ} :
    y ∈ unitSquare n ↔ n = fun a => ⌊y a⌋ := by
  refine ⟨fun h => funext fun a => (Int.floor_eq_iff.2 (h a)).symm, fun h a => ?_⟩
  rw [h]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem pairwise_disjoint_unitSquare : Pairwise (Function.onFun Disjoint unitSquare) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun _ hm hn => hmn ?_
  rw [mem_unitSquare_iff.1 hm, mem_unitSquare_iff.1 hn]

theorem iUnion_unitSquare : (⋃ n, unitSquare n) = univ :=
  eq_univ_of_forall fun _ => mem_iUnion.2 ⟨_, mem_unitSquare_iff.2 rfl⟩

/-- The lattice unit squares partition the plane: `∫ φ = Σ_n ∫_{Q_n} φ`. -/
theorem lintegral_eq_tsum_unitSquare (φ : Plane → ℝ≥0∞) :
    ∫⁻ y, φ y = ∑' n, ∫⁻ y in unitSquare n, φ y := by
  rw [← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
    iUnion_unitSquare, Measure.restrict_univ]

/-- The nine offsets `e ∈ {-1, 0, 1}²`. -/
def nineOffsets : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1) 1

theorem card_nineOffsets : nineOffsets.card = 9 := by
  simp [nineOffsets]

theorem bigSquare_eq_biUnion (n : Fin 2 → ℤ) :
    bigSquare n = ⋃ e ∈ nineOffsets, unitSquare (n + e) := by
  ext y
  simp only [mem_iUnion, exists_prop, nineOffsets, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h
    refine ⟨fun a => ⌊y a⌋ - n a, fun a => ⟨?_, ?_⟩, fun a => ?_⟩
    · have h1 := (h a).1
      have : n a - 1 ≤ ⌊y a⌋ := Int.le_floor.2 (by push_cast; linarith)
      show -1 ≤ ⌊y a⌋ - n a
      omega
    · have h2 := (h a).2
      have : ⌊y a⌋ < n a + 2 := Int.floor_lt.2 (by push_cast; linarith)
      show ⌊y a⌋ - n a ≤ 1
      omega
    · simp only [Pi.add_apply, add_sub_cancel]
      exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  · rintro ⟨e, he, hy⟩ a
    have h1 := (hy a).1
    have h2 := (hy a).2
    have hl : (-1 : ℝ) ≤ e a := by exact_mod_cast (he a).1
    have hu : (e a : ℝ) ≤ 1 := by exact_mod_cast (he a).2
    simp only [Pi.add_apply, Int.cast_add] at h1 h2
    constructor <;> linarith

/-- Every point lies in exactly nine enlargements: `Σ_n ∫_{Q_n^*} φ = 9 ∫ φ`. -/
theorem tsum_lintegral_bigSquare (φ : Plane → ℝ≥0∞) :
    ∑' n, ∫⁻ y in bigSquare n, φ y = 9 * ∫⁻ y, φ y := by
  have hd : ∀ n : Fin 2 → ℤ,
      Set.PairwiseDisjoint (↑nineOffsets) fun e => unitSquare (n + e) := fun n e _ e' _ hee' =>
    pairwise_disjoint_unitSquare fun h => hee' (add_left_cancel h)
  have h1 : ∀ n, ∫⁻ y in bigSquare n, φ y =
      ∑ e ∈ nineOffsets, ∫⁻ y in unitSquare (n + e), φ y := fun n => by
    rw [bigSquare_eq_biUnion,
      lintegral_biUnion_finset (hd n) (fun e _ => measurableSet_unitSquare (n + e)) φ]
  simp only [h1]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have h : ∀ e : Fin 2 → ℤ, ∑' n, ∫⁻ y in unitSquare (n + e), φ y = ∫⁻ y, φ y := fun e => by
    rw [lintegral_eq_tsum_unitSquare φ]
    exact (Equiv.addRight e).tsum_eq fun m => ∫⁻ y in unitSquare m, φ y
  simp only [h, Finset.sum_const, card_nineOffsets, nsmul_eq_mul, Nat.cast_ofNat]

/-- Hölder by unit squares: for conjugate exponents `q, q'`,
`∫ |Y φ| ≤ Σ_n ‖Y‖_{L^q(Q_n)} ‖φ‖_{L^{q'}(Q_n)}`. -/
theorem lintegral_mul_le_tsum_unitSquare {q q' : ℝ} (hqq : q.HolderConjugate q')
    {Y φ : Plane → ℝ} (hY : AEStronglyMeasurable Y volume) (hφ : AEStronglyMeasurable φ volume) :
    ∫⁻ y, ‖Y y * φ y‖ₑ ≤
      ∑' n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) *
        eLpNorm φ (ENNReal.ofReal q') (volume.restrict (unitSquare n)) := by
  rw [lintegral_eq_tsum_unitSquare]
  refine tsum_le_tsum fun n => ?_
  have hq0 : 0 < q := hqq.pos
  have hq'0 : 0 < q' := hqq.symm.pos
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hY.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq'0).ne'
      ENNReal.ofReal_ne_top hφ.restrict,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hq'0.le]
  simp only [eNorm_mul]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hqq hY.restrict.eNorm hφ.restrict.eNorm

/-- Bounds `‖Y‖_{L^q(Q_n)} ≤ ε` on all lattice unit squares make `Y` a.e. strongly measurable:
`eLpNorm` takes the value `∞` at functions which are not. -/
theorem aestronglyMeasurable_of_eLpNorm_unitSquare_le {q ε : ℝ} {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε) :
    AEStronglyMeasurable Y volume := by
  have h : ∀ n, AEStronglyMeasurable Y (volume.restrict (unitSquare n)) := fun n =>
    aestronglyMeasurable_of_eLpNorm_ne_top ((hY n).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← Measure.restrict_univ (μ := volume), ← iUnion_unitSquare]
  exact aestronglyMeasurable_iUnion_iff.2 h

/-- `‖Y‖_{L^q(E)} ≤ ε` from `∫_E |Y|^q ≤ ε^q` (with integrability). -/
theorem eLpNorm_restrict_le_of_integral {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) {E : Set Plane}
    {Y : Plane → ℝ} (hY : AEStronglyMeasurable Y (volume.restrict E))
    (hint : IntegrableOn (fun y => |Y y| ^ q) E) (hle : ∫ y in E, |Y y| ^ q ≤ ε ^ q) :
    eLpNorm Y (ENNReal.ofReal q) (volume.restrict E) ≤ ENNReal.ofReal ε := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hY,
    ENNReal.toReal_ofReal hq.le]
  have h1 : ∫⁻ y in E, ‖Y y‖ₑ ^ q = ENNReal.ofReal (∫ y in E, |Y y| ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [h1]
  calc ENNReal.ofReal (∫ y in E, |Y y| ^ q) ^ (1 / q) ≤ ENNReal.ofReal (ε ^ q) ^ (1 / q) := by
        gcongr
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hε,
          mul_one_div_cancel hq.ne', Real.rpow_one]

/-! ### The Sobolev inequality on `H¹` -/

theorem sq_rpow_half_sub {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : (x ^ 2) ^ ((s - 2) / 2) = x ^ (s - 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- `∫⁻ ‖u‖ₑ^s = ∫ |u|^s` for a test function `u` and `s > 0`. -/
theorem lintegral_eNorm_rpow_test {u : Plane → ℝ} (hu : u ∈ testFunctions) {s : ℝ} (hs : 0 < s) :
    ∫⁻ y, ‖u y‖ₑ ^ s = ENNReal.ofReal (∫ y, |u y| ^ s) := by
  have hint : Integrable (fun y => |u y| ^ s) := by
    have h := (LTFixedRank.memLp_of_mem hu (ENNReal.ofReal s)).integrable_norm_rpow
      (by simpa using hs) ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le] using h
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y => by positivity)]
  refine lintegral_congr fun y => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]

/-- **Sobolev inequality on `H¹`**: `sobolev_sharp` extended from test functions to `H¹` by density
and Fatou's lemma. For `s ≥ 2` and `f ∈ H¹`, `∫ |f|^s ≤ (A s)^{s/2} ‖f‖₂² ‖∇f‖₂^{s-2}` in
`[0, ∞]`; in particular `f ∈ L^s`. -/
theorem sobolev_H1 : ∃ A : ℝ, 0 < A ∧ ∀ s : ℝ, 2 ≤ s → ∀ f : H1,
    ∫⁻ y, ‖toL2 f y‖ₑ ^ s ≤
      ENNReal.ofReal ((A * s) ^ (s / 2) * ‖toL2 f‖ ^ 2 * ‖grad f‖ ^ (s - 2)) := by
  obtain ⟨A, hA, hS⟩ := sobolev_sharp
  refine ⟨A, hA, fun s hs f => ?_⟩
  have hs0 : 0 < s := by linarith
  have hBc : Continuous fun g : H1 =>
      ENNReal.ofReal ((A * s) ^ (s / 2) * ‖toL2 g‖ ^ 2 * ‖grad g‖ ^ (s - 2)) := by
    refine ENNReal.continuous_ofReal.comp ((continuous_const.mul
      ((continuous_norm.comp toL2.continuous).pow 2)).mul ?_)
    exact (Real.continuous_rpow_const (by linarith)).comp (continuous_norm.comp grad.continuous)
  have htest : ∀ φ : LTFixedRank.testFunctions, ∫⁻ y, ‖(φ : Plane → ℝ) y‖ₑ ^ s ≤
      ENNReal.ofReal ((A * s) ^ (s / 2) * ‖toL2 (ofTest φ)‖ ^ 2 *
        ‖grad (ofTest φ)‖ ^ (s - 2)) := by
    intro φ
    rw [lintegral_eNorm_rpow_test φ.2 hs0]
    refine ENNReal.ofReal_le_ofReal ((hS s hs _ φ.2).trans_eq ?_)
    rw [← sq_rpow_half_sub (norm_nonneg _), norm_toL2_ofTest_sq, norm_grad_ofTest_sq]
    rfl
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_ofTest f)
  choose φ hφ using hu
  have hlim' : Filter.Tendsto (fun n => ofTest (φ n)) Filter.atTop (nhds f) := by
    have : u = fun n => ofTest (φ n) := funext fun n => (hφ n).symm
    rwa [this] at hlim
  have hL2 : Filter.Tendsto (fun n => toL2 (ofTest (φ n))) Filter.atTop (nhds (toL2 f)) :=
    (toL2.continuous.tendsto f).comp hlim'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ y, ∀ i, toL2 (ofTest (φ (ns i))) y = (φ (ns i) : Plane → ℝ) y :=
    ae_all_iff.2 fun i => by rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
  have hcont : Continuous fun x : ℝ => ‖x‖ₑ ^ s :=
    ENNReal.continuous_rpow_const.comp continuous_eNorm
  have hlimf : ∀ᵐ y, Filter.Tendsto (fun i => ‖(φ (ns i) : Plane → ℝ) y‖ₑ ^ s) Filter.atTop
      (nhds (‖toL2 f y‖ₑ ^ s)) := by
    filter_upwards [hae, hcoe] with y hy hy'
    simp only [← hy']
    exact (hcont.tendsto _).comp hy
  calc ∫⁻ y, ‖toL2 f y‖ₑ ^ s
      = ∫⁻ y, Filter.liminf (fun i => ‖(φ (ns i) : Plane → ℝ) y‖ₑ ^ s) Filter.atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlimf] with y hy
        exact hy.liminf_eq.symm
    _ ≤ Filter.liminf (fun i => ∫⁻ y, ‖(φ (ns i) : Plane → ℝ) y‖ₑ ^ s) Filter.atTop :=
        lintegral_liminf_le fun i => (hcont.comp (φ (ns i)).2.1.continuous).measurable
    _ ≤ Filter.liminf (fun i => ENNReal.ofReal ((A * s) ^ (s / 2) *
          ‖toL2 (ofTest (φ (ns i)))‖ ^ 2 * ‖grad (ofTest (φ (ns i)))‖ ^ (s - 2))) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun i => htest _)
    _ = _ := ((hBc.tendsto f).comp (hlim'.comp hns.tendsto_atTop)).liminf_eq

/-- `‖g‖_{L^s(μ)}² = (∫ |g|^s dμ)^{2/s}` in `[0, ∞]`. -/
theorem eLpNorm_sq_eq_lintegral {μ : Measure Plane} {g : Plane → ℝ} (hg : AEStronglyMeasurable g μ)
    {s : ℝ} (hs : 0 < s) :
    eLpNorm g (ENNReal.ofReal s) μ ^ 2 = (∫⁻ y, ‖g y‖ₑ ^ s ∂μ) ^ (2 / s) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hs.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

/-- `‖g‖₂² = ∫ |g|²` for `g ∈ L²`. -/
theorem L2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (volume : Measure Plane)) : ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_self_eq_norm_sq _)

/-- `a b^{(s-2)/2} ≤ (a + b)^{s/2}` for `a, b ≥ 0`, `s ≥ 2`. -/
theorem mul_rpow_le_add_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 2 ≤ s) :
    a * b ^ ((s - 2) / 2) ≤ (a + b) ^ (s / 2) := by
  have h1 : b ^ ((s - 2) / 2) ≤ (a + b) ^ ((s - 2) / 2) :=
    Real.rpow_le_rpow hb (by linarith) (by linarith)
  have h2 : (1 : ℝ) + (s - 2) / 2 ≠ 0 := by
    have : (0 : ℝ) < 1 + (s - 2) / 2 := by linarith
    exact this.ne'
  calc a * b ^ ((s - 2) / 2) ≤ (a + b) * (a + b) ^ ((s - 2) / 2) :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = (a + b) ^ (1 + (s - 2) / 2) := (Real.rpow_one_add' (by positivity) h2).symm
    _ = (a + b) ^ (s / 2) := by congr 1; ring

/-! ### Cutoffs adapted to unit squares -/

/-- A bump equal to `1` on the closed ball of radius `3/4` about `0` and vanishing outside the ball
of radius `7/5`. -/
def squareBump : ContDiffBump (0 : Plane) := ⟨3 / 4, 7 / 5, by norm_num, by norm_num⟩

/-- The center `n + (1/2, 1/2)` of `unitSquare n`. -/
def squareCenter (n : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun a => (n a : ℝ) + 1 / 2

/-- The cutoff `χ_n(y) = squareBump (y - c_n)` of `unitSquare n`: `χ_n = 1` on `unitSquare n`,
`0 ≤ χ_n ≤ 1`, and `χ_n` vanishes near every point outside `bigSquare n`. -/
def squareCutoff (n : Fin 2 → ℤ) (y : Plane) : ℝ := squareBump (y - squareCenter n)

theorem squareCutoff_mem (n : Fin 2 → ℤ) : squareCutoff n ∈ LTFixedRank.testFunctions := by
  refine ⟨squareBump.contDiff.comp (contDiff_id.sub contDiff_const), ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall (squareCenter n) (7 / 5)) fun y hy => ?_
  refine squareBump.zero_of_le_dist ?_
  rw [Metric.mem_closedBall, not_le] at hy
  rw [dist_zero_right, ← dist_eq_norm]
  exact hy.le

theorem squareCutoff_nonneg (n : Fin 2 → ℤ) (y : Plane) : 0 ≤ squareCutoff n y :=
  squareBump.nonneg

theorem squareCutoff_le_one (n : Fin 2 → ℤ) (y : Plane) : squareCutoff n y ≤ 1 :=
  squareBump.le_one

theorem squareCutoff_eq_one {n : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n) :
    squareCutoff n y = 1 := by
  refine squareBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : ∀ a, (y - squareCenter n) a ^ 2 ≤ 1 / 4 := fun a => by
    have := hy a
    simp only [squareCenter, PiLp.sub_apply]
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sub_pos.2 this.2).le]
  have hsq : ‖y - squareCenter n‖ ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1]
  show ‖y - squareCenter n‖ ≤ 3 / 4
  nlinarith [norm_nonneg (y - squareCenter n)]

theorem le_norm_sub_squareCenter {n : Fin 2 → ℤ} {y : Plane} (hy : y ∉ bigSquare n) :
    3 / 2 ≤ ‖y - squareCenter n‖ := by
  simp only [bigSquare, Set.mem_ofPred_eq, not_forall, not_and_or, not_le, not_lt] at hy
  obtain ⟨a, ha⟩ := hy
  refine le_trans ?_ (PiLp.norm_apply_le (y - squareCenter n) a)
  simp only [squareCenter, PiLp.sub_apply, Real.norm_eq_abs]
  rcases ha with ha | ha
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem squareCutoff_eventuallyEq_zero {n : Fin 2 → ℤ} {y : Plane} (hy : y ∉ bigSquare n) :
    squareCutoff n =ᶠ[nhds y] 0 := by
  have hopen : IsOpen {z : Plane | 7 / 5 < dist z (squareCenter n)} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hy' : y ∈ {z : Plane | 7 / 5 < dist z (squareCenter n)} := by
    show 7 / 5 < dist y (squareCenter n)
    rw [dist_eq_norm]
    linarith [le_norm_sub_squareCenter hy]
  filter_upwards [hopen.mem_nhds hy'] with z hz
  refine squareBump.zero_of_le_dist ?_
  rw [dist_zero_right, ← dist_eq_norm]
  exact le_of_lt hz

theorem squareCutoff_eq_zero {n : Fin 2 → ℤ} {y : Plane} (hy : y ∉ bigSquare n) :
    squareCutoff n y = 0 := by
  simpa using (squareCutoff_eventuallyEq_zero hy).eq_of_nhds

theorem gradient_squareCutoff_eq_zero {n : Fin 2 → ℤ} {y : Plane} (hy : y ∉ bigSquare n) :
    gradient (squareCutoff n) y = 0 := by
  rw [LTFixedRank.gradient_eq, (squareCutoff_eventuallyEq_zero hy).fderiv_eq]
  simp

/-- The gradients of the cutoffs are bounded uniformly in `n`. -/
theorem exists_bound_gradient_squareCutoff :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n y, ‖gradient (squareCutoff n) y‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((squareBump.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).norm.bddAbove_range_of_hasCompactSupport (squareBump.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  refine ⟨B, (norm_nonneg _).trans (hB ⟨0, rfl⟩), fun n y => ?_⟩
  rw [LTFixedRank.norm_gradient, show squareCutoff n = fun y => squareBump (y - squareCenter n) from rfl,
    fderiv_comp_sub]
  exact hB ⟨_, rfl⟩

/-- `‖χ_n f‖₂² ≤ ∫_{Q_n^*} f²`. -/
theorem norm_toL2_mulH1_squareCutoff_sq_le (n : Fin 2 → ℤ) (f : H1) :
    ‖toL2 (CutoffH1.mulH1 (squareCutoff_mem n) f)‖ ^ 2 ≤ ∫ y in bigSquare n, toL2 f y ^ 2 := by
  have e : ‖toL2 (CutoffH1.mulH1 (squareCutoff_mem n) f)‖ ^ 2 =
      ∫ y, (squareCutoff n y * toL2 f y) ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [CutoffH1.toL2_mulH1 (squareCutoff_mem n) f] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
  rw [e, ← integral_indicator (measurableSet_bigSquare n)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
    ((Lp.memLp (toL2 f)).integrable_sq.indicator (measurableSet_bigSquare n))
    (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ bigSquare n
  · rw [Set.indicator_of_mem hy, mul_pow]
    have h0 := squareCutoff_nonneg n y
    have h1 := squareCutoff_le_one n y
    have : squareCutoff n y ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (toL2 f y)]
  · rw [Set.indicator_of_notMem hy, squareCutoff_eq_zero hy]
    simp

/-- `‖∇(χ_n f)‖₂² ≤ 2 ∫_{Q_n^*} |∇f|² + 2 B² ∫_{Q_n^*} f²` if `|∇χ_n| ≤ B`. -/
theorem norm_grad_mulH1_squareCutoff_sq_le {B : ℝ} (hB : ∀ n y, ‖gradient (squareCutoff n) y‖ ≤ B)
    (n : Fin 2 → ℤ) (f : H1) :
    ‖grad (CutoffH1.mulH1 (squareCutoff_mem n) f)‖ ^ 2 ≤
      2 * (∫ y in bigSquare n, ‖grad f y‖ ^ 2) + 2 * B ^ 2 * ∫ y in bigSquare n, toL2 f y ^ 2 := by
  have hfi : Integrable (fun y => toL2 f y ^ 2) := (Lp.memLp (toL2 f)).integrable_sq
  have hgi : Integrable (fun y => ‖grad f y‖ ^ 2) := (Lp.memLp (grad f)).norm.integrable_sq
  have hsplit : ∫ y in bigSquare n, (2 * ‖grad f y‖ ^ 2 + 2 * B ^ 2 * toL2 f y ^ 2) =
      2 * (∫ y in bigSquare n, ‖grad f y‖ ^ 2) + 2 * B ^ 2 * ∫ y in bigSquare n, toL2 f y ^ 2 := by
    rw [integral_add (hgi.const_mul 2).integrableOn (hfi.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul]
  rw [← hsplit, L2_norm_sq_eq_integral, ← integral_indicator (measurableSet_bigSquare n)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
    (((hgi.const_mul 2).add (hfi.const_mul _)).indicator (measurableSet_bigSquare n)) ?_
  filter_upwards [CutoffH1.grad_mulH1 (squareCutoff_mem n) f] with y hy
  rw [hy]
  by_cases hyE : y ∈ bigSquare n
  · rw [Set.indicator_of_mem hyE]
    have habs : |squareCutoff n y| ≤ 1 := by
      rw [abs_of_nonneg (squareCutoff_nonneg n y)]
      exact squareCutoff_le_one n y
    have h1 : ‖squareCutoff n y • grad f y + toL2 f y • gradient (squareCutoff n) y‖ ≤
        ‖grad f y‖ + |toL2 f y| * B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) habs)
        (mul_le_mul_of_nonneg_left (hB n y) (abs_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖grad f y‖ - |toL2 f y| * B), sq_abs (toL2 f y)]
  · rw [Set.indicator_of_notMem hyE, squareCutoff_eq_zero hyE, gradient_squareCutoff_eq_zero hyE]
    simp

/-! ### The local Sobolev bound (B3) -/

/-- The local Sobolev bound with the constant `C` (paper, lines 1209–1211): for `s ≥ 2`, `f ∈ H¹`
and every lattice unit square `Q_n`,
`‖f‖²_{L^s(Q_n)} ≤ C s (‖f‖²_{L²(Q_n^*)} + ‖∇f‖²_{L²(Q_n^*)})` with `Q_n^* = bigSquare n`. -/
def LocalSobolevBound (C : ℝ) : Prop :=
  ∀ s : ℝ, 2 ≤ s → ∀ (f : H1) (n : Fin 2 → ℤ),
    eLpNorm (toL2 f) (ENNReal.ofReal s) (volume.restrict (unitSquare n)) ^ 2 ≤
      ENNReal.ofReal (C * s * ((∫ y in bigSquare n, toL2 f y ^ 2) +
        ∫ y in bigSquare n, ‖grad f y‖ ^ 2))

/-- **(B3)** (paper, lines 1209–1211): the local Sobolev bound holds with an absolute constant.
Proof: a cutoff `χ_n = 1` on `Q_n`, `0 ≤ χ_n ≤ 1`, supported in `Q_n^*`, `|∇χ_n| ≤ B` (a translate
of one bump), and `sobolev_H1` for `χ_n f`. -/
theorem local_sobolev : ∃ C : ℝ, 0 < C ∧ LocalSobolevBound C := by
  obtain ⟨A, hA, hS⟩ := sobolev_H1
  obtain ⟨B, hB0, hB⟩ := exists_bound_gradient_squareCutoff
  refine ⟨A * (2 + 2 * B ^ 2), by positivity, fun s hs f n => ?_⟩
  have hs0 : 0 < s := by linarith
  have hχ := squareCutoff_mem n
  have ha := norm_toL2_mulH1_squareCutoff_sq_le n f
  have hb := norm_grad_mulH1_squareCutoff_sq_le hB n f
  have hI : 0 ≤ ∫ y in bigSquare n, toL2 f y ^ 2 :=
    setIntegral_nonneg (measurableSet_bigSquare n) fun y _ => sq_nonneg _
  have hJ : 0 ≤ ∫ y in bigSquare n, ‖grad f y‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_bigSquare n) fun y _ => sq_nonneg _
  have h1 : eLpNorm (toL2 f) (ENNReal.ofReal s) (volume.restrict (unitSquare n)) ≤
      eLpNorm (toL2 (CutoffH1.mulH1 hχ f)) (ENNReal.ofReal s) volume := by
    have he : (toL2 f : Plane → ℝ) =ᵐ[volume.restrict (unitSquare n)]
        toL2 (CutoffH1.mulH1 hχ f) := by
      filter_upwards [ae_restrict_mem (measurableSet_unitSquare n),
        ae_restrict_of_ae (CutoffH1.toL2_mulH1 hχ f)] with y hyQ hy
      rw [hy, squareCutoff_eq_one hyQ, one_mul]
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h2 : eLpNorm (toL2 (CutoffH1.mulH1 hχ f)) (ENNReal.ofReal s) volume ^ 2 ≤
      ENNReal.ofReal (A * s * (‖toL2 (CutoffH1.mulH1 hχ f)‖ ^ 2 +
        ‖grad (CutoffH1.mulH1 hχ f)‖ ^ 2)) := by
    rw [eLpNorm_sq_eq_lintegral (Lp.aestronglyMeasurable _) hs0]
    calc (∫⁻ y, ‖toL2 (CutoffH1.mulH1 hχ f) y‖ₑ ^ s) ^ (2 / s)
        ≤ ENNReal.ofReal ((A * s) ^ (s / 2) * ‖toL2 (CutoffH1.mulH1 hχ f)‖ ^ 2 *
            ‖grad (CutoffH1.mulH1 hχ f)‖ ^ (s - 2)) ^ (2 / s) :=
          ENNReal.rpow_le_rpow (hS s hs _) (by positivity)
      _ ≤ ENNReal.ofReal ((A * s * (‖toL2 (CutoffH1.mulH1 hχ f)‖ ^ 2 +
            ‖grad (CutoffH1.mulH1 hχ f)‖ ^ 2)) ^ (s / 2)) ^ (2 / s) := by
          gcongr
          rw [Real.mul_rpow (x := A * s) (by positivity) (by positivity),
            mul_assoc ((A * s) ^ (s / 2))]
          gcongr
          rw [← sq_rpow_half_sub (norm_nonneg _)]
          exact mul_rpow_le_add_rpow (sq_nonneg _) (sq_nonneg _) hs
      _ = ENNReal.ofReal (A * s * (‖toL2 (CutoffH1.mulH1 hχ f)‖ ^ 2 +
            ‖grad (CutoffH1.mulH1 hχ f)‖ ^ 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), show s / 2 * (2 / s) = 1 by field_simp, Real.rpow_one]
  calc eLpNorm (toL2 f) (ENNReal.ofReal s) (volume.restrict (unitSquare n)) ^ 2
      ≤ eLpNorm (toL2 (CutoffH1.mulH1 hχ f)) (ENNReal.ofReal s) volume ^ 2 := by gcongr
    _ ≤ _ := h2
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hab : ‖toL2 (CutoffH1.mulH1 hχ f)‖ ^ 2 + ‖grad (CutoffH1.mulH1 hχ f)‖ ^ 2 ≤
            (2 + 2 * B ^ 2) * ((∫ y in bigSquare n, toL2 f y ^ 2) +
              ∫ y in bigSquare n, ‖grad f y‖ ^ 2) := by
          nlinarith [mul_nonneg (sq_nonneg B) hI]
        calc A * s * (‖toL2 (CutoffH1.mulH1 hχ f)‖ ^ 2 + ‖grad (CutoffH1.mulH1 hχ f)‖ ^ 2)
            ≤ A * s * ((2 + 2 * B ^ 2) * ((∫ y in bigSquare n, toL2 f y ^ 2) +
              ∫ y in bigSquare n, ‖grad f y‖ ^ 2)) := by gcongr
          _ = _ := by ring

/-- Real form of the local Sobolev bound: `|f|^s` is integrable on `Q_n` and
`(∫_{Q_n} |f|^s)^{2/s} ≤ C s (∫_{Q_n^*} f² + ∫_{Q_n^*} |∇f|²)`. -/
theorem LocalSobolevBound.integral_rpow_le {C : ℝ} (hC : LocalSobolevBound C) (hC0 : 0 ≤ C)
    {s : ℝ} (hs : 2 ≤ s) (f : H1) (n : Fin 2 → ℤ) :
    IntegrableOn (fun y => |toL2 f y| ^ s) (unitSquare n) ∧
      (∫ y in unitSquare n, |toL2 f y| ^ s) ^ (2 / s) ≤
        C * s * ((∫ y in bigSquare n, toL2 f y ^ 2) + ∫ y in bigSquare n, ‖grad f y‖ ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hI : 0 ≤ ∫ y in bigSquare n, toL2 f y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hJ : 0 ≤ ∫ y in bigSquare n, ‖grad f y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hK0 : 0 ≤ C * s * ((∫ y in bigSquare n, toL2 f y ^ 2) +
      ∫ y in bigSquare n, ‖grad f y‖ ^ 2) := by positivity
  have h := hC s hs f n
  have hm : AEStronglyMeasurable (toL2 f : Plane → ℝ) (volume.restrict (unitSquare n)) :=
    (Lp.aestronglyMeasurable _).restrict
  have hfin : eLpNorm (toL2 f) (ENNReal.ofReal s) (volume.restrict (unitSquare n)) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, ENNReal.top_pow two_ne_zero] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  have hint : IntegrableOn (fun y => |toL2 f y| ^ s) (unitSquare n) := by
    have := (memLp_iff.2 hfin).integrable_norm_rpow (by simpa using hs0) ENNReal.ofReal_ne_top
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs0.le] at this
    exact this
  refine ⟨hint, ?_⟩
  have e : ∫⁻ y in unitSquare n, ‖toL2 f y‖ₑ ^ s =
      ENNReal.ofReal (∫ y in unitSquare n, |toL2 f y| ^ s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs0.le]
  rw [eLpNorm_sq_eq_lintegral hm hs0, e,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => by positivity) (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h

/-- The local Sobolev bound for test functions. -/
theorem LocalSobolevBound.test {C : ℝ} (hC : LocalSobolevBound C) {s : ℝ} (hs : 2 ≤ s)
    {u : Plane → ℝ} (hu : u ∈ testFunctions) (n : Fin 2 → ℤ) :
    eLpNorm u (ENNReal.ofReal s) (volume.restrict (unitSquare n)) ^ 2 ≤
      ENNReal.ofReal (C * s * ((∫ y in bigSquare n, u y ^ 2) +
        ∫ y in bigSquare n, ‖fderiv ℝ u y‖ ^ 2)) := by
  have hu' : u ∈ LTFixedRank.testFunctions := hu
  have h := hC s hs (ofTest ⟨u, hu'⟩) n
  have h1 : (toL2 (ofTest ⟨u, hu'⟩) : Plane → ℝ) =ᵐ[volume] u := by
    rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
  have h2 : (grad (ofTest ⟨u, hu'⟩) : Plane → Plane) =ᵐ[volume] gradient u := by
    rw [grad_ofTest]; exact MemLp.coeFn_toLp _
  have e1 : ∫ y in bigSquare n, toL2 (ofTest ⟨u, hu'⟩) y ^ 2 = ∫ y in bigSquare n, u y ^ 2 :=
    integral_congr_ae (ae_restrict_of_ae (by filter_upwards [h1] with y hy; rw [hy]))
  have e2 : ∫ y in bigSquare n, ‖grad (ofTest ⟨u, hu'⟩) y‖ ^ 2 =
      ∫ y in bigSquare n, ‖fderiv ℝ u y‖ ^ 2 :=
    integral_congr_ae (ae_restrict_of_ae (by
      filter_upwards [h2] with y hy; rw [hy, LTFixedRank.norm_gradient]))
  rwa [eLpNorm_congr_ae (ae_restrict_of_ae h1), e1, e2] at h

/-! ### Form bounds by unit squares -/

/-- `Σ_n (∫_{Q_n^*} f² + ∫_{Q_n^*} |∇f|²) = 9 ‖f‖²_{H¹}`. -/
theorem tsum_ofReal_bigSquare (f : H1) :
    ∑' n, ENNReal.ofReal ((∫ y in bigSquare n, toL2 f y ^ 2) + ∫ y in bigSquare n, ‖grad f y‖ ^ 2) =
      9 * ENNReal.ofReal (‖f‖ ^ 2) := by
  have hfi : Integrable (fun y => toL2 f y ^ 2) := (Lp.memLp (toL2 f)).integrable_sq
  have hgi : Integrable (fun y => ‖grad f y‖ ^ 2) := (Lp.memLp (grad f)).norm.integrable_sq
  have e1 : ∀ n, ENNReal.ofReal ((∫ y in bigSquare n, toL2 f y ^ 2) +
      ∫ y in bigSquare n, ‖grad f y‖ ^ 2) = (∫⁻ y in bigSquare n, ENNReal.ofReal (toL2 f y ^ 2)) +
        ∫⁻ y in bigSquare n, ENNReal.ofReal (‖grad f y‖ ^ 2) := fun n => by
    rw [ENNReal.ofReal_add (integral_nonneg fun y => sq_nonneg _)
        (integral_nonneg fun y => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
        (Filter.Eventually.of_forall fun y => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hgi.integrableOn
        (Filter.Eventually.of_forall fun y => sq_nonneg _)]
  have e2 : ‖f‖ ^ 2 = (∫ y, toL2 f y ^ 2) + ∫ y, ‖grad f y‖ ^ 2 := by
    rw [LTFixedRank.norm_sq_eq, L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [e1]
  rw [tsum_add, tsum_lintegral_bigSquare, tsum_lintegral_bigSquare, ← mul_add, e2,
    ENNReal.ofReal_add (integral_nonneg fun y => sq_nonneg _) (integral_nonneg fun y => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun y => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall fun y => sq_nonneg _)]

/-- **Form bound by unit squares** (paper, lines 1443 and 1611). If `C ≥ 0` is a constant of the
local Sobolev bound, `q > 1`, `ε ≥ 0`, and `‖Y‖_{L^q(Q_n)} ≤ ε` on every lattice unit square, then
`Y (toL2 f)²` is integrable and `∫ Y f² ≤ 9 C (2q/(q-1)) ε ‖f‖²_{H¹}` for every `f ∈ H¹`.
Proof: Hölder on each `Q_n` with `q` and `q' = q/(q-1)` (`2q' = 2q/(q-1) ≥ 2`), the local Sobolev
bound, and `Σ_n ∫_{Q_n^*} = 9 ∫`. (The hypothesis makes `Y` a.e. strongly measurable,
`aestronglyMeasurable_of_eLpNorm_unitSquare_le`.) -/
theorem LocalSobolevBound.form_bound {C : ℝ} (hC : LocalSobolevBound C) (hC0 : 0 ≤ C) {q : ℝ}
    (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε) {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε)
    (f : H1) :
    Integrable (fun y => Y y * toL2 f y ^ 2) ∧
      ∫ y, Y y * toL2 f y ^ 2 ≤ 9 * C * (2 * q / (q - 1)) * ε * ‖f‖ ^ 2 := by
  have hq1 : 0 < q - 1 := by linarith
  have hqq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hq'0 : 0 < q / (q - 1) := hqq.symm.pos
  have hs : 2 ≤ 2 * q / (q - 1) := by rw [le_div_iff₀ hq1]; linarith
  have hYm := aestronglyMeasurable_of_eLpNorm_unitSquare_le hY
  have hfm : AEStronglyMeasurable (toL2 f : Plane → ℝ) volume := Lp.aestronglyMeasurable _
  have hφm : AEStronglyMeasurable (fun y => toL2 f y ^ 2) volume := hfm.pow 2
  have hφn : ∀ n, eLpNorm (fun y => toL2 f y ^ 2) (ENNReal.ofReal (q / (q - 1)))
      (volume.restrict (unitSquare n)) =
        eLpNorm (toL2 f) (ENNReal.ofReal (2 * q / (q - 1))) (volume.restrict (unitSquare n)) ^ 2 := by
    intro n
    have e : (fun y => toL2 f y ^ 2) = fun y => ‖(toL2 f : Plane → ℝ) y‖ ^ (2 : ℝ) := by
      funext y
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [e, eLpNorm_norm_rpow _ hfm.restrict two_pos, ← ENNReal.ofReal_mul hq'0.le,
      ENNReal.rpow_two]
    congr 3
    ring
  have hK0 : 0 ≤ 9 * C * (2 * q / (q - 1)) * ε * ‖f‖ ^ 2 := by positivity
  have hlin : ∫⁻ y, ‖Y y * toL2 f y ^ 2‖ₑ ≤
      ENNReal.ofReal (9 * C * (2 * q / (q - 1)) * ε * ‖f‖ ^ 2) := by
    calc ∫⁻ y, ‖Y y * toL2 f y ^ 2‖ₑ
        ≤ ∑' n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) *
            eLpNorm (fun y => toL2 f y ^ 2) (ENNReal.ofReal (q / (q - 1)))
              (volume.restrict (unitSquare n)) :=
          lintegral_mul_le_tsum_unitSquare hqq hYm hφm
      _ ≤ ∑' n, ENNReal.ofReal ε * ENNReal.ofReal (C * (2 * q / (q - 1)) *
            ((∫ y in bigSquare n, toL2 f y ^ 2) + ∫ y in bigSquare n, ‖grad f y‖ ^ 2)) := by
          refine tsum_le_tsum fun n => ?_
          rw [hφn n]
          exact mul_le_mul' (hY n) (hC _ hs f n)
      _ = ENNReal.ofReal (ε * (C * (2 * q / (q - 1)))) * ∑' n, ENNReal.ofReal
            ((∫ y in bigSquare n, toL2 f y ^ 2) + ∫ y in bigSquare n, ‖grad f y‖ ^ 2) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ENNReal.ofReal (9 * C * (2 * q / (q - 1)) * ε * ‖f‖ ^ 2) := by
          rw [tsum_ofReal_bigSquare, show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hm : AEStronglyMeasurable (fun y => Y y * toL2 f y ^ 2) volume := hYm.mul hφm
  have hint : Integrable (fun y => Y y * toL2 f y ^ 2) := ⟨hm, hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  calc ∫ y, Y y * toL2 f y ^ 2 ≤ ∫ y, ‖Y y * toL2 f y ^ 2‖ :=
        integral_mono hint hint.norm fun y => Real.le_norm_self _
    _ = (∫⁻ y, ‖Y y * toL2 f y ^ 2‖ₑ).toReal := integral_norm_eq_lintegral_eNorm hm
    _ ≤ _ := ENNReal.toReal_le_of_le_ofReal hK0 hlin

/-- The constant of the packaged form bounds: `form_bound`, `abs_formV_le_of_unitSquare` and
`norm_bsAdd_le_of_unitSquare` hold with `formBoundConst = 18 C`, `C` the constant of
`local_sobolev` (`9 C (2q/(q-1)) = 18 C q/(q-1)`). -/
def formBoundConst : ℝ := 18 * local_sobolev.choose

theorem formBoundConst_pos : 0 < formBoundConst := by
  have := local_sobolev.choose_spec.1
  unfold formBoundConst
  positivity

/-- The form bound by unit squares with the constant `formBoundConst`:
`∫ Y f² ≤ formBoundConst (q/(q-1)) ε ‖f‖²_{H¹}`, with integrability. -/
theorem integral_mul_sq_le_of_unitSquare {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε)
    (f : H1) :
    Integrable (fun y => Y y * toL2 f y ^ 2) ∧
      ∫ y, Y y * toL2 f y ^ 2 ≤ formBoundConst * (q / (q - 1)) * ε * ‖f‖ ^ 2 := by
  obtain ⟨hC0, hC⟩ := local_sobolev.choose_spec
  obtain ⟨hint, hle⟩ := hC.form_bound hC0.le hq hε hY f
  refine ⟨hint, hle.trans_eq ?_⟩
  unfold formBoundConst
  ring

/-- **Form bound by unit squares**, with the constant packaged: there is an absolute `C` such that
for `q > 1`, `ε ≥ 0` and `Y` with `‖Y‖_{L^q(Q_n)} ≤ ε` on every lattice unit square,
`∫ Y f² ≤ C (q/(q-1)) ε ‖f‖²_{H¹}` for every `f ∈ H¹` (with integrability). For `q = p = 1 + g`
the factor is `q/(q-1) ≤ 2/g`, for `q = 1 + g/2` it is `≤ 3/g`. -/
theorem form_bound : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 < q → ∀ ε : ℝ, 0 ≤ ε → ∀ Y : Plane → ℝ,
    (∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε) →
    ∀ f : H1, Integrable (fun y => Y y * toL2 f y ^ 2) ∧
      ∫ y, Y y * toL2 f y ^ 2 ≤ C * (q / (q - 1)) * ε * ‖f‖ ^ 2 :=
  ⟨formBoundConst, formBoundConst_pos, fun _ hq _ hε _ hY f =>
    integral_mul_sq_le_of_unitSquare hq hε hY f⟩

/-! ### The bilinear form `formV` and the Birman–Schwinger operator `bsAdd` -/

/-- Cauchy–Schwarz with the weight `|V|`: if `|V| f²` is integrable with `∫ |V| f² ≤ K ‖f‖²` for
all `f ∈ H¹`, then `V f g` is integrable and `|∫ V f g| ≤ K ‖f‖ ‖g‖`. -/
theorem integrable_and_abs_integral_le_of_abs {V : Plane → ℝ} (hVm : AEStronglyMeasurable V volume)
    {K : ℝ} (hK : 0 ≤ K) (hint : ∀ f : H1, Integrable (fun x => |V x| * toL2 f x ^ 2))
    (hle : ∀ f : H1, ∫ x, |V x| * toL2 f x ^ 2 ≤ K * ‖f‖ ^ 2) (f g : H1) :
    Integrable (fun x => V x * toL2 f x * toL2 g x) ∧
      |∫ x, V x * toL2 f x * toL2 g x| ≤ K * ‖f‖ * ‖g‖ := by
  have hsm : AEStronglyMeasurable (fun x => √|V x|) volume :=
    (Real.continuous_sqrt.comp continuous_abs).comp_aestronglyMeasurable hVm
  have hsq : ∀ h : H1, MemLp (fun x => √|V x| * toL2 h x) 2 volume := fun h => by
    rw [memLp_two_iff_integrable_sq (show AEStronglyMeasurable (fun x => √|V x| * toL2 h x) volume
      from hsm.mul (Lp.aestronglyMeasurable _))]
    refine (hint h).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hpt : ∀ x, |V x * toL2 f x * toL2 g x| =
      (√|V x| * |toL2 f x|) * (√|V x| * |toL2 g x|) := fun x => by
    have := Real.mul_self_sqrt (abs_nonneg (V x))
    calc |V x * toL2 f x * toL2 g x| = (√|V x| * √|V x|) * |toL2 f x| * |toL2 g x| := by
          rw [this, abs_mul, abs_mul]
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (((hsq f).norm).integrable_mul ((hsq g).norm)) ?_ ?_
    · exact (hVm.mul (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
    · refine Filter.Eventually.of_forall fun x => le_of_eq ?_
      rw [Real.norm_eq_abs, hpt]
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (f := fun x => √|V x| * |toL2 f x|) (g := fun x => √|V x| * |toL2 g x|)
      (Filter.Eventually.of_forall fun x => by positivity)
      (Filter.Eventually.of_forall fun x => by positivity)
      (by rw [ENNReal.ofReal_ofNat]; exact (hsq f).norm.ae_eq (Filter.Eventually.of_forall
        fun x => by simp [abs_of_nonneg (Real.sqrt_nonneg _)]))
      (by rw [ENNReal.ofReal_ofNat]; exact (hsq g).norm.ae_eq (Filter.Eventually.of_forall
        fun x => by simp [abs_of_nonneg (Real.sqrt_nonneg _)]))
    have e : ∀ h : H1, ∫ x, (√|V x| * |toL2 h x|) ^ (2 : ℝ) = ∫ x, |V x| * toL2 h x ^ 2 :=
      fun h => integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [Real.rpow_two, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs])
    rw [e f, e g] at hH
    have hA : 0 ≤ ∫ x, |V x| * toL2 f x ^ 2 := integral_nonneg fun x => by positivity
    have hB : 0 ≤ ∫ x, |V x| * toL2 g x ^ 2 := integral_nonneg fun x => by positivity
    calc |∫ x, V x * toL2 f x * toL2 g x|
        ≤ ∫ x, |V x * toL2 f x * toL2 g x| := abs_integral_le_integral_abs
      _ = ∫ x, (√|V x| * |toL2 f x|) * (√|V x| * |toL2 g x|) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ ≤ (∫ x, |V x| * toL2 f x ^ 2) ^ (1 / 2 : ℝ) * (∫ x, |V x| * toL2 g x ^ 2) ^ (1 / 2 : ℝ) :=
          hH
      _ ≤ (K * ‖f‖ ^ 2) ^ (1 / 2 : ℝ) * (K * ‖g‖ ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
          · exact hle f
          · exact hle g
      _ = K * ‖f‖ * ‖g‖ := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            show K * ‖f‖ ^ 2 * (K * ‖g‖ ^ 2) = (K * ‖f‖ * ‖g‖) ^ 2 by ring,
            ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

/-- The weight `|Y|` satisfies the unit-square bounds of `Y`, hence the form bound. -/
theorem integral_abs_mul_sq_le_of_unitSquare {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε)
    (f : H1) :
    Integrable (fun y => |Y y| * toL2 f y ^ 2) ∧
      ∫ y, |Y y| * toL2 f y ^ 2 ≤ formBoundConst * (q / (q - 1)) * ε * ‖f‖ ^ 2 := by
  have hYm := aestronglyMeasurable_of_eLpNorm_unitSquare_le hY
  refine integral_mul_sq_le_of_unitSquare hq hε (fun n => ?_) f
  have := eLpNorm_norm Y (hYm.restrict (s := unitSquare n)) (p := ENNReal.ofReal q)
  simp only [Real.norm_eq_abs] at this
  rw [this]
  exact hY n

/-- Under bounds `‖Y‖_{L^q(Q_n)} ≤ ε` (`q > 1`) on all lattice unit squares, `Y` is form-bounded
on `H¹` (`LTFixedRank.FormBounded`), so that `formV Y f g = ∫ Y f g`. -/
theorem formBounded_of_unitSquare {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε) {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε) :
    FormBounded Y := by
  have hK : 0 ≤ formBoundConst * (q / (q - 1)) * ε := by
    have := formBoundConst_pos
    have : 0 < q - 1 := by linarith
    positivity
  have h := integrable_and_abs_integral_le_of_abs (aestronglyMeasurable_of_eLpNorm_unitSquare_le hY)
    hK (fun f => (integral_abs_mul_sq_le_of_unitSquare hq hε hY f).1)
    (fun f => (integral_abs_mul_sq_le_of_unitSquare hq hε hY f).2)
  exact ⟨fun f g => (h f g).1, _, fun f g => (h f g).2⟩

/-- **Bilinear form bound by unit squares**: under bounds `‖Y‖_{L^q(Q_n)} ≤ ε` (`q > 1`) on all
lattice unit squares, `|formV Y f g| ≤ formBoundConst (q/(q-1)) ε ‖f‖ ‖g‖` for `f, g ∈ H¹`.
Proof: Cauchy–Schwarz with the weight `|Y|`, which satisfies the same bounds, and the form bound
for `|Y|`. -/
theorem abs_formV_le_of_unitSquare {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε) {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε)
    (f g : H1) :
    |formV Y f g| ≤ formBoundConst * (q / (q - 1)) * ε * ‖f‖ * ‖g‖ := by
  have hK : 0 ≤ formBoundConst * (q / (q - 1)) * ε := by
    have := formBoundConst_pos
    have : 0 < q - 1 := by linarith
    positivity
  rw [formV_apply (formBounded_of_unitSquare hq hε hY)]
  exact (integrable_and_abs_integral_le_of_abs (aestronglyMeasurable_of_eLpNorm_unitSquare_le hY)
    hK (fun f => (integral_abs_mul_sq_le_of_unitSquare hq hε hY f).1)
    (fun f => (integral_abs_mul_sq_le_of_unitSquare hq hε hY f).2) f g).2

/-- `‖f‖²_{H¹} ≤ max(1, u⁻²) ‖f‖²_{H1u u}` for `u > 0`. -/
theorem norm_toH1_sq_le {u : ℝ} (hu : 0 < u) (f : H1u u) :
    ‖toH1 u f‖ ^ 2 ≤ max 1 (u ^ 2)⁻¹ * ‖f‖ ^ 2 := by
  rw [norm_sq_H1u hu.ne', innerU_self, LTFixedRank.norm_sq_eq]
  have h1 : (1 : ℝ) ≤ max 1 (u ^ 2)⁻¹ := le_max_left _ _
  have h2 : (u ^ 2)⁻¹ ≤ max 1 (u ^ 2)⁻¹ := le_max_right _ _
  have hu2 : 0 < u ^ 2 := by positivity
  have h3 : ‖toL2 (toH1 u f)‖ ^ 2 ≤ max 1 (u ^ 2)⁻¹ * (u ^ 2 * ‖toL2 (toH1 u f)‖ ^ 2) := by
    calc ‖toL2 (toH1 u f)‖ ^ 2 = (u ^ 2)⁻¹ * (u ^ 2 * ‖toL2 (toH1 u f)‖ ^ 2) := by
          field_simp
      _ ≤ _ := by gcongr
  nlinarith [sq_nonneg ‖grad (toH1 u f)‖]

/-- **Birman–Schwinger bound by unit squares**: under bounds `‖Y‖_{L^q(Q_n)} ≤ ε` (`q > 1`) on all
lattice unit squares, `‖bsAdd Y u‖ ≤ formBoundConst (q/(q-1)) ε max(1, u⁻²)` for `u > 0`.
Proof: `abs_formV_le_of_unitSquare`, `bsAdd_spec` and `‖f‖²_{H¹} ≤ max(1, u⁻²) ‖f‖²_{H1u u}`. -/
theorem norm_bsAdd_le_of_unitSquare {q : ℝ} (hq : 1 < q) {ε : ℝ} (hε : 0 ≤ ε) {Y : Plane → ℝ}
    (hY : ∀ n, eLpNorm Y (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε)
    {u : ℝ} (hu : 0 < u) :
    ‖bsAdd Y u‖ ≤ formBoundConst * (q / (q - 1)) * ε * max 1 (u ^ 2)⁻¹ := by
  have hK : 0 ≤ formBoundConst * (q / (q - 1)) * ε := by
    have := formBoundConst_pos
    have : 0 < q - 1 := by linarith
    positivity
  have hm : 0 ≤ max 1 (u ^ 2)⁻¹ := zero_le_one.trans (le_max_left _ _)
  have hnorm : ∀ h : H1u u, ‖toH1 u h‖ ≤ √(max 1 (u ^ 2)⁻¹) * ‖h‖ := fun h => by
    rw [← Real.sqrt_sq (norm_nonneg (toH1 u h)), ← Real.sqrt_sq (norm_nonneg h),
      ← Real.sqrt_mul hm]
    exact Real.sqrt_le_sqrt (norm_toH1_sq_le hu h)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hw : ‖bsAdd Y u h‖ * ‖bsAdd Y u h‖ ≤
      (formBoundConst * (q / (q - 1)) * ε * max 1 (u ^ 2)⁻¹ * ‖h‖) * ‖bsAdd Y u h‖ := by
    rw [← sq, ← real_inner_self_eq_norm_sq, bsAdd_spec]
    calc formV Y (toH1 u h) (toH1 u (bsAdd Y u h))
        ≤ |formV Y (toH1 u h) (toH1 u (bsAdd Y u h))| := le_abs_self _
      _ ≤ formBoundConst * (q / (q - 1)) * ε * ‖toH1 u h‖ * ‖toH1 u (bsAdd Y u h)‖ :=
          abs_formV_le_of_unitSquare hq hε hY _ _
      _ ≤ formBoundConst * (q / (q - 1)) * ε * (√(max 1 (u ^ 2)⁻¹) * ‖h‖) *
            (√(max 1 (u ^ 2)⁻¹) * ‖bsAdd Y u h‖) := by
          gcongr
          · exact hnorm h
          · exact hnorm _
      _ = formBoundConst * (q / (q - 1)) * ε * (√(max 1 (u ^ 2)⁻¹) * √(max 1 (u ^ 2)⁻¹)) *
            ‖h‖ * ‖bsAdd Y u h‖ := by ring
      _ = _ := by rw [Real.mul_self_sqrt hm]
  rcases (norm_nonneg (bsAdd Y u h)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right hw hpos

end LTSmallExp.Comparison
