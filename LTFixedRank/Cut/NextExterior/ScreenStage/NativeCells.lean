import LTFixedRank.Cut.NextExterior.Defs
import LTFixedRank.Screen.Component
import LTFixedRank.Selection.Stability
import LTFixedRank.Cut.NextExterior.Dilation

/-!
# Rank-one and neutral bounds of the cells of a stage (interfaces)

Used by `componentHyp_of_cut` (`Cut/NextExterior/ScreenStage/ComponentHyp.lean`) for the fields
`rank_one` and `neutral` of `ComponentHyp`.

* `PoleCells.rank_one_native`: in the native coordinates `x ↦ s_l (x - X_l)` of pole `l`
  (`rescale (s n l) (X n l)`), the cell `seed + add` is uniformly `o(1)`-close in Hilbert–Schmidt
  norm to the rank-one operator about the native reference radius `ρ_l`, at all momenta.
  Route: `stability_test_lintegral` (`Selection/Stability.lean`) with `W₀` the rescaled seed and
  `Z` the rescaled addition: `seed_mass` (with `mass_rescale`, `Cut/NextExterior/FinalAux.lean`),
  `seed_support`, `seed_pair` (change of variables `x ↦ X + x/s`, `Dilation.lintegral_inv_smul`),
  `ρ_log`, `add_lp`, `add_log`. The `∀ n` hypotheses of the stability test hold only eventually:
  use the copy trick `σ n = if n ∈ E then n else n₀` (see `ScreenStage/ScreenoutEv.lean`).
* `neutral_of_rank_one`: deterministic. With `f ⊥ √W_i` for all `i` and `B = bsMul (Σ W_i) u ≥ 0`,
  `⟪B f, f⟫ = ‖Σ_i G^{1/2} √W_i f‖² ≤ m Σ_i ⟪B_{W_i} f_i, f_i⟫` (`inner_sum_le_card_mul`,
  `f_i = 𝟙_{supp W_i} f`), and each term is `≤ δ ‖f_i‖²` by `inner_bsMul_le_of_hs`; as in the proof
  of `eig_union_le_one` (`Selection/Stability.lean`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

namespace ScreenStage

private theorem lintegral_affine_nc {s : ℝ} (hs : 0 < s) (x₀ : Plane) (F : Plane → ℝ≥0∞) :
    ∫⁻ x, F (x₀ + s⁻¹ • x) = ENNReal.ofReal (s ^ 2) * ∫⁻ a, F a := by
  rw [Dilation.lintegral_inv_smul hs (fun z => F (x₀ + z)), lintegral_add_left_eq_self]

private theorem ofReal_inv_sq_mul_nc {s : ℝ} (hs : 0 < s) (a : ℝ≥0∞) :
    ENNReal.ofReal (s⁻¹ ^ 2) * (ENNReal.ofReal (s ^ 2) * a) = a := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hs.ne',
    one_pow, ENNReal.ofReal_one, one_mul]

/-- `∫ R(x) h(x) = ∫ W(a) h(s (a - x₀))` for `R = rescale s x₀ W`. -/
theorem lintegral_rescale_mul_nc {s : ℝ} (hs : 0 < s) (x₀ : Plane) (W : Plane → ℝ)
    (h : Plane → ℝ) :
    ∫⁻ x, ENNReal.ofReal (rescale s x₀ W x * h x) =
      ∫⁻ a, ENNReal.ofReal (W a * h (s • (a - x₀))) := by
  have e : ∀ x, ENNReal.ofReal (rescale s x₀ W x * h x) = ENNReal.ofReal (s⁻¹ ^ 2) *
      (fun a => ENNReal.ofReal (W a * h (s • (a - x₀)))) (x₀ + s⁻¹ • x) := by
    intro x
    simp only [rescale, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_affine_nc hs x₀ (fun a => ENNReal.ofReal (W a * h (s • (a - x₀)))),
    ofReal_inv_sq_mul_nc hs]

/-- The pair version: `∫∫ R(x) R(y) k(x - y) = ∫∫ W(a) W(b) k(s (a - b))`. -/
theorem lintegral₂_rescale_mul_nc {s : ℝ} (hs : 0 < s) (x₀ : Plane) (W : Plane → ℝ)
    (k : Plane → ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale s x₀ W x * rescale s x₀ W y * k (x - y)) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (W a * W b * k (s • (a - b))) := by
  set Φ : Plane → Plane → ℝ≥0∞ := fun a b => ENNReal.ofReal (W a * W b * k (s • (a - b)))
  have e : ∀ x y, ENNReal.ofReal (rescale s x₀ W x * rescale s x₀ W y * k (x - y)) =
      ENNReal.ofReal (s⁻¹ ^ 2) * (ENNReal.ofReal (s⁻¹ ^ 2) *
        Φ (x₀ + s⁻¹ • x) (x₀ + s⁻¹ • y)) := by
    intro x y
    have hxy : s • ((x₀ + s⁻¹ • x) - (x₀ + s⁻¹ • y)) = x - y := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    simp only [Φ, rescale, hxy]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [e]
  have inner : ∀ x, ∫⁻ y, ENNReal.ofReal (s⁻¹ ^ 2) * (ENNReal.ofReal (s⁻¹ ^ 2) *
      Φ (x₀ + s⁻¹ • x) (x₀ + s⁻¹ • y)) =
      ENNReal.ofReal (s⁻¹ ^ 2) * ∫⁻ b, Φ (x₀ + s⁻¹ • x) b := by
    intro x
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, lintegral_affine_nc hs x₀ (Φ (x₀ + s⁻¹ • x)),
      ofReal_inv_sq_mul_nc hs]
  simp_rw [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_affine_nc hs x₀ (fun a => ∫⁻ b, Φ a b), ofReal_inv_sq_mul_nc hs]

theorem PoleCells.rank_one_native {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)) {W : ℕ → Plane → ℝ} {npole : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ} (hs : ∀ n l, 0 < s n l)
    (P : PoleCells γ W npole X s) :
    ∀ l, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale (s n l) (X n l) (P.seed n l + P.add n l) x *
        rescale (s n l) (X n l) (P.seed n l + P.add n l) y *
        (freeKernel u (x - y) - freeKernelAt u (P.ρ n l)) ^ 2) ≤ ENNReal.ofReal ε := by
  intro l ε hε
  set W₀ : ℕ → Plane → ℝ := fun n => rescale (s n l) (X n l) (P.seed n l)
  set Z : ℕ → Plane → ℝ := fun n => rescale (s n l) (X n l) (P.add n l)
  have hresc_m : ∀ n {V : Plane → ℝ}, Measurable V → Measurable (rescale (s n l) (X n l) V) :=
    fun n V hV => measurable_const.mul (hV.comp (measurable_const.add (measurable_const_smul _)))
  have hresc_0 : ∀ n {V : Plane → ℝ}, (∀ x, 0 ≤ V x) → ∀ x, 0 ≤ rescale (s n l) (X n l) V x :=
    fun n V hV x => mul_nonneg (by positivity) (hV _)
  have hW₀m : ∀ n, Measurable (W₀ n) := fun n => hresc_m n (P.seed_measurable n l)
  have hZm : ∀ n, Measurable (Z n) := fun n => hresc_m n (P.add_measurable n l)
  have hW₀0 : ∀ n x, 0 ≤ W₀ n x := fun n => hresc_0 n (P.seed_nonneg n l)
  have hZ0 : ∀ n x, 0 ≤ Z n x := fun n => hresc_0 n (P.add_nonneg n l)
  have hmassW : ∀ n, ∫⁻ x, ENNReal.ofReal (W₀ n x) = ∫⁻ x, ENNReal.ofReal (P.seed n l x) := by
    intro n
    have := lintegral_rescale_mul_nc (hs n l) (X n l) (P.seed n l) (fun _ => 1)
    simpa using this
  -- the eventual data
  obtain ⟨cm, Cm, hcm, hmassev⟩ := P.seed_mass
  obtain ⟨Cs, hsuppev⟩ := P.seed_support
  obtain ⟨Cρ, hρev⟩ := P.ρ_log
  set E : Set ℕ := {n | (ENNReal.ofReal (cm * γ n) ≤ ∫⁻ x, ENNReal.ofReal (P.seed n l x) ∧
      ∫⁻ x, ENNReal.ofReal (P.seed n l x) ≤ ENNReal.ofReal (Cm * γ n)) ∧
    (∀ x, P.seed n l x ≠ 0 → γ n * Real.log (2 + s n l * ‖x - X n l‖) ≤ Cs) ∧
    γ n * |Real.log (P.ρ n l)| ≤ Cρ ∧
    ∫⁻ x, ENNReal.ofReal (P.add n l x * (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2) ≤
      ENNReal.ofReal (1 * γ n)}
  have hE : ∀ᶠ n in (𝔘 : Filter ℕ), n ∈ E := by
    filter_upwards [hmassev, hsuppev, hρev, P.add_log 1 one_pos] with n h1 h2 h3 h4
    exact ⟨h1 l, h2 l, h3 l, h4 l⟩
  obtain ⟨n₀, hn₀⟩ := hE.exists
  classical
  set σ : ℕ → ℕ := fun n => if n ∈ E then n else n₀
  have hσE : ∀ n, σ n ∈ E := fun n => by
    simp only [σ]; split_ifs with h
    · exact h
    · exact hn₀
  have hσ : ∀ᶠ n in (𝔘 : Filter ℕ), σ n = n := hE.mono fun n hn => by simp [σ, hn]
  -- the add-integrand
  set hlog : ℕ → Plane → ℝ := fun n x => (1 + γ n * Real.log (2 + ‖x‖)) ^ 2
  have hZlogeq : ∀ n, ∫⁻ x, ENNReal.ofReal (Z n x * hlog n x) =
      ∫⁻ x, ENNReal.ofReal (P.add n l x * (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2) := by
    intro n
    rw [lintegral_rescale_mul_nc (hs n l) (X n l) (P.add n l) (hlog n)]
    refine lintegral_congr fun a => ?_
    simp only [hlog, norm_smul, Real.norm_of_nonneg (hs n l).le]
  have hZhm : ∀ n, Measurable fun x => Z n x * hlog n x := fun n =>
    (hZm n).mul ((measurable_const.add (((measurable_const.add measurable_norm).log).const_mul
      _)).pow_const _)
  have hZh0 : ∀ n x, 0 ≤ Z n x * hlog n x := fun n x => mul_nonneg (hZ0 n x) (sq_nonneg _)
  have hZint_E : ∀ n, n ∈ E → Integrable fun x => Z n x * hlog n x := by
    intro n hn
    refine ⟨(hZhm n).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (hZh0 n))).2 ?_⟩
    rw [hZlogeq n]
    exact lt_of_le_of_lt hn.2.2.2 ENNReal.ofReal_lt_top
  have hZint_eq : ∀ n, ∫ x, Z n x * hlog n x =
      (∫⁻ x, ENNReal.ofReal (P.add n l x * (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2)).toReal := by
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hZh0 n))
      (hZhm n).aestronglyMeasurable, hZlogeq n]
  -- apply the stability test along `σ`
  have hST := stability_test_lintegral (fun n => γ (σ n)) (fun n => hγ (σ n))
    (hγ0.congr' (hσ.mono fun n hn => by simp only [hn]))
    (fun n => P.ρ (σ n) l) (fun n => P.ρ_pos (σ n) l)
    ⟨Cρ, Eventually.of_forall fun n => by
      have h := (hσE n).2.2.1
      rw [abs_mul, abs_of_pos (hγ (σ n))]; exact h⟩
    (fun n => W₀ (σ n)) (fun n => Z (σ n))
    (fun n => by
      refine ⟨hW₀m _, hW₀0 _, Cells.memLp_rescale (hγ _) (hs _ l) _ (P.seed_measurable _ l)
        (P.seed_nonneg _ l) (P.seed_memLp _ l), fun h0 => ?_⟩
      have h1 : ∫⁻ x, ENNReal.ofReal (W₀ (σ n) x) = 0 := by
        rw [lintegral_congr_ae (h0.mono fun x hx => by rw [hx])]; simp
      rw [hmassW] at h1
      have h2 := (hσE n).1.1
      rw [h1] at h2
      have : 0 < cm * γ (σ n) := mul_pos hcm (hγ _)
      simp at h2; linarith)
    (fun n => ⟨Cells.memLp_rescale (hγ _) (hs _ l) _ (P.add_measurable _ l) (P.add_nonneg _ l)
      (P.add_memLp _ l), hZ0 _⟩)
    ⟨cm, Cm, hcm, fun n => by
      have hm : mass (W₀ (σ n)) Set.univ = (∫⁻ x, ENNReal.ofReal (P.seed (σ n) l x)).toReal := by
        rw [mass, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall (hW₀0 _)) (hW₀m _).aestronglyMeasurable, hmassW]
      have h := (hσE n).1
      have hfin : ∫⁻ x, ENNReal.ofReal (P.seed (σ n) l x) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
      rw [hm]
      constructor
      · have := ENNReal.toReal_mono hfin h.1
        rwa [ENNReal.toReal_ofReal (mul_nonneg hcm.le (hγ _).le)] at this
      · have hC : 0 ≤ Cm * γ (σ n) := by
          have h3 := (ENNReal.ofReal_le_ofReal_iff'.1 (h.1.trans h.2))
          have : 0 < cm * γ (σ n) := mul_pos hcm (hγ _)
          rcases h3 with h3 | h3 <;> linarith
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
        rwa [ENNReal.toReal_ofReal hC] at this⟩
    ⟨Cs, fun n x hx => by
      have hx' : P.seed (σ n) l (X (σ n) l + (s (σ n) l)⁻¹ • x) ≠ 0 := by
        intro h0; apply hx; simp [W₀, rescale, h0]
      have h := (hσE n).2.1 _ hx'
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs _ l).le),
        ← mul_assoc, mul_inv_cancel₀ (hs _ l).ne', one_mul] at h⟩
    (fun ε' hε' => by
      filter_upwards [P.seed_pair ε' hε', hσ] with n hn hσn
      simp only [hσn]
      rw [lintegral₂_rescale_mul_nc (hs n l) (X n l) (P.seed n l)
        (fun w => Real.log (‖w‖ / P.ρ n l) ^ 2)]
      simp only [norm_smul, Real.norm_of_nonneg (hs n l).le]
      exact hn l)
    (by
      rw [isO1_iff]
      intro ε' hε'
      filter_upwards [P.add_lp (ε' / 2) (by positivity), hσ] with n hn hσn
      simp only [hσn]
      have h0 : 0 ≤ lpNorm (γ n) (Z n) := Real.rpow_nonneg (setIntegral_nonneg
        MeasurableSet.univ fun x _ => Real.rpow_nonneg (hZ0 n x) _) _
      rw [abs_of_nonneg (div_nonneg h0 (hγ n).le), div_lt_iff₀ (hγ n)]
      have := hn l
      have : 0 < ε' * γ n := mul_pos hε' (hγ n)
      linarith)
    (fun n => hZint_E _ (hσE n))
    (by
      rw [isO1_iff]
      intro ε' hε'
      filter_upwards [P.add_log (ε' / 2) (by positivity), hσ] with n hn hσn
      simp only [hσn]
      have hn' := hn l
      change |(∫ x, Z n x * hlog n x) / γ n| < ε'
      rw [hZint_eq n]
      have h0 := ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal
        (P.add n l x * (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2))
      rw [abs_of_nonneg (div_nonneg h0 (hγ n).le), div_lt_iff₀ (hγ n)]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn'
      rw [ENNReal.toReal_ofReal (by have := hγ n; positivity)] at h1
      have : 0 < ε' * γ n := mul_pos hε' (hγ n)
      linarith)
  filter_upwards [hST ε hε, hσ] with n hn hσn u hu
  have := hn u hu
  simp only [hσn] at this
  have hsum : ∀ x, rescale (s n l) (X n l) (P.seed n l + P.add n l) x = W₀ n x + Z n x := by
    intro x; simp [W₀, Z, rescale, mul_add]
  simp_rw [hsum]
  exact this

/-- Disjoint cells each `δ`-close to rank one in Hilbert–Schmidt norm have a neutral form at most
`m δ`. -/
theorem neutral_of_rank_one {γ u δ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hδ : 0 ≤ δ) {m : ℕ}
    (W : Fin m → Plane → ℝ) (ρ : Fin m → ℝ) (hW : ∀ i, Admissible γ (W i))
    (hWi : ∀ i, Integrable (W i))
    (hdisj : Pairwise fun i j => Disjoint (Function.support (W i)) (Function.support (W j)))
    (hHS : ∀ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W i x * W i y *
      (freeKernel u (x - y) - freeKernelAt u (ρ i)) ^ 2) ≤ ENNReal.ofReal (δ ^ 2))
    (f : L2) (hf : ∀ i, ⟪sqrtL2 (W i), f⟫_ℝ = 0) :
    ⟪bsMul (∑ i, W i) u f, f⟫_ℝ ≤ m * δ * ‖f‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : bsKernel (0 : Plane → ℝ) u = 0 := by
      funext x y; simp [bsKernel]
    simp [bsMul, h0, kernelOp_zero]
  set V := ∑ i, W i with hVdef
  set S : Fin m → Set Plane := fun i => Function.support (W i)
  set U := ⋃ i, S i
  have hS : ∀ i, MeasurableSet (S i) := fun i => (hW i).1 (measurableSet_singleton 0).compl
  have hVx : ∀ x, V x = ∑ i, W i x := fun x => Finset.sum_apply x _ _
  have hVeq : ∀ i x, x ∈ S i → V x = W i x := by
    intro i x hx
    rw [hVx, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    by_contra h
    exact Set.disjoint_left.1 (hdisj hji) h hx
  have hV0 : ∀ x, x ∉ U → V x = 0 := by
    intro x hx
    rw [hVx]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra h
    exact hx (Set.mem_iUnion.2 ⟨i, h⟩)
  have hW0 : ∀ i x, x ∉ S i → W i x = 0 := fun i x hx => Function.notMem_support.1 hx
  have P1 : ∀ i (g : Plane → ℝ) y,
      Real.sqrt (V y) * (S i).indicator g y = Real.sqrt (W i y) * g y := by
    intro i g y
    by_cases hy : y ∈ S i
    · rw [Set.indicator_of_mem hy, hVeq i y hy]
    · rw [Set.indicator_of_notMem hy, hW0 i y hy]; simp
  have P2 : ∀ (g : Plane → ℝ) y, Real.sqrt (V y) * U.indicator g y = Real.sqrt (V y) * g y := by
    intro g y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hV0 y hy]; simp
  have sumInd : ∀ (g : Plane → ℝ) a, ∑ i, (S i).indicator g a = U.indicator g a := by
    intro g a
    by_cases ha : a ∈ U
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
      rw [Set.indicator_of_mem ha, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp),
        Set.indicator_of_mem hi]
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.1 (hdisj hji) hj hi) _
    · rw [Set.indicator_of_notMem ha]
      exact Finset.sum_eq_zero fun i _ =>
        Set.indicator_of_notMem (fun hi => ha (Set.mem_iUnion.2 ⟨i, hi⟩)) _
  have hV : Admissible γ V := by
    have hmeas : Measurable V := by
      convert Finset.measurable_sum Finset.univ (fun i _ => (hW i).1) using 1
      ext x; simp [V]
    refine ⟨hmeas, fun x => ?_, memLp_finsetSum' _ fun i _ => (hW i).2.2.1, fun h => ?_⟩
    · rw [hVx]; exact Finset.sum_nonneg fun i _ => (hW i).2.1 x
    · apply (hW ⟨0, hm⟩).2.2.2
      filter_upwards [h] with x hx
      have hle := Finset.single_le_sum (f := fun i => W i x) (fun i _ => (hW i).2.1 x)
        (Finset.mem_univ ⟨0, hm⟩)
      rw [Pi.zero_apply, hVx] at hx
      exact le_antisymm (by simpa [hx] using hle) ((hW _).2.1 x)
  have hT := bsMul_isPositive hγ hV hu
  have hk : IsBoundedKernel volume (bsKernel V u) := isBoundedKernel_bs_of_admissible hγ hV hu
  have hki : ∀ i, IsBoundedKernel volume (bsKernel (W i) u) := fun i =>
    isBoundedKernel_bs_of_admissible hγ (hW i) hu
  set φ : Fin m → L2 := fun i => ((Lp.memLp f).indicator (hS i).nullMeasurableSet).toLp _
  have hφ : ∀ i, (φ i : Plane → ℝ) =ᵐ[volume] (S i).indicator f := fun i =>
    MemLp.coeFn_toLp _
  set ψ := ∑ i, φ i
  have hψ : (ψ : Plane → ℝ) =ᵐ[volume] U.indicator f := by
    filter_upwards [Stability.coeFn_finset_sum Finset.univ φ, ae_all_iff.2 hφ] with a h1 h2
    rw [h1, Finset.sum_apply, ← sumInd]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have I2 : ⟪bsMul V u f, f⟫_ℝ = ⟪bsMul V u ψ, ψ⟫_ℝ := by
    rw [real_inner_comm f, real_inner_comm ψ]
    simp only [bsMul]
    rw [inner_kernelOp hk, inner_kernelOp hk, Stability.kform_congr hψ hψ]
    refine (integral_congr_ae (Eventually.of_forall fun a => ?_)).symm
    have hin : ∀ b, bsKernel V u a b * U.indicator f b = bsKernel V u a b * f b := fun b => by
      simp only [bsKernel]
      rw [mul_assoc, P2, ← mul_assoc]
    simp only [hin]
    by_cases ha : a ∈ U
    · rw [Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha]
      simp [bsKernel, hV0 a ha]
  have P1' : ∀ i (g : Plane → ℝ) y,
      Real.sqrt (W i y) * (S i).indicator g y = Real.sqrt (W i y) * g y := by
    intro i g y
    by_cases hy : y ∈ S i
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hW0 i y hy]; simp
  have I1 : ∀ i, ⟪bsMul V u (φ i), φ i⟫_ℝ = ⟪φ i, bsMul (W i) u (φ i)⟫_ℝ := by
    intro i
    rw [real_inner_comm (φ i)]
    simp only [bsMul]
    rw [inner_kernelOp hk, inner_kernelOp (hki i), Stability.kform_congr (hφ i) (hφ i),
      Stability.kform_congr (hφ i) (hφ i)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : a ∈ S i
    · rw [Set.indicator_of_mem ha]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only [bsKernel]
      rw [hVeq i a ha, mul_assoc, P1, mul_assoc (Real.sqrt (W i a) * freeKernel u (a - b)), P1']
    · rw [Set.indicator_of_notMem ha]
      simp
  have hcL : ∀ i, MemLp (fun x => Real.sqrt (W i x)) 2 := fun i =>
    (memLp_two_iff_integrable_sq (hW i).1.sqrt.aestronglyMeasurable).2
      ((hWi i).congr (Eventually.of_forall fun x => (Real.sq_sqrt ((hW i).2.1 x)).symm))
  have cell : ∀ i, ⟪φ i, bsMul (W i) u (φ i)⟫_ℝ ≤ δ * ‖φ i‖ ^ 2 := by
    intro i
    refine Stability.inner_bsMul_le_of_hs (hW i) (hWi i) hδ (hHS i) (φ i) ?_
    have h := hf i
    rw [MeasureTheory.L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    have hs : sqrtL2 (W i) = (hcL i).toLp _ := by simp [sqrtL2, toL2Fun, hcL i]
    filter_upwards [hs ▸ MemLp.coeFn_toLp (hcL i), hφ i] with a ha hb
    rw [ha, hb, P1']
    simp [mul_comm]
  have hnorm : ∑ i, ‖φ i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have e : ∀ i, ‖φ i‖ ^ 2 = ∫ a, (S i).indicator (fun a => f a ^ 2) a := by
      intro i
      rw [Cells.norm_sq_L2]
      refine integral_congr_ae ?_
      filter_upwards [hφ i] with a ha
      rw [ha]
      by_cases h : a ∈ S i <;> simp [h]
    have hint : ∀ i, Integrable fun a => (S i).indicator (fun a => f a ^ 2) a := fun i =>
      (Cells.integrable_sq_L2 f).indicator (hS i)
    simp_rw [e]
    rw [← integral_finsetSum _ fun i _ => hint i]
    simp_rw [sumInd (fun a => f a ^ 2)]
    rw [Cells.norm_sq_L2]
    refine integral_mono ((Cells.integrable_sq_L2 f).indicator
      (MeasurableSet.iUnion hS)) (Cells.integrable_sq_L2 f) fun a => ?_
    by_cases h : a ∈ U
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, sq_nonneg]
  calc ⟪bsMul V u f, f⟫_ℝ = ⟪bsMul V u ψ, ψ⟫_ℝ := I2
    _ ≤ (Finset.univ : Finset (Fin m)).card * ∑ i, ⟪bsMul V u (φ i), φ i⟫_ℝ :=
        Stability.inner_sum_le_card_mul hT _ φ
    _ = m * ∑ i, ⟪φ i, bsMul (W i) u (φ i)⟫_ℝ := by
        rw [Finset.card_univ, Fintype.card_fin]; simp only [I1]
    _ ≤ m * ∑ i, δ * ‖φ i‖ ^ 2 := by
        gcongr with i; exact cell i
    _ = m * δ * ∑ i, ‖φ i‖ ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ m * δ * ‖f‖ ^ 2 := by gcongr

end ScreenStage

end LTFixedRank
