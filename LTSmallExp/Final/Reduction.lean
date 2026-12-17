import LTSmallExp.Basic.Bridge
import LTFixedRank.Optimizer.Existence.Perturb

/-!
# Reduction of Theorem 1 to bounded compactly supported violations

Paper, Section 11 (first sentences) and Section 5 ("We pass to `M_∞` by monotone convergence").

* `main_of_uniformFiniteRank`: one threshold `γ₀` for all finite ranks gives Theorem 1, including
  `n = ∞` since `L_∞ = sup_N L_N` (`L_top`), and `L₁ < ∞` (`LTFixedRank.L_one_ne_top`).
* `uniformFiniteRank_of_noBoundedViolation`: a strict violation `L_1 < L_N` at finite rank gives an
  admissible `V` with `M_N(V) > L₁ ∫ V^p`; it persists after truncation in space and height
  (`V ↦ min(V, h) 1_{|x| < R}`), since the min–max values and `∫ V^p` converge, and
  `M_∞ ≥ M_N`.
* `noBoundedViolation_of_false`: the uniform statement follows if no sequence of violations
  along `γ_k → 0` exists (`ViolationSeq`).

The content of Sections 2–11 of the paper is `ViolationSeq → False`.

## Truncation

The paper (L1975–1976) says that a strict violation "persists at finite rank and after
truncation in space and height by testing on that spectral space". Here the truncations are
`trunc V n = min(V, n) 𝟙_{|x| < n}`. They are bounded, compactly supported, increase to `V`, and
`∫ (V - trunc V n)^p → 0` by dominated convergence. The lower semicontinuity
`k_j(V)² ≤ liminf_n k_j(trunc V n)²` is proved uniformly in the test function rather than on one
spectral space: by the rank-one Lieb–Thirring inequality `L₁ < ∞` the difference `V - trunc V n`
is form bounded with relative bound `δ` and constant `δ (L₁ δ^{-p} ∫ (V - trunc V n)^p)^{1/γ}`
(`LTFixedRank.integral_mul_sq_le_eps`), and such a form perturbation moves every min–max value by
at most `δ (2A + 1)`, where `A` is the constant of the relative form bound `1/2` of `V`
(`LTFixedRank.kSq_le_kSq_add`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp

/-- One threshold for all finite ranks: `L_N ≤ L_1` for `0 < γ < γ₀` and every `N`. -/
def UniformFiniteRank : Prop :=
  ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ N : ℕ,
    LTFixedRank.L N γ ≤ LTFixedRank.L 1 γ

theorem main_of_uniformFiniteRank (h : UniformFiniteRank) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      L 1 γ ≠ ⊤ ∧ ∀ n : ℕ∞, 1 ≤ n → L n γ = L 1 γ := by
  obtain ⟨γ₀, hγ₀, h⟩ := h
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ => ⟨(L_one_eq γ).symm ▸ LTFixedRank.L_one_ne_top hγ,
    fun n hn => le_antisymm ?_ (L_mono γ hn)⟩⟩
  calc L n γ ≤ L ⊤ γ := L_mono γ le_top
    _ = ⨆ N : ℕ, L N γ := L_top γ
    _ ≤ L 1 γ := iSup_le fun N => by
        rw [L_natCast, L_one_eq]
        exact h γ hγ hγγ₀ N

/-- Bounded potentials with compact support. -/
def IsBoundedCompact (V : Plane → ℝ) : Prop :=
  (∃ B : ℝ, ∀ x, V x ≤ B) ∧ HasCompactSupport V

/-- For small `γ` no bounded compactly supported potential violates `M_∞(V) ≤ L₁ ∫ V^p`. -/
def NoBoundedViolation : Prop :=
  ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ V : Plane → ℝ, Admissible γ V →
    IsBoundedCompact V → momentSum ⊤ γ V ≤ L 1 γ * potentialNorm γ V

/-! ### Truncation in space and height -/

/-- The truncation `min(V, R) 𝟙_{|x| < R}` of a potential in space and height. -/
def trunc (V : Plane → ℝ) (R : ℝ) : Plane → ℝ :=
  (Metric.ball (0 : Plane) R).indicator fun x => min (V x) R

section Trunc

variable {V : Plane → ℝ}

theorem trunc_nonneg (hV : ∀ x, 0 ≤ V x) {R : ℝ} (hR : 0 ≤ R) (x : Plane) :
    0 ≤ trunc V R x :=
  Set.indicator_nonneg (fun x _ => le_min (hV x) hR) x

theorem trunc_le (hV : ∀ x, 0 ≤ V x) (R : ℝ) (x : Plane) : trunc V R x ≤ V x := by
  unfold trunc
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · rw [Set.indicator_of_mem hx]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx]
    exact hV x

theorem trunc_le_const {R : ℝ} (hR : 0 ≤ R) (x : Plane) : trunc V R x ≤ R := by
  unfold trunc
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · rw [Set.indicator_of_mem hx]
    exact min_le_right _ _
  · rw [Set.indicator_of_notMem hx]
    exact hR

theorem trunc_mono (hV : ∀ x, 0 ≤ V x) {R R' : ℝ} (hR : 0 ≤ R) (hRR' : R ≤ R') (x : Plane) :
    trunc V R x ≤ trunc V R' x := by
  unfold trunc
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Metric.ball_subset_ball hRR' hx)]
    exact min_le_min_left _ hRR'
  · rw [Set.indicator_of_notMem hx]
    exact trunc_nonneg hV (hR.trans hRR') x

theorem eventually_trunc_eq (x : Plane) : ∀ᶠ n : ℕ in atTop, trunc V n x = V x := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max ‖x‖ (V x))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hn' : max ‖x‖ (V x) < n := hn₀.trans_le (Nat.cast_le.2 hn)
  have hx : x ∈ Metric.ball (0 : Plane) n := by
    rw [mem_ball_zero_iff]
    exact (le_max_left _ _).trans_lt hn'
  rw [trunc, Set.indicator_of_mem hx, min_eq_left ((le_max_right _ _).trans hn'.le)]

theorem measurable_trunc (hV : Measurable V) (R : ℝ) : Measurable (trunc V R) :=
  (hV.min measurable_const).indicator measurableSet_ball

theorem isBoundedCompact_trunc {R : ℝ} (hR : 0 ≤ R) : IsBoundedCompact (trunc V R) := by
  refine ⟨⟨R, trunc_le_const hR⟩,
    HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R) fun x hx => ?_⟩
  rw [trunc, Set.indicator_of_notMem fun h => hx (Metric.ball_subset_closedBall h)]

theorem memLp_trunc {γ : ℝ} (hV : Admissible γ V) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (trunc V R) (ENNReal.ofReal (1 + γ)) :=
  hV.2.2.1.of_le (measurable_trunc hV.1 R).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (trunc_nonneg hV.2.1 hR x), Real.norm_of_nonneg (hV.2.1 x)]
      exact trunc_le hV.2.1 R x)

theorem potentialNorm_trunc_le {γ : ℝ} (hγ : 0 < γ) (hV : ∀ x, 0 ≤ V x) {R : ℝ} (hR : 0 ≤ R) :
    potentialNorm γ (trunc V R) ≤ potentialNorm γ V :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (trunc_nonneg hV hR x) (trunc_le hV R x) (by linarith))

/-- The truncations of an admissible potential are admissible from some `n` on. -/
theorem eventually_admissible_trunc {γ : ℝ} (hV : Admissible γ V) :
    ∀ᶠ n : ℕ in atTop, Admissible γ (trunc V n) := by
  have hex : ∃ n₀ : ℕ, ¬ (trunc V n₀ =ᵐ[volume] 0) := by
    by_contra! h
    apply hV.2.2.2
    filter_upwards [ae_all_iff.2 h] with x hx
    obtain ⟨n, hn⟩ := (eventually_trunc_eq (V := V) x).exists
    rw [← hn]
    exact hx n
  obtain ⟨n₀, hn₀⟩ := hex
  filter_upwards [eventually_ge_atTop n₀] with n hn
  refine ⟨measurable_trunc hV.1 n, trunc_nonneg hV.2.1 n.cast_nonneg, memLp_trunc hV n.cast_nonneg,
    fun h0 => hn₀ ?_⟩
  filter_upwards [h0] with x hx
  simp only [Pi.zero_apply] at hx ⊢
  refine le_antisymm ?_ (trunc_nonneg hV.2.1 n₀.cast_nonneg x)
  rw [← hx]
  exact trunc_mono hV.2.1 n₀.cast_nonneg (Nat.cast_le.2 hn) x

/-- `∫ (V - trunc V n)^p → 0` (dominated convergence). -/
theorem tendsto_potentialNorm_sub_trunc {γ : ℝ} (hγ : 0 < γ) (hV : Admissible γ V) :
    Tendsto (fun n : ℕ => potentialNorm γ (fun x => V x - trunc V n x)) atTop (𝓝 0) := by
  have hlim : ∀ x, Tendsto (fun n : ℕ => ENNReal.ofReal ((V x - trunc V n x) ^ (1 + γ))) atTop
      (𝓝 0) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_trunc_eq x] with n hn
    rw [hn, sub_self, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
  have h := tendsto_lintegral_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) x => ENNReal.ofReal ((V x - trunc V n x) ^ (1 + γ))) (f := fun _ => 0)
    (fun x => ENNReal.ofReal (V x ^ (1 + γ)))
    (fun n => ENNReal.measurable_ofReal.comp ((hV.1.sub (measurable_trunc hV.1 n)).pow_const _))
    (fun n => Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (sub_nonneg.2 (trunc_le hV.2.1 n x))
        (sub_le_self _ (trunc_nonneg hV.2.1 n.cast_nonneg x)) (by linarith)))
    (LTFixedRank.potentialNorm_ne_top_of_isPot hγ (LTFixedRank.Admissible.isPot hV))
    (Eventually.of_forall hlim)
  simpa [potentialNorm] using h

end Trunc

/-! ### Lower semicontinuity of the min–max values under truncation -/

/-- `∫ W f²` is a genuine integral for `W ∈ L^{1+γ}` and a test function `f`. -/
theorem integrable_mul_sq_of_memLp {γ : ℝ} (hγ : 0 < γ) {W f : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hf : f ∈ LTFixedRank.testFunctions) :
    Integrable fun x => W x * f x ^ 2 := by
  have hloc := hW.locallyIntegrable (by simp; linarith)
  have h2 : HasCompactSupport fun x => f x ^ 2 :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  simpa [smul_eq_mul] using
    hloc.integrable_smul_right_of_hasCompactSupport (hf.1.continuous.pow 2) h2

/-- For every `η > 0`, eventually `k_j(V)² ≤ k_j(trunc V n)² + η` for all `j`. The truncation
error `U_n = V - trunc V n` satisfies `∫ U_n f² ≤ δ (∫|∇f|² + ∫ f²)` once
`L₁ δ^{-p} ∫ U_n^p ≤ 1` (relative form bound from `L₁ < ∞`), and the min–max values move by at
most `δ (2A + 1)` under such a perturbation. -/
theorem eventually_kSq_le_trunc_add {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j, LTFixedRank.kSq V j ≤ LTFixedRank.kSq (trunc V n) j + η := by
  have hL := LTFixedRank.L_one_ne_top hγ
  set A : ℝ := 1 / 2 * ((LTFixedRank.L 1 γ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 + γ))) *
    LTFixedRank.potentialNorm γ V) ^ (1 / γ)).toReal with hAdef
  have hA0 : 0 ≤ A := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hA : ∀ f ∈ LTFixedRank.testFunctions,
      ∫ x, V x * f x ^ 2 ≤ LTFixedRank.kin f / 2 + A * LTFixedRank.massSq f := by
    intro f hf
    have h := LTFixedRank.integral_mul_sq_le_eps hγ hL (LTFixedRank.Admissible.isPot hV) hf
      (ε := 1 / 2) (by norm_num)
    rw [hAdef]
    linarith
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (δ * (2 * A + 1)) ≤ η := by
    by_cases ht : η = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · refine ⟨η.toReal / (2 * A + 1), div_pos (ENNReal.toReal_pos hη.ne' ht) (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ (by linarith : (2 * A + 1) ≠ 0), ENNReal.ofReal_toReal ht]
  have hc : LTFixedRank.L 1 γ * ENNReal.ofReal (δ ^ (-(1 + γ))) ≠ ⊤ :=
    ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top
  have hlim := ENNReal.Tendsto.const_mul (tendsto_potentialNorm_sub_trunc hγ hV) (Or.inr hc)
  simp only [potentialNorm_eq, mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos] with n hn j
  have hU : LTFixedRank.IsPot γ (fun x => V x - trunc V n x) :=
    ⟨hV.1.sub (measurable_trunc hV.1 n), fun x => sub_nonneg.2 (trunc_le hV.2.1 n x),
      hV.2.2.1.sub (memLp_trunc hV n.cast_nonneg)⟩
  have hsmall : ((LTFixedRank.L 1 γ * ENNReal.ofReal (δ ^ (-(1 + γ))) *
      LTFixedRank.potentialNorm γ (fun x => V x - trunc V n x)) ^ (1 / γ)).toReal ≤ 1 := by
    have h1 := ENNReal.rpow_le_one hn.le (by positivity : (0 : ℝ) ≤ 1 / γ)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  refine le_trans ?_ (add_le_add le_rfl hδη)
  refine LTFixedRank.kSq_le_kSq_add hδ.le (fun f hf => ?_) hA j
  have h1 := LTFixedRank.integral_mul_sq_le_eps hγ hL hU hf hδ
  have hiT := integrable_mul_sq_of_memLp hγ (memLp_trunc hV n.cast_nonneg) hf
  have hiU := integrable_mul_sq_of_memLp hγ hU.2.2 hf
  have hsplit : ∫ x, V x * f x ^ 2 =
      (∫ x, trunc V n x * f x ^ 2) + ∫ x, (V x - trunc V n x) * f x ^ 2 := by
    rw [← integral_add hiT hiU]
    congr 1
    funext x
    ring
  have hm := LTFixedRank.massSq_nonneg f
  have h2 := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hδ.le hm)
  linarith

/-- Lower semicontinuity of finite sums in `ℝ≥0∞` along a filter. -/
theorem eventually_lt_sum {ι α : Type*} {l : Filter α} (s : Finset ι) {a : ι → ℝ≥0∞}
    {b : ι → α → ℝ≥0∞} (h : ∀ i ∈ s, ∀ c < a i, ∀ᶠ x in l, c < b i x) {c : ℝ≥0∞}
    (hc : c < ∑ i ∈ s, a i) : ∀ᶠ x in l, c < ∑ i ∈ s, b i x := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp at hc
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, ∀ c < a k, ∀ᶠ x in l, c < b k x :=
      fun k hk => h k (Finset.mem_insert_of_mem hk)
    have hi' := h i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi] at hc
    simp only [Finset.sum_insert hi]
    rcases eq_or_ne (a i) 0 with ha | ha
    · rw [ha, zero_add] at hc
      filter_upwards [ih hs hc] with x hx
      exact hx.trans_le le_add_self
    rcases eq_or_ne (∑ k ∈ s, a k) 0 with hz | hz
    · rw [hz, add_zero] at hc
      filter_upwards [hi' c hc] with x hx
      exact hx.trans_le le_self_add
    obtain ⟨c₁, hc₁, c₂, hc₂, hc'⟩ := ENNReal.exists_lt_add_of_lt_add hc ha hz
    filter_upwards [hi' c₁ hc₁, ih hs hc₂] with x h1 h2
    exact hc'.trans (ENNReal.add_lt_add h1 h2)

/-- `k_j(V)^{2γ} ≤ liminf_n k_j(trunc V n)^{2γ}`. -/
theorem eventually_lt_kSq_rpow_trunc {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (j : ℕ) {c : ℝ≥0∞} (hc : c < LTFixedRank.kSq V j ^ γ) :
    ∀ᶠ n : ℕ in atTop, c < LTFixedRank.kSq (trunc V n) j ^ γ := by
  have hc' : c ^ (1 / γ) < LTFixedRank.kSq V j := by
    have := ENNReal.rpow_lt_rpow hc (by positivity : 0 < 1 / γ)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hγ.ne', ENNReal.rpow_one] at this
  obtain ⟨r, hr, hcr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hc'
  filter_upwards [eventually_kSq_le_trunc_add hγ hV (ENNReal.coe_pos.2 hr)] with n hn
  have h1 : c ^ (1 / γ) < LTFixedRank.kSq (trunc V n) j :=
    (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1 (hcr.trans_le (hn j))
  have h2 := ENNReal.rpow_lt_rpow h1 hγ
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hγ.ne', ENNReal.rpow_one] at h2

/-- A bound `M_N(trunc V n) ≤ B` for all large `n` passes to `V`. -/
theorem momentSum_le_of_trunc {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) (N : ℕ)
    {B : ℝ≥0∞} (h : ∀ᶠ n : ℕ in atTop, LTFixedRank.momentSum N γ (trunc V n) ≤ B) :
    LTFixedRank.momentSum N γ V ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  have hev := eventually_lt_sum (Finset.range N) (a := fun j => LTFixedRank.kSq V (j + 1) ^ γ)
    (l := atTop) (b := fun j (n : ℕ) => LTFixedRank.kSq (trunc V n) (j + 1) ^ γ)
    (fun j _ _ hc => eventually_lt_kSq_rpow_trunc hγ hV (j + 1) hc) hlt
  obtain ⟨n, h1, h2⟩ := (hev.and h).exists
  exact absurd (h1.trans_le h2) (lt_irrefl _)

/-- Paper, L1975–1976: a strict violation `L₁ < L_N` at a finite rank `N` persists after
truncation in space and height, and `M_∞ ≥ M_N`; so it gives a bounded compactly supported
violation of `M_∞ ≤ L₁ ∫ V^p`. -/
theorem uniformFiniteRank_of_noBoundedViolation (h : NoBoundedViolation) :
    UniformFiniteRank := by
  obtain ⟨γ₀, hγ₀, h⟩ := h
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ N => iSup₂_le fun V hV => ENNReal.div_le_of_le_mul ?_⟩
  refine momentSum_le_of_trunc hγ hV N ?_
  filter_upwards [eventually_admissible_trunc hV] with n hn
  rw [← momentSum_natCast, ← L_one_eq, ← potentialNorm_eq]
  calc momentSum N γ (trunc V n) ≤ momentSum ⊤ γ (trunc V n) := momentSum_mono γ _ le_top
    _ ≤ L 1 γ * potentialNorm γ (trunc V n) :=
        h γ hγ hγγ₀ _ hn (isBoundedCompact_trunc n.cast_nonneg)
    _ ≤ L 1 γ * potentialNorm γ V := by
        gcongr
        exact potentialNorm_trunc_le hγ hV.2.1 n.cast_nonneg

/-- A sequence of bounded compactly supported violations `M_∞(V_k) > L₁ ∫ V_k^p` along exponents
`γ_k → 0`. -/
structure ViolationSeq where
  γ : ℕ → ℝ
  γ_pos : ∀ k, 0 < γ k
  γ_lim : Tendsto γ atTop (𝓝 0)
  V : ℕ → Plane → ℝ
  admissible : ∀ k, Admissible (γ k) (V k)
  boundedCompact : ∀ k, IsBoundedCompact (V k)
  violation : ∀ k, L 1 (γ k) * potentialNorm (γ k) (V k) < momentSum ⊤ (γ k) (V k)

/-- If `NoBoundedViolation` fails, there are violations for `γ_k ∈ (0, 1/(k+1))`. -/
theorem noBoundedViolation_of_false (h : ViolationSeq → False) : NoBoundedViolation := by
  by_contra hne
  simp only [NoBoundedViolation, not_exists, not_and, not_forall, not_le] at hne
  choose γ hγ hγlt V hV hVb hviol using
    fun k : ℕ => hne (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  exact h ⟨γ, hγ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (hγ k).le) (fun k => (hγlt k).le),
    V, hV, hVb, hviol⟩

end LTSmallExp
