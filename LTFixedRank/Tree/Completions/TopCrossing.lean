import LTFixedRank.Shallow.FieldRep
import LTFixedRank.Tree.Completions
import LTFixedRank.Spectral.RootCrossing
import LTFixedRank.Tree.Completions.MinMax
import LTFixedRank.Optimizer.Existence.LocalCompact.Mollify
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Spectral.EigK
import LTFixedRank.Tree.Completions.TopBlocks
import LTFixedRank.Tree.Completions.BlockTransfer
import LTFixedRank.Shallow.Blocks.BaseHyp

/-!
# Birman–Schwinger crossings of the top blocks

The separate root `p_i = sepRoot` is the `(m+1)`-st momentum of `𝒲 + Y_i`, `𝒲 = C.bg n`. The
background has exactly `m` levels above `p_i²`: its first `m` levels dominate those of the compact
background `W₀ ≤ 𝒲`, which lie above `4u²` on the window, and its `(m+1)`-st level is at most
`k_{m+1}² = 1` (since `𝒲 ≤ V'`) and avoids every `u²`, `u` in the window, hence lies below `h²`.
Background inertia (`bs_inertia_of_integrable`) and `eig_bsBg_le_one_of_root` then give
`eig (√Y_i R_{p_i}^𝒲 √Y_i) 1 = 1` (`ShallowCells.sep_cross_top`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- `L²(ℝ²)` has subspaces of every finite dimension (indicators of disjoint balls). -/
theorem L2_exists_finrank (k : ℕ) : ∃ V : Submodule ℝ L2, Module.finrank ℝ V = k := by
  set e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let c : Fin k → Plane := fun a => ((a : ℕ) : ℝ) • e
  have hdist : ∀ a b : Fin k, a ≠ b → 1 ≤ dist (c a) (c b) := by
    intro a b hab
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    have h1 : ((a : ℕ) : ℝ) + 1 ≤ b ∨ ((b : ℕ) : ℝ) + 1 ≤ a := by
      rcases Nat.lt_or_gt_of_ne this with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rw [le_abs]
    rcases h1 with h | h
    · right; linarith
    · left; linarith
  let v : Fin k → L2 := fun a =>
    indicatorConstLp 2 (measurableSet_ball (x := c a) (ε := 1 / 2)) measure_ball_lt_top.ne (1 : ℝ)
  have hinner : ∀ a b, ⟪v a, v b⟫_ℝ = (volume : Measure Plane).real
      (Metric.ball (c a) (1 / 2) ∩ Metric.ball (c b) (1 / 2)) := by
    intro a b
    simp only [v]
    rw [L2.inner_indicatorConstLp_indicatorConstLp]
    simp
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun a h => ?_) fun a b hab => ?_
    · have := hinner a a
      rw [h, inner_zero_left, Set.inter_self] at this
      have hpos : 0 < (volume : Measure Plane).real (Metric.ball (c a) (1 / 2)) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
      linarith
    · show ⟪v a, v b⟫_ℝ = 0
      rw [hinner, (Metric.ball_disjoint_ball (by linarith [hdist a b hab])).inter_eq]
      simp
  exact ⟨Submodule.span ℝ (Set.range v), by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

/-- Min–max values are monotone in the potential. -/
theorem kSq_mono_of_le {γ : ℝ} (hγ : 0 < γ) {V V' : Plane → ℝ} (hVm : Measurable V)
    (hV'm : Measurable V') (hP : potentialNorm γ (fun x => |V x|) ≠ ⊤)
    (hP' : potentialNorm γ (fun x => |V' x|) ≠ ⊤) (hle : ∀ x, V x ≤ V' x) (j : ℕ) :
    kSq V j ≤ kSq V' j := by
  unfold kSq
  refine iSup_mono fun G => iSup_mono fun hG => iSup_mono fun _ =>
    iInf_mono fun f => iInf_mono fun hfG => iInf_mono fun hf0 => ?_
  have hf := hG hfG
  have hm := massSq_pos hf hf0
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := integrable_mul_sq hγ hVm hP hf
  have h2 := integrable_mul_sq hγ hV'm hP' hf
  have hint : ∫ x, V x * f x ^ 2 ≤ ∫ x, V' x * f x ^ 2 :=
    integral_mono h1 h2 fun x => mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)
  have he : energy V' f ≤ energy V f := by unfold energy; linarith
  have : energy V' f / massSq f ≤ energy V f / massSq f := div_le_div_of_nonneg_right he hm.le
  linarith

theorem potentialNorm_abs_ne_top {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : MemLp V (ENNReal.ofReal (1 + γ))) : potentialNorm γ (fun x => |V x|) ≠ ⊤ := by
  have e : (fun x => |V x|) = V := funext fun x => abs_of_nonneg (hV0 x)
  rw [e]; exact potentialNorm_ne_top_of_memLp hγ hV0 hV

theorem kSq_eq_ofReal_of_momentum {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {i : ℕ} (hi : 1 ≤ i) {p : ℝ} (hp : 0 ≤ p) (h : momentum V i = p) :
    kSq V i = ENNReal.ofReal (p ^ 2) := by
  have hfin := kSq_ne_top hγ hV hi
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← h, momentum, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- **The single-cell crossing.** At the `(m+1)`-st root `p` of `W + Y`, with exactly `m` levels
of `W` above `p²` (the first `m` at least `4p²`), the top value of `√Y R_p^W √Y` is one. -/
theorem eig_bsBg_one_eq_one {γ : ℝ} (hγ : 0 < γ) {W Y : Plane → ℝ} {m : ℕ} {p : ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hp : 0 < p)
    (hroot : momentum (W + Y) (m + 1) = p)
    (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W j) :
    eig (bsBg W Y p) 1 = 1 := by
  refine le_antisymm (eig_bsBg_le_one_of_root hγ hW hW1 hWm hW0 hY hp hroot hhigh hlow) ?_
  have hBS : BSData γ W := ⟨hWm, hW0, hW⟩
  have hWY : Admissible γ (W + Y) := Admissible.add_left hBS hY
  have hkWY := kSq_eq_ofReal_of_momentum hγ hWY (by omega) hp.le hroot
  have hhigh' : ∀ j, m + 1 ≤ j → kSq W j < ENNReal.ofReal (p ^ 2) := fun j hj =>
    (kSq_antitone W hj).trans_lt hhigh
  have hlowlev : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (p ^ 2) < kSq W j := fun j hj hjm =>
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
      (hlow j hj hjm)
  have hgap : NoEigenAt W p := by
    intro j hj
    rcases le_or_gt j m with hjm | hjm
    · exact (hlowlev j hj hjm).ne'
    · exact (hhigh' j hjm).ne
  have hin := bs_inertia_of_integrable hγ hW hW1 hWm hW0 hY hp hgap
  have hS1 : ((m + 1 : ℕ) : ℕ∞) ≤
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j}.encard := by
    have hsub : ((Finset.Icc 1 (m + 1) : Finset ℕ) : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      refine ⟨hj.1, ?_⟩
      rw [← hkWY]
      exact kSq_antitone _ hj.2
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hS2 : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j}.encard ≤ (m : ℕ∞) := by
    have hsub : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j} ⊆
        ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
      rintro j ⟨hj1, hj⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hjm
      exact absurd hj (not_lt.2 (hhigh' j (by omega)).le)
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hcount : count (bsBg W Y p) 1 ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hin
    have := hS1.trans (hin.le.trans hS2)
    norm_cast at this
    omega
  obtain ⟨j, hj1, hj⟩ := Set.nonempty_of_encard_ne_zero hcount
  have := eig_le_max_eig_one (bsBg W Y p) hj1
  rcases le_total (eig (bsBg W Y p) 1) 0 with h' | h'
  · rw [max_eq_right h'] at this; linarith
  · rw [max_eq_left h'] at this; linarith

/-! ### Crossings of the `k`-th value -/

section Kth

variable {γ : ℝ} {W Y : Plane → ℝ} {m : ℕ} {p : ℝ}

/-- The levels of the background against a momentum `u ∈ [p, 2p)`. -/
theorem noEigenAt_of_levels (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W j) {u : ℝ} (hp : 0 < p)
    (hu1 : p ≤ u) (hu2 : u < 2 * p) :
    NoEigenAt W u ∧ {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j}.encard = m := by
  have hlt : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (u ^ 2) < kSq W j := fun j hj hjm =>
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)) (hlow j hj hjm)
  have hgt : ∀ j, m + 1 ≤ j → kSq W j < ENNReal.ofReal (u ^ 2) := fun j hj =>
    (kSq_antitone W hj).trans_lt (hhigh.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith)))
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases le_or_gt j m with hjm | hjm
    · exact (hlt j hj hjm).ne'
    · exact (hgt j hjm).ne
  · have : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j} = ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
      ext j
      simp only [Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · rintro ⟨hj1, hj⟩
        refine ⟨hj1, ?_⟩
        by_contra hjm
        exact absurd hj (not_lt.2 (hgt j (by omega)).le)
      · rintro ⟨hj1, hjm⟩; exact ⟨hj1, hlt j hj1 hjm⟩
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Lower half of the `k`-th crossing.** -/
theorem one_le_eig_bsBg_k (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hp : 0 < p) {k : ℕ}
    (hk : 1 ≤ k) (hroot : ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) (m + k))
    (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W j) :
    1 ≤ eig (bsBg W Y p) k := by
  obtain ⟨hgap, hm⟩ := noEigenAt_of_levels hhigh hlow hp le_rfl (by linarith)
  have hin := bs_inertia_of_integrable hγ hW hW1 hWm hW0 hY hp hgap
  rw [hm] at hin
  have hS1 : ((m + k : ℕ) : ℕ∞) ≤
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j}.encard := by
    have hsub : ((Finset.Icc 1 (m + k) : Finset ℕ) : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      exact ⟨hj.1, hroot.trans (kSq_antitone _ hj.2)⟩
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  rw [hin] at hS1
  have hc : (k : ℕ∞) ≤ count (bsBg W Y p) 1 := by
    rcases eq_or_ne (count (bsBg W Y p) 1) ⊤ with h | h
    · rw [h]; exact le_top
    · lift count (bsBg W Y p) 1 to ℕ using h with c hc
      have h' : m + k ≤ m + c := by exact_mod_cast hS1
      exact_mod_cast (show k ≤ c by omega)
  exact le_eig_of_le_count hk L2_exists_finrank hc

/-- **Upper half of the `k`-th crossing**, given that the `k`-th value does not drop
immediately to the right of `p`. -/
theorem eig_bsBg_le_one_k (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hp : 0 < p) {k : ℕ}
    (hk : 1 ≤ k) (hroot : kSq (W + Y) (m + k) ≤ ENNReal.ofReal (p ^ 2))
    (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W j)
    (hcont : 1 < eig (bsBg W Y p) k →
      ∀ ε > 0, ∃ u, p < u ∧ u < 2 * p ∧ eig (bsBg W Y p) k - ε ≤ eig (bsBg W Y u) k) :
    eig (bsBg W Y p) k ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu1, hu2, hu⟩ := hcont hcon ((eig (bsBg W Y p) k - 1) / 2) (by linarith)
  have hupos : 0 < u := hp.trans hu1
  obtain ⟨hgap, hm⟩ := noEigenAt_of_levels hhigh hlow hp hu1.le hu2
  have hin := bs_inertia_of_integrable hγ hW hW1 hWm hW0 hY hupos hgap
  rw [hm] at hin
  have hc : (k : ℕ∞) ≤ count (bsBg W Y u) 1 := le_count_of_le_eig L2_exists_finrank (by linarith)
  have hS : ((m + k : ℕ) : ℕ∞) ≤
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq (W + Y) j}.encard := by
    rw [hin]; push_cast; exact add_le_add_right hc _
  -- some index `j ≥ m + k` has `u² ≤ k_j²`
  have hex : ∃ j, m + k ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq (W + Y) j := by
    by_contra hne
    push Not at hne
    have hsub : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq (W + Y) j} ⊆
        ((Finset.Icc 1 (m + k - 1) : Finset ℕ) : Set ℕ) := by
      rintro j ⟨hj1, hj⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hjk
      exact absurd hj (not_le.2 (hne j (by omega)))
    have := hS.trans ((Set.encard_le_encard hsub).trans_eq (Set.encard_coe_eq_coe_finsetCard _))
    rw [Nat.card_Icc] at this
    norm_cast at this
    omega
  obtain ⟨j', hj', hju⟩ := hex
  have h1 : ENNReal.ofReal (u ^ 2) ≤ ENNReal.ofReal (p ^ 2) :=
    hju.trans ((kSq_antitone _ hj').trans hroot)
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  nlinarith

end Kth

/-! ### The top blocks -/

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

namespace FinalStage

/-- The `(m+1)`-st level of `V'` is `k_{m+1}² / k_{m+1}² = 1`. -/
theorem kSq_V'_unit (F : FinalStage T) (n : ℕ) : kSq (F.V' n) (F.m + 1) = 1 := by
  have hs : 0 < T.k n (F.m + 1) := F.k_pos n
  have hfin : kSq (T.V n) (F.m + 1) ≠ ⊤ :=
    kSq_ne_top (T.γ_pos n) (T.opt n).admissible (by omega)
  have hk : kSq (T.V n) (F.m + 1) = ENNReal.ofReal (T.k n (F.m + 1) ^ 2) := by
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    rw [OptSeq.k, momentum, Real.sq_sqrt ENNReal.toReal_nonneg]
  have e : F.V' n = dilate (T.k n (F.m + 1))⁻¹ (T.V n) := by
    rw [F.V'_eq n]; funext x; simp [rescale, dilate]
  rw [e, kSq_dilate (inv_pos.2 hs), hk, ← ENNReal.ofReal_mul (by positivity)]
  rw [inv_pow, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem h_pos_tc (F : FinalStage T) (n : ℕ) : 0 < F.h n := by
  have hj : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hfin : kSq (T.V n) j ≠ ⊤ := kSq_ne_top (T.γ_pos n) (T.opt n).admissible hj
  exact div_pos (Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)) (F.k_pos n)

theorem mem_shallowWindow_of (F : FinalStage T) (n : ℕ) {x : ℝ} (h1 : F.h n ≤ x) (h2 : x ≤ 1) :
    x ∈ shallowWindow (T.γ n) (F.h n) := by
  have hh := F.h_pos_tc n
  have hγ := T.γ_pos n
  have hh1 : F.h n ≤ 1 := h1.trans h2
  have e1 : Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have e2 : 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (by positivity)
  constructor
  · refine le_trans ?_ h1
    have : F.h n ^ 2 ≤ F.h n := by nlinarith
    nlinarith [Real.exp_pos (-(T.γ n ^ (-(1 / 2 : ℝ))))]
  · refine h2.trans ?_
    have : 1 ≤ (F.h n)⁻¹ := one_le_inv₀ hh |>.2 hh1
    nlinarith

end FinalStage

namespace ShallowCells

variable (C : ShallowCells F)

theorem W₀_le_bg (n : ℕ) (x : Plane) : F.W₀ n x ≤ C.bg n x := by
  have h1 := F.Z_nonneg n x
  have h2 := C.residual_nonneg n x
  simp only [ShallowCells.bg, FinalStage.W, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at h2 ⊢
  linarith

/-- The background levels at a momentum `p ∈ [h, 1]`: the first `m` are at least `4p²`, the
`(m+1)`-st is below `p²`. -/
theorem bg_levels : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ p, F.h n ≤ p → p ≤ 1 →
    kSq (C.bg n) (F.m + 1) < ENNReal.ofReal (p ^ 2) ∧
      ∀ j, 1 ≤ j → j ≤ F.m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq (C.bg n) j := by
  filter_upwards [bg_kernel_bounds C, F.background] with n hdata hback p hp1 hp2
  have hγ := T.γ_pos n
  have hp : 0 < p := (F.h_pos_tc n).trans_le hp1
  have hbgP := potentialNorm_abs_ne_top hγ (C.bg_nonneg n) (C.bg_memLp n)
  have hV'P := potentialNorm_abs_ne_top hγ (F.V'_nonneg n) (F.V'_memLp n)
  have hW₀mem : MemLp (F.W₀ n) (ENNReal.ofReal (1 + T.γ n)) :=
    F.memLp_of_le_V' n (F.W₀_measurable n) (F.W₀_nonneg n) fun x => by
      simp only [FinalStage.W₀]
      by_cases hx : x ∈ (F.Ω n)ᶜ
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x
  have hW₀P := potentialNorm_abs_ne_top hγ (F.W₀_nonneg n) hW₀mem
  refine ⟨?_, fun j' hj1 hjm => ?_⟩
  · -- the `(m+1)`-st level is at most one and avoids the window
    have hle1 : kSq (C.bg n) (F.m + 1) ≤ 1 := by
      rw [← F.kSq_V'_unit n]
      exact kSq_mono_of_le hγ (C.bg_measurable n) (F.V'_measurable n) hbgP hV'P
        (C.bg_le_V' n) _
    by_contra hcon
    push Not at hcon
    have hfin : kSq (C.bg n) (F.m + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    set x := (kSq (C.bg n) (F.m + 1)).toReal
    have hx1 : x ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle1; simpa using this
    have hxp : p ^ 2 ≤ x := by
      have := ENNReal.toReal_mono hfin hcon
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    set u := Real.sqrt x
    have hu1 : p ≤ u := Real.le_sqrt_of_sq_le hxp
    have hu2 : u ≤ 1 := Real.sqrt_le_one.2 hx1
    have hwin := F.mem_shallowWindow_of n (hp1.trans hu1) hu2
    have hgap := (hdata u hwin).1
    apply hgap (F.m + 1) (by omega)
    rw [Real.sq_sqrt (le_trans (by positivity) hxp), ENNReal.ofReal_toReal hfin]
  · -- the first `m` levels
    have hwin := F.mem_shallowWindow_of n hp1 hp2
    have h4 := hback.2 p hwin (hj1.trans hjm)
    calc ENNReal.ofReal (4 * p ^ 2) ≤ kSq (F.W₀ n) F.m := h4
      _ ≤ kSq (F.W₀ n) j' := kSq_antitone _ hjm
      _ ≤ kSq (C.bg n) j' := kSq_mono_of_le hγ (F.W₀_measurable n) (C.bg_measurable n) hW₀P
          hbgP (C.W₀_le_bg n) _

theorem bg_add_sum_Y' (n : ℕ) : C.bg n + ∑ i, C.Y n i = F.V' n := by
  funext x
  simp only [ShallowCells.bg, FinalStage.W, FinalStage.U, FinalStage.W₀, FinalStage.U₀,
    Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  by_cases hx : x ∈ F.Ω n
  · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    ring
  · simp [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_notMem hx]
    ring

theorem momentum_V'_eq (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    momentum (F.V' n) i = T.k n i / T.k n (F.m + 1) := by
  have hs : 0 < T.k n (F.m + 1) := F.k_pos n
  have e : F.V' n = dilate (T.k n (F.m + 1))⁻¹ (T.V n) := by
    rw [F.V'_eq n]; funext x; simp [rescale, dilate]
  rw [e, momentum, kSq_dilate (inv_pos.2 hs), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), div_eq_inv_mul]
  rfl

theorem coupledRoot_mem (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ F.q) :
    F.h n ≤ C.coupledRoot n Finset.univ k ∧ C.coupledRoot n Finset.univ k ≤ 1 := by
  have hj : F.m + F.q = j := F.m_add_q
  rw [ShallowCells.coupledRoot, C.bg_add_sum_Y' n, momentum_V'_eq n (by omega)]
  have hs : 0 < T.k n (F.m + 1) := F.k_pos n
  have hfin : ∀ i, 1 ≤ i → kSq (T.V n) i ≠ ⊤ := fun i hi =>
    kSq_ne_top (T.γ_pos n) (T.opt n).admissible hi
  have hanti : ∀ i i', 1 ≤ i → i ≤ i' → T.k n i' ≤ T.k n i := fun i i' hi hii' =>
    Real.sqrt_le_sqrt (ENNReal.toReal_mono (hfin i hi) (kSq_antitone _ hii'))
  constructor
  · exact div_le_div_of_nonneg_right (hanti _ _ (by omega) (by omega)) hs.le
  · exact div_le_one_of_le₀ (hanti _ _ (by omega) (by omega)) hs.le

theorem sumY_admissible : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (T.γ n) (∑ i, C.Y n i) := by
  filter_upwards [C.eventually_Y_admissible] with n hY
  have hq : 0 < F.q := F.one_le_q
  have hm : Measurable (∑ i, C.Y n i) := by
    have := Finset.measurable_sum (Finset.univ : Finset (Fin F.q)) fun i _ => C.Y_measurable n i
    convert this using 1; funext x; simp
  have h0 : ∀ x, 0 ≤ (∑ i, C.Y n i) x := fun x => by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ => C.Y_nonneg n i x
  refine ⟨hm, h0, F.memLp_of_le_V' n hm h0 fun x => ?_, ?_⟩
  · rw [Finset.sum_apply]; exact (C.sum_Y_le_U n x).trans (F.U_le_V' n x)
  · intro hz
    apply (hY ⟨0, hq⟩).2.2.2
    filter_upwards [hz] with x hx
    have hx' : ∑ i, C.Y n i x = 0 := by rw [← Finset.sum_apply]; exact hx
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => C.Y_nonneg n i x).1 hx' ⟨0, hq⟩
      (Finset.mem_univ _)
    simpa using this

/-- Continuity of the top blocks in `t = log u` on the window (operator norm), from their
smoothness (`topBlock_strip` with `eventually_baseHyp`). -/
theorem topBlock_continuousAt : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t,
    Real.exp t ∈ shallowWindow (T.γ n) (F.h n) → ∀ i k, ContinuousAt (C.topBlock n i k) t := by
  obtain ⟨C₀, K, -, -, h⟩ := C.eventually_baseHyp
  filter_upwards [topBlock_strip C h] with n hn t ht i k
  exact (hn t ht i k).1.continuousAt

/-- **`root_cross` for the top node**, given the continuity of the top blocks in `t = log u`
(from their smoothness on the window). -/
theorem root_cross_top
    (hcont : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) →
      ∀ i k, ContinuousAt (C.topBlock n i k) t) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (Finset.univ : Finset (Fin F.q)).card →
      eig (blockOp (fun i i' => C.topBlock n i i'
        (Real.log (C.coupledRoot n Finset.univ k))) Finset.univ) k = 1 := by
  filter_upwards [C.bg_levels, C.sumY_admissible, hcont, bg_kernel_bounds C] with n hlev hY hc hker
    k hk1 hkq
  rw [Finset.card_univ, Fintype.card_fin] at hkq
  have hγ := T.γ_pos n
  set p := C.coupledRoot n Finset.univ k with hpdef
  have hmem := C.coupledRoot_mem n hk1 hkq
  have hp : 0 < p := (F.h_pos_tc n).trans_le hmem.1
  obtain ⟨hhigh, hlow⟩ := hlev p hmem.1 hmem.2
  have hWY : Admissible (T.γ n) (C.bg n + ∑ i, C.Y n i) :=
    Admissible.add_left ⟨C.bg_measurable n, C.bg_nonneg n, C.bg_memLp n⟩ hY
  have hkSq : kSq (C.bg n + ∑ i, C.Y n i) (F.m + k) = ENNReal.ofReal (p ^ 2) :=
    kSq_eq_ofReal_of_momentum hγ hWY (by omega) hp.le rfl
  -- the block data at a momentum `u` of the window
  have hdisj : ∀ x (i i' : Fin F.q), i ≠ i' → C.Y n i x = 0 ∨ C.Y n i' x = 0 := by
    intro x i i' hii'
    by_contra h
    push Not at h
    have h1 := h.1; have h2 := h.2
    rw [C.Y_eq] at h1 h2
    have hx1 := Set.mem_of_indicator_ne_zero h1
    have hx2 := Set.mem_of_indicator_ne_zero h2
    exact Set.disjoint_left.1 (C.disjoint n hii') hx1.1 hx2.1
  have hBT : ∀ u, 0 < u → u ∈ shallowWindow (T.γ n) (F.h n) → ∀ k', 1 ≤ k' →
      (0 < eig (bsBg (C.bg n) (∑ i, C.Y n i) u) k' ∨
        0 < eig (blockOp (fun i i' => C.topBlock n i i' (Real.log u)) Finset.univ) k') →
      eig (blockOp (fun i i' => C.topBlock n i i' (Real.log u)) Finset.univ) k' =
        eig (bsBg (C.bg n) (∑ i, C.Y n i) u) k' := by
    intro u hu hw k' hk' hpos
    have hne := (hker u hw).1
    have hbk : ∀ i i', IsBoundedKernel volume
        (BlockTransfer.blkKer (C.Y n) (resolventKernel (C.bg n) u) i i') := fun i i' => by
      have := C.isBoundedKernel_topBlock n i i' (Real.log u) (by rwa [Real.exp_log hu])
      rw [Real.exp_log hu] at this
      exact this
    have eA : (fun i i' => C.topBlock n i i' (Real.log u)) =
        fun i i' => kernelOp volume (BlockTransfer.blkKer (C.Y n) (resolventKernel (C.bg n) u) i i') := by
      funext i i'
      simp only [ShallowCells.topBlock, Real.exp_log hu]; rfl
    have eB : bsBg (C.bg n) (∑ i, C.Y n i) u =
        kernelOp volume (BlockTransfer.sumKer (C.Y n) (resolventKernel (C.bg n) u)) := by
      simp only [bsBg, Finset.sum_apply]; rfl
    rw [eA, eB] at hpos ⊢
    exact BlockTransfer.eig_blockOp_eq (fun i => C.Y_measurable n i) hdisj hbk hk' hpos
  have hwin := F.mem_shallowWindow_of n hmem.1 hmem.2
  have hle := eig_bsBg_le_one_k hγ (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
    (C.bg_nonneg n) hY hp hk1 hkSq.le hhigh hlow ?_
  · have hge := one_le_eig_bsBg_k hγ (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
      (C.bg_nonneg n) hY hp hk1 hkSq.ge hhigh hlow
    rw [hBT p hp hwin k hk1 (Or.inl (by linarith))]
    exact le_antisymm hle hge
  · -- right continuity of the `k`-th value, through the block operator
    intro hgt ε hε
    set t₀ := Real.log p
    set B : ℝ → SiteSpace F.q →L[ℝ] SiteSpace F.q :=
      fun t => blockOp (fun i i' => C.topBlock n i i' t) Finset.univ with hBdef
    have hpw : Real.exp t₀ ∈ shallowWindow (T.γ n) (F.h n) := by rwa [Real.exp_log hp]
    have hBc : ContinuousAt B t₀ := by
      have hterm : ∀ i i', ContinuousAt (fun t =>
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin F.q => L2)).symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.single ℝ (fun _ : Fin F.q => L2) i ∘L C.topBlock n i i' t ∘L
              PiLp.proj 2 (fun _ => L2) i') t₀ := fun i i' =>
        continuousAt_const.clm_comp (continuousAt_const.clm_comp
          ((hc t₀ hpw i i').clm_comp continuousAt_const))
      have := tendsto_finsetSum (Finset.univ : Finset (Fin F.q)) fun i _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin F.q)) fun i' _ => hterm i i'
      exact this
    set e₀ := eig (B t₀) k
    have he₀ : e₀ = eig (bsBg (C.bg n) (∑ i, C.Y n i) p) k := by
      simp only [e₀, B, t₀]
      exact hBT p hp hwin k hk1 (Or.inl (by linarith))
    set ε' := min ε ((e₀ - 1) / 2)
    have hε' : 0 < ε' := lt_min hε (by rw [he₀]; linarith)
    obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.1 hBc ε' hε'
    set s := min (δ / 2) (Real.log 2 / 2)
    have hs : 0 < s := lt_min (by positivity) (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity)
    have hslog : s < Real.log 2 := by
      have := Real.log_pos (by norm_num : (1:ℝ) < 2)
      have : s ≤ Real.log 2 / 2 := min_le_right _ _
      linarith
    set t := t₀ + s
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, show t - t₀ = s by simp [t], abs_of_pos hs]
      have : s ≤ δ / 2 := min_le_left _ _
      linarith
    have hBt := hδB hdist
    rw [dist_eq_norm] at hBt
    -- Weyl
    have hW := abs_eig_add_sub_le (B t₀) (B t - B t₀) k
    rw [add_sub_cancel] at hW
    have hek : e₀ - ε' ≤ eig (B t) k := by
      have := (abs_le.1 (hW.trans hBt.le)).1; linarith
    set u := Real.exp t
    have hu : u = p * Real.exp s := by
      simp only [u, t, t₀, Real.exp_add, Real.exp_log hp]
    have hu1 : p < u := by
      rw [hu]; have := Real.one_lt_exp_iff.2 hs; nlinarith
    have hu2 : u < 2 * p := by
      rw [hu]
      have : Real.exp s < 2 := by
        rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]; exact Real.exp_lt_exp.2 hslog
      nlinarith
    have huw : u ∈ shallowWindow (T.γ n) (F.h n) := by
      refine ⟨hwin.1.trans hu1.le, ?_⟩
      have h1 := hmem.2
      have hh := F.h_pos_tc n
      have hh1 : F.h n ≤ 1 := hmem.1.trans hmem.2
      have : 1 ≤ (F.h n)⁻¹ := one_le_inv₀ hh |>.2 hh1
      have e2 : 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (by positivity)
      nlinarith
    have hupos : 0 < u := Real.exp_pos t
    refine ⟨u, hu1, hu2, ?_⟩
    have hε'1 : ε' ≤ ε := min_le_left _ _
    have hε'2 : ε' ≤ (e₀ - 1) / 2 := min_le_right _ _
    have hBu : eig (B t) k = eig (bsBg (C.bg n) (∑ i, C.Y n i) u) k := by
      have := hBT u hupos huw k hk1 (Or.inr (by
        simp only [B, u, Real.log_exp] at hek ⊢; rw [he₀] at hε'2 hek; linarith))
      simp only [B, u, Real.log_exp] at this ⊢
      exact this
    rw [← hBu, ← he₀]
    linarith

end ShallowCells


end LTFixedRank
