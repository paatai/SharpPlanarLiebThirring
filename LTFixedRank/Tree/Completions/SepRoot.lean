import LTFixedRank.Tree.Completions.TopNode.Core
import LTFixedRank.Tree.Completions.Core.Endpoints

/-!
# The separate roots of the top node

Paper, Section 6.1. `sepRoot_mem`: every separate root lies in the root interval `[h, 1]` of the
top node. Consequences: `sep_cross_top` (the diagonal block crosses `1` at `log b_i`) and
`(tinybudget)`: `Q_top = Σ_i b_i^r - Σ_k a_k^r ≤ C r e^{-b/γ} / h²` (`tiny_budget`; removing `Z₀`
from each one-cell operator moves its root by at most `‖Z₀‖_∞` in squared momentum,
`oneCell_root`, and the moved roots are admissible test momenta of the disjoint price
`(physicalbudget)`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- A crossing of the top eigenvalue of `√Y R_p^W √Y` at or above `1` puts the `(m+1)`-st level of
`W + Y` at or above `p²`, when `W` has exactly `m` levels above `p²` (all of them `≥ 4p²`). -/
theorem le_kSq_of_one_le_eig {γ : ℝ} (hγ : 0 < γ) {W Y : Plane → ℝ} {m : ℕ} {p : ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hp : 0 < p)
    (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W j)
    (heig : 1 ≤ eig (bsBg W Y p) 1) : ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) (m + 1) := by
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
  have hS2 : (m : ℕ∞) ≤ {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j}.encard := by
    have hsub : ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      exact ⟨hj.1, hlowlev j hj.1 hj.2⟩
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hc : (1 : ℕ∞) ≤ count (bsBg W Y p) 1 := by
    unfold count
    have : ({1} : Set ℕ) ⊆ {j : ℕ | 1 ≤ j ∧ 1 ≤ eig (bsBg W Y p) j} := by
      intro j hj; rw [Set.mem_singleton_iff] at hj; subst hj; exact ⟨le_rfl, heig⟩
    simpa using Set.encard_le_encard this
  by_contra hcon
  push Not at hcon
  have hsub : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j} ⊆
      ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
    rintro j ⟨hj1, hj⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨hj1, ?_⟩
    by_contra hjm
    exact absurd ((kSq_antitone _ (show m + 1 ≤ j by omega)).trans_lt hcon) (not_lt.2 hj)
  have h1 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel, hin] at h1
  have h2 := add_le_add hS2 hc
  have := h2.trans h1
  norm_cast at this
  omega

/-- The diagonal completion is nonpositive only if the top eigenvalue of the diagonal block is at
least one: `⟨ζ, (1 - A)ζ⟩ ≤ 0` with `⟨w, ζ⟩ = 1`. -/
theorem one_le_eig_of_inner_compVec_nonpos {w : L2} (hw : ‖w‖ = 1) {B : L2 →L[ℝ] L2}
    (h : ⟪compVec w B, compVec w B - B (compVec w B)⟫_ℝ ≤ 0) : 1 ≤ eig B 1 := by
  have hz : compVec w B ≠ 0 := by
    intro h0
    have hc : ⟪w, compVec w B⟫_ℝ = 1 := by
      by_cases hD : IsUnit (neutralOp w B)
      · exact inner_w_compVec hw hD
      · rw [compVec, Ring.inverse_non_unit _ hD]
        simp [real_inner_self_eq_norm_sq, hw]
    rw [h0, inner_zero_right] at hc
    exact zero_ne_one hc
  refine le_trans ?_ (rayleigh_le_eig_one B hz)
  refine le_rayleigh_of_le_inner hz ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at h
  linarith

/-- **Endpoint bounds** (paper §6.1): every separate root lies in the root interval
`[K_*, H] = [h, 1]` of the top node. The upper bound is min–max monotonicity
(`bg + Y_i ≤ V'`); the lower bound is the bottom endpoint of the top core (`f_i(log h) ≤ 0`,
`CoreNode.compF_bottom_nonpos`), hence `eig (A_ii(log h)) 1 ≥ 1` and a level above `h²`. -/
theorem sepRoot_mem (C : ShallowCells F) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    F.h n ≤ C.sepRoot n i ∧ C.sepRoot n i ≤ 1 := by
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < C.topMass n i := by
    rw [eventually_all]
    intro i
    filter_upwards [isO1_iff.1 (C.top_mass i (Finset.mem_univ _)) 1 one_pos] with n hn
    have hγ := T.γ_pos n
    by_contra h0
    push Not at h0
    have : C.topMass n i / (4 * Real.pi * T.γ n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    have := abs_lt.1 hn
    linarith
  filter_upwards [C.topCore.compF_bottom_nonpos, C.bg_levels, C.eventually_Y_admissible, hmass]
    with n hbot hlev hY hm i
  have hγ := T.γ_pos n
  have hh := F.h_pos_tc n
  have hq : F.m + F.q = j := F.m_add_q
  have hrq : C.topCore.root n C.topCore.sites.card = F.h n := by
    show C.coupledRoot n Finset.univ (Finset.univ : Finset (Fin F.q)).card = F.h n
    rw [Finset.card_univ, Fintype.card_fin, C.coupledRoot_univ n F.one_le_q, hq]; rfl
  have hf := hbot i (Finset.mem_univ i)
  rw [hrq] at hf
  -- the diagonal completion at `log h` is nonpositive, so the diagonal block reaches `1`
  have hinner : ⟪compVec (C.topW n i) (C.topBlock n i i (Real.log (F.h n))),
      compVec (C.topW n i) (C.topBlock n i i (Real.log (F.h n))) -
        C.topBlock n i i (Real.log (F.h n))
          (compVec (C.topW n i) (C.topBlock n i i (Real.log (F.h n))))⟫_ℝ ≤ 0 := by
    have hmw : 0 < chargeWeight (C.topMass n) i i := by
      unfold chargeWeight
      exact div_pos (Real.sqrt_pos.2 (mul_pos (hm i) (hm i))) (by positivity)
    have hf' : (chargeWeight (C.topMass n) i i)⁻¹ *
        ⟪compVec (C.topW n i) (C.topBlock n i i (Real.log (F.h n))),
          compVec (C.topW n i) (C.topBlock n i i (Real.log (F.h n))) -
            C.topBlock n i i (Real.log (F.h n))
              (compVec (C.topW n i) (C.topBlock n i i (Real.log (F.h n))))⟫_ℝ ≤ 0 := hf
    by_contra hpos
    push Not at hpos
    exact absurd hf' (not_le.2 (mul_pos (inv_pos.2 hmw) hpos))
  have heig := one_le_eig_of_inner_compVec_nonpos (C.topW_norm n i) hinner
  have e : C.topBlock n i i (Real.log (F.h n)) = bsBg (C.bg n) (C.Y n i) (F.h n) := by
    simp only [ShallowCells.topBlock, bsBg, Real.exp_log hh]
  rw [e] at heig
  obtain ⟨hhigh, hlow⟩ := hlev (F.h n) le_rfl (F.h_le_one_of_sqrt n)
  have hk := le_kSq_of_one_le_eig hγ (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
    (C.bg_nonneg n) (hY i) hh hhigh hlow heig
  have hBS : BSData (T.γ n) (C.bg n) := ⟨C.bg_measurable n, C.bg_nonneg n, C.bg_memLp n⟩
  have hWY : Admissible (T.γ n) (C.bg n + C.Y n i) := Admissible.add_left hBS (hY i)
  have hfin := kSq_ne_top hγ hWY (j := F.m + 1) (by omega)
  -- the upper bound by min–max monotonicity
  have hle1 : kSq (C.bg n + C.Y n i) (F.m + 1) ≤ 1 := by
    rw [← F.kSq_V'_unit n]
    refine kSq_mono_of_le hγ hWY.1 (F.V'_measurable n)
      (potentialNorm_abs_ne_top hγ hWY.2.1 hWY.2.2.1)
      (potentialNorm_abs_ne_top hγ (F.V'_nonneg n) (F.V'_memLp n)) (fun x => ?_) _
    rw [← C.bg_add_sum_Y n]
    simp only [Pi.add_apply, Finset.sum_apply]
    have : C.Y n i x ≤ ∑ k, C.Y n k x :=
      Finset.single_le_sum (fun k _ => C.Y_nonneg n k x) (Finset.mem_univ i)
    linarith
  unfold ShallowCells.sepRoot momentum
  constructor
  · rw [Real.le_sqrt hh.le ENNReal.toReal_nonneg]
    have := ENNReal.toReal_mono hfin hk
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  · rw [Real.sqrt_le_one]
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    simpa using this

theorem tiny_budget (C : ShallowCells F) : ∃ K b : ℝ, 0 < b ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∑ i, C.sepRoot n i ^ Exps.r (T.γ n) - ∑ i, F.a n i ^ Exps.r (T.γ n) ≤
      K * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 := by
  obtain ⟨b₀, b₀', hb₀, hb₀', hres⟩ := C.residual_ae
  obtain ⟨⟨c₁, -, hsmall⟩, -⟩ := ShallowCells.absorbed_screen_ae F
  refine ⟨F.q, b₀, hb₀, ?_⟩
  have hγ1 := (tendsto_order.1 T.γ_lim).2 1 one_pos
  filter_upwards [hres, hsmall, F.background, sepRoot_mem C, physical_budget F,
    C.eventually_Y_admissible, F.eventually_two_exp_le_h_sq hb₀, hγ1] with n hres hsmall hbg
    hroot hphys hY hh hγ1
  set δ := Real.exp (-(b₀ / T.γ n))
  have hγ0 := T.γ_pos n
  have key : ∀ i, ∃ p, p ∈ shallowWindow (T.γ n) (F.h n) ∧
      1 ≤ eig (bsBg (F.W n) (C.Y n i) p) 1 ∧
      C.sepRoot n i ^ Exps.r (T.γ n) ≤ p ^ Exps.r (T.γ n) + Exps.r (T.γ n) * δ / F.h n ^ 2 := by
    intro i
    set Z₀' : Plane → ℝ := fun x => min ((F.U n - ∑ i, C.Y n i) x) δ
    have hZ₀' : Z₀' =ᵐ[volume] (F.U n - ∑ i, C.Y n i) := by
      filter_upwards [hres.1] with x hx
      exact min_eq_left (by simpa using hx)
    have hk : momentum (F.W₀ n + F.Z n + Z₀' + C.Y n i) (F.m + 1) =
        momentum (F.W₀ n + F.Z n + (F.U n - ∑ i, C.Y n i) + C.Y n i) (F.m + 1) := by
      have hae : (F.W₀ n + F.Z n + Z₀' + C.Y n i) =ᵐ[volume]
          (F.W₀ n + F.Z n + (F.U n - ∑ i, C.Y n i) + C.Y n i) := by
        filter_upwards [hZ₀'] with x hx
        simp only [Pi.add_apply]
        rw [hx]
      unfold momentum
      rw [kSq_congr_ae hae]
    obtain ⟨h1, h2, h3⟩ := oneCell_root (c := c₁) (m := F.m) (W₀ := F.W₀ n) (Zb := F.Z n)
      (Y := C.Y n i) (Z₀ := Z₀') hγ0 hγ1.le (F.W₀_measurable n) (F.W₀_nonneg n)
      (F.Z_measurable n) (F.Z_nonneg n)
      (F.memLp_of_le_V' n ((F.W₀_measurable n).add (F.Z_measurable n))
        (fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) (F.W_le_V' n))
      ((F.W₀_integrable n).add (F.Z_integrable n hγ1.le)) (hY i)
      ((C.residual_measurable n).min measurable_const)
      (fun x => le_min (by simpa using C.residual_nonneg n x) (Real.exp_pos _).le)
      (fun x => min_le_right _ _) hh.1 (F.h_le_one_of_sqrt n) hh.2 (by rw [hk]; exact hroot i)
      hbg.1 (fun u hu hm => hbg.2 u hu hm) hsmall
    exact ⟨_, h1, h2, by rw [hk] at h3; exact h3⟩
  choose p hpw hpe hpb using key
  have hbudget := hphys (Fin F.q) (fun i => closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
    (C.Y n) p (fun i => isClosed_closedBall.measurableSet.inter (F.Ω_meas n))
    (fun i => Set.inter_subset_right)
    (fun i i' hii' => (C.disjoint n hii').mono Set.inter_subset_left Set.inter_subset_left)
    (C.Y_measurable n) (fun i x => ⟨C.Y_nonneg n i x, by rw [C.Y_eq n i]⟩) hpw hpe
  have hsum : ∑ i, C.sepRoot n i ^ Exps.r (T.γ n) ≤
      ∑ i, p i ^ Exps.r (T.γ n) + F.q * (Exps.r (T.γ n) * δ / F.h n ^ 2) := by
    calc _ ≤ ∑ i, (p i ^ Exps.r (T.γ n) + Exps.r (T.γ n) * δ / F.h n ^ 2) :=
          Finset.sum_le_sum fun i _ => hpb i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have e : (F.q : ℝ) * (Exps.r (T.γ n) * δ / F.h n ^ 2) =
      F.q * Exps.r (T.γ n) * δ / F.h n ^ 2 := by ring
  linarith

namespace ShallowCells

variable (C : ShallowCells F)

/-- **`sep_cross` for the top node.** -/
theorem sep_cross_top : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ (Finset.univ : Finset (Fin F.q)),
    eig (C.topBlock n i i (Real.log (C.sepRoot n i))) 1 = 1 := by
  filter_upwards [C.bg_levels, sepRoot_mem C, C.eventually_Y_admissible] with n hlev hmem hY i _
  have hγ := T.γ_pos n
  have hp : 0 < C.sepRoot n i := (F.h_pos_tc n).trans_le (hmem i).1
  obtain ⟨hhigh, hlow⟩ := hlev _ (hmem i).1 (hmem i).2
  have e : C.topBlock n i i (Real.log (C.sepRoot n i)) = bsBg (C.bg n) (C.Y n i) (C.sepRoot n i) := by
    simp only [ShallowCells.topBlock, bsBg, Real.exp_log hp]
  rw [e]
  exact eig_bsBg_one_eq_one hγ (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
    (C.bg_nonneg n) (hY i) hp rfl hhigh hlow

end ShallowCells

end LTFixedRank
