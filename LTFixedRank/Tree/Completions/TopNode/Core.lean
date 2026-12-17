import LTFixedRank.Tree.Completions.TopBlocks
import LTFixedRank.Tree.Completions.TopNode.StrictAnti
import LTFixedRank.Tree.Completions.TopCrossing
import LTFixedRank.Tree.Completions.TopNode.Strip
import LTFixedRank.Tree.Completions.TopNode.DiagDeriv
import LTFixedRank.Shallow.Blocks.BaseHyp
import LTFixedRank.Tree.Completions.NodeDefs

/-!
# The core of the top node

Paper, Section 6.1, at the top of the tree: the core hypotheses `topNodeCore` (everything except
the separate roots) for the blocks `A_{ik}(t) = √Y_i R^𝒲_{e^t} √Y_k`, and the core node `topCore`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-! ### The top node -/

namespace ShallowCells

variable (C)

theorem bg_add_sum_Y (n : ℕ) : C.bg n + ∑ i, C.Y n i = F.V' n := by
  funext x
  simp only [ShallowCells.bg, FinalStage.W, FinalStage.U, FinalStage.W₀, FinalStage.U₀,
    Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  by_cases hx : x ∈ F.Ω n
  · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    ring
  · simp [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_notMem hx]
    ring

omit C in
theorem _root_.LTFixedRank.FinalStage.momentum_V' (F : FinalStage T) (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    momentum (F.V' n) i = T.k n i / T.k n (F.m + 1) := by
  have hs : 0 ≤ T.k n (F.m + 1) := Real.sqrt_nonneg _
  rcases hs.lt_or_eq with hs | hs
  · have e : F.V' n = dilate (T.k n (F.m + 1))⁻¹ (T.V n) := by
      rw [F.V'_eq n]; funext x; simp [rescale, dilate]
    rw [e, momentum, kSq_dilate (inv_pos.2 hs), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), div_eq_inv_mul]
    rfl
  · have e : F.V' n = 0 := by
      rw [F.V'_eq n]; funext x; simp [rescale, ← hs]
    rw [e, ← hs, div_zero, momentum, kSq_eq_zero_of_ae_zero (by rfl) hi]
    simp

omit C F in
theorem _root_.LTFixedRank.OptSeq.k_pos_of_le_aux (T : OptSeq j) (n : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) : 0 < T.k n i := by
  have hfin : kSq (T.V n) i ≠ ⊤ := kSq_ne_top (T.γ_pos n) (T.opt n).admissible hi
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos
    ((T.opt n).top_pos.trans_le (kSq_antitone _ hij)).ne' hfin)

omit C F in
theorem _root_.LTFixedRank.OptSeq.k_le_of_le_aux (T : OptSeq j) (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i)
    (hii' : i ≤ i') : T.k n i' ≤ T.k n i := by
  have hfin : kSq (T.V n) i ≠ ⊤ := kSq_ne_top (T.γ_pos n) (T.opt n).admissible hi
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (kSq_antitone _ hii'))

theorem coupledRoot_univ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    C.coupledRoot n Finset.univ k = T.k n (F.m + k) / T.k n (F.m + 1) := by
  show momentum (C.bg n + ∑ i ∈ Finset.univ, C.Y n i) (F.m + k) = _
  rw [C.bg_add_sum_Y n, F.momentum_V' n (by omega)]

omit C in
theorem _root_.LTFixedRank.FinalStage.h_pos_aux (F : FinalStage T) (n : ℕ) : 0 < F.h n := by
  have hj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  exact div_pos (T.k_pos_of_le_aux n (by omega) le_rfl) (T.k_pos_of_le_aux n (by omega) hj)

theorem topLo_eq (n : ℕ) : C.topLo n =
    2 * Real.log (F.h n) - T.γ n ^ (-(1 / 2 : ℝ)) - Real.log 2 + 1 := by
  have hh := F.h_pos_aux n
  simp only [ShallowCells.topLo]
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast; ring

theorem topHi_eq (n : ℕ) : C.topHi n =
    Real.log 2 - Real.log (F.h n) + T.γ n ^ (-(1 / 2 : ℝ)) - 1 := by
  have hh := F.h_pos_aux n
  simp only [ShallowCells.topHi]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_inv, Real.log_exp]
  ring

theorem _root_.LTFixedRank.IsO1.const_mul' {x : ℕ → ℝ} (h : IsO1 x) (c : ℝ) :
    IsO1 fun n => c * x n := by
  have := h.const_mul c
  rw [mul_zero] at this
  exact this

omit C in
/-- `γ log(1/h) → 0` (no strict power gap inside the shallow group). -/
theorem _root_.LTFixedRank.FinalStage.isO1_gamma_log_h (F : FinalStage T) :
    IsO1 fun n => T.γ n * |Real.log (F.h n)| := by
  have h1 : Tendsto (fun n => Real.log ((T.k n j / T.k n (F.m + 1)) ^ Exps.r (T.γ n)))
      (𝔘 : Filter ℕ) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp F.shallow_flat
    rw [Real.log_one] at this
    exact this
  have e : ∀ n, Real.log ((T.k n j / T.k n (F.m + 1)) ^ Exps.r (T.γ n)) =
      2 * (T.γ n * Real.log (F.h n)) := fun n => by
    change Real.log (F.h n ^ Exps.r (T.γ n)) = _
    rw [Real.log_rpow (F.h_pos_aux n), Exps.r]; ring
  have h2 : Tendsto (fun n => T.γ n * Real.log (F.h n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := h1.const_mul (1 / 2)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [e n]; ring
  have h3 := h2.abs
  rw [abs_zero] at h3
  refine h3.congr fun n => ?_
  rw [abs_mul, abs_of_pos (T.γ_pos n)]

omit C in
theorem _root_.LTFixedRank.OptSeq.isO1_gamma_mul_rpow (T : OptSeq j) :
    IsO1 fun n => T.γ n * T.γ n ^ (-(1 / 2 : ℝ)) := by
  have e : (fun n => T.γ n * T.γ n ^ (-(1 / 2 : ℝ))) = fun n => T.γ n ^ (1 / 2 : ℝ) := by
    funext n
    have := T.γ_pos n
    rw [← Real.rpow_one_add' this.le (by norm_num)]; norm_num
  rw [e]
  have h := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp
    T.γ_lim
  rw [Real.zero_rpow (by norm_num)] at h
  exact h

omit C in
theorem _root_.LTFixedRank.OptSeq.eventually_le_rpow (T : OptSeq j) (a : ℝ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), a ≤ T.γ n ^ (-(1 / 2 : ℝ)) := by
  have h0 : Tendsto T.γ (𝔘 : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨T.γ_lim, Eventually.of_forall T.γ_pos⟩
  exact ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1 / 2 : ℝ)) < 0)).comp h0)
    |>.eventually_ge_atTop a

theorem isO1_of_le {f g : ℕ → ℝ} (hg : IsO1 g) (h : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ f n ∧ f n ≤ g n) :
    IsO1 f :=
  squeeze_zero' (h.mono fun _ hn => hn.1) (h.mono fun _ hn => hn.2) hg

theorem besselK0_le_log_three {z : ℝ} (hz : 0 < z) :
    besselK0 z ≤ Real.log 3 + max 0 (Real.log (1 / z)) := by
  refine (besselK0_le_log hz).trans ?_
  rcases le_total 1 z with h1 | h1
  · have : 1 + 2 / z ≤ 3 := by
      have : 2 / z ≤ 2 := by rw [div_le_iff₀ hz]; linarith
      linarith
    have := Real.log_le_log (by positivity) this
    linarith [le_max_left 0 (Real.log (1 / z))]
  · have : 1 + 2 / z ≤ 3 * (1 / z) := by
      rw [div_eq_mul_one_div 2 z]
      have : 1 ≤ 1 / z := by rw [le_div_iff₀ hz]; linarith
      nlinarith
    have := Real.log_le_log (by positivity) this
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith [le_max_right 0 (Real.log (1 / z))]

/-- The logarithmic form of the seed separation: `γ log₊(1/(h D_ik)) → 0`. -/
theorem isO1_sep_log {i k : Fin F.q} (hik : i ≠ k) :
    IsO1 fun n => T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖))) := by
  rw [isO1_iff]
  intro ε hε
  filter_upwards [C.sep i k hik (ε / 2) (by positivity)] with n hn
  have hγ := T.γ_pos n
  have hpos : 0 < F.h n * ‖C.x n i - C.x n k‖ := (Real.exp_pos _).trans_le hn
  have hlog : Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖)) ≤ ε / 2 / T.γ n := by
    rw [one_div, Real.log_inv, neg_le]
    have := Real.log_le_log (Real.exp_pos _) hn
    rwa [Real.log_exp] at this
  have hm : max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖))) ≤ ε / 2 / T.γ n :=
    max_le (by positivity) hlog
  rw [abs_of_nonneg (mul_nonneg hγ.le (le_max_left _ _))]
  calc T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖)))
      ≤ T.γ n * (ε / 2 / T.γ n) := mul_le_mul_of_nonneg_left hm hγ.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The root interval `[h, 1]` sits inside the top window with a unit margin on both sides. -/
theorem log_mem_topWindow : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x : ℝ, F.h n ≤ x → x ≤ 1 →
    C.topLo n + 1 ≤ Real.log x ∧ Real.log x ≤ C.topHi n - 1 := by
  filter_upwards [(tendsto_order.1 T.γ_lim).2 (1 / 4) (by norm_num)] with n hγ1 x hx1 hx2
  have hγ := T.γ_pos n
  have hj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hh : 0 < F.h n := div_pos (T.k_pos_of_le_aux n (by omega) le_rfl)
    (T.k_pos_of_le_aux n (by omega) hj)
  have hh1 : F.h n ≤ 1 := F.h_le_one_of_sqrt n
  set s := T.γ n ^ (-(1 / 2 : ℝ))
  have hs : 2 ≤ s := by
    have e : s = (Real.sqrt (T.γ n))⁻¹ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hγ.le]
    have hq : Real.sqrt (T.γ n) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hγ1.le
    have hq0 : 0 < Real.sqrt (T.γ n) := Real.sqrt_pos.2 hγ
    rw [e, le_inv_comm₀ (by norm_num) hq0]; linarith
  have hlh : Real.log (F.h n) ≤ 0 := Real.log_nonpos hh.le hh1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx1 : Real.log (F.h n) ≤ Real.log x := Real.log_le_log hh hx1
  have hlx2 : Real.log x ≤ 0 := Real.log_nonpos (hh.le.trans hx1) hx2
  have elo : C.topLo n = 2 * Real.log (F.h n) - s - Real.log 2 + 1 := by
    simp only [ShallowCells.topLo]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast; ring
  have ehi : C.topHi n = Real.log 2 - Real.log (F.h n) + s - 1 := by
    simp only [ShallowCells.topHi]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_inv, Real.log_exp]
    ring
  rw [elo, ehi]
  constructor <;> linarith

/-- The core hypotheses of the top node: blocks of the shallow cells against `𝒲` on the shallow window
`[log(h² e^{-γ^{-1/2}}/2), log(2 h⁻¹ e^{γ^{-1/2}})]` in `t = log u`. -/
def topNodeCore : NodeHypCore C Finset.univ (fun n k => C.coupledRoot n Finset.univ k) where
  A := C.topBlock
  w := C.topW
  μ := C.topMass
  P := C.topP
  lo := C.topLo
  hi := C.topHi
  nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, F.one_le_q⟩⟩
  norm_w := C.topW_norm
  P_idem := C.topP_idem
  P_adj := C.topP_adj
  A_proj := C.topBlock_proj
  w_proj := C.topW_proj
  mass := C.top_mass
  symm := C.topBlock_symm
  compact := C.topBlock_compact
  smooth := C.topNode_smooth
  window := by
    filter_upwards [C.log_mem_topWindow, T.eventually_le_rpow 2] with n hw hs
    have hh := F.h_pos_aux n
    have hq : F.m + F.q = j := F.m_add_q
    have hr1 : C.coupledRoot n Finset.univ 1 = 1 := by
      rw [C.coupledRoot_univ n le_rfl, div_self (T.k_pos_of_le_aux n (by omega)
        (by have := F.one_le_q; omega)).ne']
    have hrq : C.coupledRoot n Finset.univ (Finset.univ : Finset (Fin F.q)).card = F.h n := by
      rw [Finset.card_univ, Fintype.card_fin, C.coupledRoot_univ n F.one_le_q, hq]; rfl
    rw [hr1, hrq, Real.log_one]
    have h1 := (hw (F.h n) le_rfl (F.h_le_one_of_sqrt n)).1
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨by linarith, ?_⟩
    rw [C.topHi_eq n]
    linarith
  small_window := by
    have hb := ((F.isO1_gamma_log_h.const_mul' 3).add (T.isO1_gamma_mul_rpow.const_mul' 2)).add
      ((show IsO1 T.γ from T.γ_lim).const_mul' (2 * Real.log 2 + 2))
    refine isO1_of_le hb (Eventually.of_forall fun n => ?_)
    have hγ := T.γ_pos n
    have hs : 0 ≤ T.γ n ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hγ.le _
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨by positivity, ?_⟩
    rw [C.topLo_eq n, C.topHi_eq n]
    have hl1 := le_abs_self (Real.log (F.h n))
    have hl2 := neg_abs_le (Real.log (F.h n))
    have ha : |2 * Real.log (F.h n) - T.γ n ^ (-(1 / 2 : ℝ)) - Real.log 2 + 1| ≤
        2 * |Real.log (F.h n)| + T.γ n ^ (-(1 / 2 : ℝ)) + Real.log 2 + 1 := by
      rw [abs_le]; constructor <;> linarith
    have hb' : |Real.log 2 - Real.log (F.h n) + T.γ n ^ (-(1 / 2 : ℝ)) - 1| ≤
        Real.log 2 + |Real.log (F.h n)| + T.γ n ^ (-(1 / 2 : ℝ)) + 1 := by
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left (add_le_add ha hb') hγ.le
    simp only [Pi.add_apply]
    nlinarith
  root_pos := Eventually.of_forall fun n k hk hkq => by
    have hq : F.m + k ≤ j := by have := F.m_add_q; simp at hkq; omega
    rw [C.coupledRoot_univ n hk]
    exact div_pos (T.k_pos_of_le_aux n (by omega) hq) (T.k_pos_of_le_aux n (by omega) (by omega))
  root_anti := Eventually.of_forall fun n k hk _ => by
    rw [C.coupledRoot_univ n (by omega), C.coupledRoot_univ n hk]
    exact div_le_div_of_nonneg_right (T.k_le_of_le_aux n (by omega) (by omega)) (Real.sqrt_nonneg _)
  root_cross := C.root_cross_top C.topBlock_continuousAt
  strict_anti := C.topBlock_strict_anti _ fun n i _ hne hy => ae_zero_of_starProjection_eq
    (C.Y_meas n i) (by rwa [ShallowCells.topP, if_neg hne] at hy)
  pos_ne n i _ k _ hik := C.x_ne' n hik
  sep_far := by
    intro ε hε
    have hall : ∀ i k : Fin F.q, i ≠ k → ∀ᶠ n in (𝔘 : Filter ℕ),
        T.γ n * besselK0 (Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖) ≤ ε := by
      intro i k hik
      have hb := (((C.isO1_sep_log hik).add (F.isO1_gamma_log_h.const_mul' 2)).add
        T.isO1_gamma_mul_rpow).add ((show IsO1 T.γ from T.γ_lim).const_mul'
          (Real.log 3 + Real.log 2))
      filter_upwards [(isO1_iff.1 hb) ε hε] with n hn
      have hγ := T.γ_pos n
      have hh := F.h_pos_aux n
      have hD : 0 < ‖C.x n i - C.x n k‖ := norm_pos_iff.2 (sub_ne_zero.2 (C.x_ne' n hik))
      set s := T.γ n ^ (-(1 / 2 : ℝ))
      have hz : Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖ =
          F.h n ^ 2 * Real.exp (-s) / 2 * Real.exp 1 * ‖C.x n i - C.x n k‖ := by
        rw [ShallowCells.topLo, Real.exp_add, Real.exp_log (by positivity)]
      have hzpos : 0 < Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖ := by positivity
      have hK := besselK0_le_log_three hzpos
      have hlog : Real.log (1 / (Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖)) =
          Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖)) - Real.log (F.h n) + (s - 1) +
            Real.log 2 := by
        rw [hz]
        have e : 1 / (F.h n ^ 2 * Real.exp (-s) / 2 * Real.exp 1 * ‖C.x n i - C.x n k‖) =
            (1 / (F.h n * ‖C.x n i - C.x n k‖)) * (F.h n)⁻¹ * Real.exp (s - 1) * 2 := by
          rw [Real.exp_neg, Real.exp_sub]; field_simp
        rw [e, Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_inv,
          Real.log_exp]
        ring
      have hmax : max 0 (Real.log (1 / (Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖))) ≤
          max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖))) + 2 * |Real.log (F.h n)| + s +
            Real.log 2 := by
        have hs0 : 0 ≤ s := Real.rpow_nonneg hγ.le _
        have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [hlog]
        refine max_le (by positivity) ?_
        have := le_max_right 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖)))
        have := neg_abs_le (Real.log (F.h n))
        linarith [abs_nonneg (Real.log (F.h n))]
      have hbd : T.γ n * besselK0 (Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖) ≤
          T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖))) +
            2 * (T.γ n * |Real.log (F.h n)|) + T.γ n * s + (Real.log 3 + Real.log 2) * T.γ n := by
        have hK' : besselK0 (Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖) ≤ Real.log 3 +
            (max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖))) + 2 * |Real.log (F.h n)| + s +
              Real.log 2) := by linarith
        have := mul_le_mul_of_nonneg_left hK' hγ.le
        nlinarith
      simp only [Pi.add_apply] at hn
      have := le_abs_self (T.γ n * max 0 (Real.log (1 / (F.h n * ‖C.x n i - C.x n k‖))) +
        2 * (T.γ n * |Real.log (F.h n)|) + T.γ n * s + (Real.log 3 + Real.log 2) * T.γ n)
      linarith
    have hev : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k : Fin F.q, i ≠ k →
        T.γ n * besselK0 (Real.exp (C.topLo n) * ‖C.x n i - C.x n k‖) ≤ ε := by
      have : ∀ p : Fin F.q × Fin F.q, ∀ᶠ n in (𝔘 : Filter ℕ), p.1 ≠ p.2 →
          T.γ n * besselK0 (Real.exp (C.topLo n) * ‖C.x n p.1 - C.x n p.2‖) ≤ ε := by
        intro p
        by_cases hp : p.1 = p.2
        · exact Eventually.of_forall fun _ h => absurd hp h
        · exact (hall p.1 p.2 hp).mono fun _ h _ => h
      filter_upwards [eventually_all.2 this] with n hn i k hik using hn (i, k) hik
    filter_upwards [hev] with n hn i _ k _ hik using hn i k hik
  neutral := C.topBlock_neutral
  mixed := C.topBlock_mixed
  diag_deriv := C.topNode_diag_deriv C.eventually_baseHyp.choose_spec.choose_spec.2.2
  bounds := C.topNode_bounds
  strip := C.topNode_strip

/-- The core node of the top of the tree. -/
def topCore : CoreNode C where
  sites := Finset.univ
  root n k := C.coupledRoot n Finset.univ k
  hyp := C.topNodeCore

end ShallowCells

end LTFixedRank
