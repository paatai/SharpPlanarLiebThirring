import LTFixedRank.Shallow.Blocks
import LTFixedRank.Shallow.Budget
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Tree.Completions.OneCell
import LTFixedRank.Analysis.Dilation

/-!
# Completions, endpoints and the top budget

Paper, Section 6.1. With background `𝒲 = W + Z₀` and the tiny cores `Y_i`:

* the separate roots `b_i`: `-b_i²` is the `(m+1)`-st eigenvalue of `-Δ - 𝒲 - Y_i`;
* the coupled roots of a set `G` of cores: `-H_k²` is the `(m+k)`-th eigenvalue of
  `-Δ - 𝒲 - Σ_{i ∈ G} Y_i`, `k = 1, …, |G|`; for `G` = all cores these are the true shallow
  momenta `a_k` (inertia identifies them with the charge-matrix crossings).

`sepRoot_mem`: every separate root lies in the root interval `[h, 1]` of the top node (the
endpoint bounds of the charge matrix, `K_* = a_q = h`, `H = a_1 = 1`).

`tiny_budget` (equation `(tinybudget)`): `Q_top = Σ_i b_i^r - Σ_k a_k^r ≤ C r e^{-b/γ} / h²`.
Removing `Z₀` from each one-cell operator moves its root by at most `‖Z₀‖_∞` in squared momentum
(`oneCell_root`); the moved roots are admissible test momenta of the disjoint price
`(physicalbudget)`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- The separate root `b_i` of core `i` against the background `𝒲`. -/
def ShallowCells.sepRoot (C : ShallowCells F) (n : ℕ) (i : Fin F.q) : ℝ :=
  momentum (C.bg n + C.Y n i) (F.m + 1)

/-- The `k`-th coupled root (`k ≥ 1`) of a set `G` of cores against the background `𝒲`. -/
def ShallowCells.coupledRoot (C : ShallowCells F) (n : ℕ) (G : Finset (Fin F.q)) (k : ℕ) : ℝ :=
  momentum (C.bg n + ∑ i ∈ G, C.Y n i) (F.m + k)

/-! ### Measurability and order of the shallow potentials -/

namespace FinalStage

variable (F)

theorem V'_measurable (n : ℕ) : Measurable (F.V' n) := by
  have hV := (T.opt n).admissible.1
  rw [F.V'_eq n]
  unfold rescale
  exact measurable_const.mul (hV.comp (measurable_const_add 0 |>.comp (measurable_const_smul _)))

theorem V'_memLp (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
  have hV := (T.opt n).admissible
  have hs : 0 ≤ T.k n (F.m + 1) := Real.sqrt_nonneg _
  rcases hs.lt_or_eq with hs | hs
  · have e : F.V' n = dilate (T.k n (F.m + 1))⁻¹ (T.V n) := by
      rw [F.V'_eq n]; funext x; simp [rescale, dilate]
    rw [e]
    exact (admissible_dilate (inv_pos.2 hs) (T.γ_pos n) hV).2.2.1
  · have e : F.V' n = 0 := by
      rw [F.V'_eq n]; funext x; simp [rescale, ← hs]
    rw [e]; exact MemLp.zero

theorem field_measurable (n : ℕ) (i : Fin (T.el n).M) : Measurable (F.field n i) := by
  unfold field elField
  have h := (Lp.stronglyMeasurable (toL2 ((T.el n).e i))).measurable
  exact measurable_const.mul (measurable_const.mul (h.comp (measurable_const_smul _)))

theorem Df_measurable (n : ℕ) : Measurable (F.Df n) := by
  unfold Df
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (F.field_measurable n i).pow_const 2
  · exact measurable_const

theorem Z_measurable (n : ℕ) : Measurable (F.Z n) := by
  unfold Z
  refine Measurable.indicator ?_ (F.Ω_meas n)
  exact (F.V'_measurable n).min ((measurable_const.mul (F.Df_measurable n)).pow_const _)

theorem Z_le_U₀ (n : ℕ) (x : Plane) : F.Z n x ≤ F.U₀ n x := by
  unfold Z U₀
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx]; exact min_le_left _ _
  · simp only [Set.indicator_of_notMem hx, le_refl]

theorem W₀_measurable (n : ℕ) : Measurable (F.W₀ n) :=
  (F.V'_measurable n).indicator (F.Ω_meas n).compl

theorem W₀_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.W₀ n x :=
  Set.indicator_nonneg (fun y _ => F.V'_nonneg n y) x

theorem U_measurable (n : ℕ) : Measurable (F.U n) :=
  ((F.V'_measurable n).indicator (F.Ω_meas n)).sub (F.Z_measurable n)

theorem U_nonneg' (n : ℕ) (x : Plane) : 0 ≤ F.U n x :=
  sub_nonneg.2 (F.Z_le_U₀ n x)

theorem U_le_V' (n : ℕ) (x : Plane) : F.U n x ≤ F.V' n x := by
  have h1 := F.Z_nonneg n x
  have h2 : F.U₀ n x ≤ F.V' n x := by
    unfold U₀
    by_cases hx : x ∈ F.Ω n
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, F.V'_nonneg n x]
  show F.U₀ n x - F.Z n x ≤ F.V' n x
  linarith

theorem W_le_V' (n : ℕ) (x : Plane) : F.W₀ n x + F.Z n x ≤ F.V' n x := by
  unfold W₀ Z
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx),
      zero_add]
    exact min_le_left _ _
  · simp only [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_notMem hx, add_zero,
      le_refl]

theorem memLp_of_le_V' (n : ℕ) {f : Plane → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfV : ∀ x, f x ≤ F.V' n x) : MemLp f (ENNReal.ofReal (1 + T.γ n)) :=
  (F.V'_memLp n).of_le hf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (hf0 x), Real.norm_of_nonneg (F.V'_nonneg n x)]; exact hfV x)

theorem V'_rpow_integrable (n : ℕ) : Integrable fun x => F.V' n x ^ (1 + T.γ n) := by
  have hγ := T.γ_pos n
  have h := (F.V'_memLp n).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (F.V'_nonneg n x)]

/-- `0 ≤ f ≤ max(V'^p, g)`-type domination: `f ≤ V'` and `f ≤ g` off a set where `g ≥ 1`
give integrability from `V'^p + g`. -/
theorem integrable_of_le (n : ℕ) {f g : Plane → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hg : Integrable g) (hfg : ∀ x, f x ≤ F.V' n x ^ (1 + T.γ n) + g x) : Integrable f :=
  ((F.V'_rpow_integrable n).add hg).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hf0 x)]; exact hfg x)

theorem le_rpow_add_of_le (n : ℕ) {x : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a ≤ F.V' n x) :
    a ≤ F.V' n x ^ (1 + T.γ n) + b := by
  have hγ := T.γ_pos n
  rcases le_total (F.V' n x) 1 with h | h
  · have := Real.rpow_nonneg (F.V'_nonneg n x) (1 + T.γ n); linarith
  · have : F.V' n x ≤ F.V' n x ^ (1 + T.γ n) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ 1 + T.γ n by linarith)
    linarith

theorem k_pos (n : ℕ) : 0 < T.k n (F.m + 1) := by
  have hfin : kSq (T.V n) (F.m + 1) ≠ ⊤ := kSq_ne_top (T.γ_pos n) (T.opt n).admissible (by omega)
  have hj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hpos : 0 < kSq (T.V n) (F.m + 1) :=
    (T.opt n).top_pos.trans_le (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' hfin)

theorem field_sq_integrable (n : ℕ) (i : Fin (T.el n).M) :
    Integrable fun x => F.field n i x ^ 2 := by
  have hs := F.k_pos n
  have hg := (Lp.memLp (toL2 ((T.el n).e i))).integrable_sq
  have hc := (hg.comp_smul (inv_ne_zero hs.ne')).const_mul
    ((T.k n (F.m + 1) ^ (-T.γ n) *
      Real.sqrt ((T.el n).w i * T.γ n / (Exps.p (T.γ n) * (L j (T.γ n)).toReal)) *
        (T.el n).κ i ^ (T.γ n - 1)) ^ 2)
  refine hc.congr (Eventually.of_forall fun x => ?_)
  simp only [field, elField]
  ring

theorem Df_integrable (n : ℕ) : Integrable (F.Df n) := by
  unfold Df
  refine integrable_finsetSum _ fun i _ => ?_
  split_ifs
  · exact F.field_sq_integrable n i
  · exact integrable_zero _ _ _

theorem Z_integrable (n : ℕ) (hγ1 : T.γ n ≤ 1) : Integrable (F.Z n) := by
  have hγ := T.γ_pos n
  refine F.integrable_of_le n (F.Z_measurable n) (F.Z_nonneg n)
    ((F.Df_integrable n).const_mul 4) fun x => ?_
  have hD := F.Df_nonneg n x
  unfold Z
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx]
    have hV := F.V'_nonneg n x
    rcases le_total (2 * F.Df n x) 1 with h | h
    · have h1 : (2 * F.Df n x) ^ (1 / T.γ n) ≤ 2 * F.Df n x :=
        Real.rpow_le_self_of_le_one (by positivity) h (by rw [le_div_iff₀ hγ]; linarith)
      have := Real.rpow_nonneg hV (1 + T.γ n)
      have := min_le_right (F.V' n x) ((2 * F.Df n x) ^ (1 / T.γ n))
      linarith
    · have := F.le_rpow_add_of_le n (a := min (F.V' n x) ((2 * F.Df n x) ^ (1 / T.γ n)))
        (b := 4 * F.Df n x) (le_min hV (Real.rpow_nonneg (by positivity) _)) (by linarith)
        (min_le_left _ _)
      exact this
  · rw [Set.indicator_of_notMem hx]
    have := Real.rpow_nonneg (F.V'_nonneg n x) (1 + T.γ n)
    linarith

theorem W₀_integrable (n : ℕ) : Integrable (F.W₀ n) := by
  have hfin : volume (F.Ω n)ᶜ < ⊤ := (F.Ω_compl_bdd n).measure_lt_top
  have hind : Integrable ((F.Ω n)ᶜ.indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const hfin.ne).integrable_indicator (F.Ω_meas n).compl
  refine F.integrable_of_le n (F.W₀_measurable n) (F.W₀_nonneg n) hind fun x => ?_
  unfold W₀
  by_cases hx : x ∈ (F.Ω n)ᶜ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact F.le_rpow_add_of_le n (F.V'_nonneg n x) le_rfl le_rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have := Real.rpow_nonneg (F.V'_nonneg n x) (1 + T.γ n)
    linarith

end FinalStage

namespace ShallowCells

variable (C : ShallowCells F)

theorem Y_measurable (n : ℕ) (i : Fin F.q) : Measurable (C.Y n i) := by
  rw [C.Y_eq n i]
  exact (F.U_measurable n).indicator (isClosed_closedBall.measurableSet.inter (F.Ω_meas n))

theorem Y_nonneg (n : ℕ) (i : Fin F.q) (x : Plane) : 0 ≤ C.Y n i x := by
  rw [C.Y_eq n i]; exact Set.indicator_nonneg (fun y _ => F.U_nonneg' n y) x

theorem Y_le_U (n : ℕ) (i : Fin F.q) (x : Plane) : C.Y n i x ≤ F.U n x := by
  rw [C.Y_eq n i]
  exact Set.indicator_le_self' (fun y _ => (F.U_nonneg' n y)) x

theorem sum_Y_le_U (n : ℕ) (x : Plane) : ∑ i, C.Y n i x ≤ F.U n x := by
  by_cases hx : ∃ i, x ∈ closedBall (C.x n i) (2 * C.rad n)
  · obtain ⟨i₀, hi₀⟩ := hx
    rw [Finset.sum_eq_single i₀]
    · exact C.Y_le_U n i₀ x
    · intro i _ hi
      rw [C.Y_eq n i]
      refine Set.indicator_of_notMem
        (fun h : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n => ?_) _
      exact Set.disjoint_left.1 (C.disjoint n hi) h.1 hi₀
    · simp
  · push Not at hx
    refine (Finset.sum_eq_zero fun i _ => ?_).le.trans (F.U_nonneg' n x)
    rw [C.Y_eq n i]
    exact Set.indicator_of_notMem
      (fun h : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n => hx i h.1) _

/-- The residual `Z₀ = U - Σ Y_i` of the tiny cores. -/
theorem residual_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.U n x - ∑ i, C.Y n i x :=
  sub_nonneg.2 (C.sum_Y_le_U n x)

theorem residual_measurable (n : ℕ) : Measurable (F.U n - ∑ i, C.Y n i) := by
  have e : (∑ i, C.Y n i) = fun a => ∑ i, C.Y n i a := by ext; simp
  rw [e]
  exact (F.U_measurable n).sub (Finset.measurable_sum _ fun i _ => C.Y_measurable n i)

theorem eventually_Y_admissible : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, Admissible (T.γ n) (C.Y n i) := by
  rw [eventually_all]
  intro i
  filter_upwards [isO1_iff.1 (C.mass i) 1 one_pos] with n hn
  refine ⟨C.Y_measurable n i, C.Y_nonneg n i,
    F.memLp_of_le_V' n (C.Y_measurable n i) (C.Y_nonneg n i)
      (fun x => (C.Y_le_U n i x).trans (F.U_le_V' n x)), fun h0 => ?_⟩
  have hm : LTFixedRank.mass (C.Y n i) Set.univ = 0 := by
    rw [LTFixedRank.mass, Measure.restrict_univ, integral_eq_zero_of_ae h0]
  rw [hm, zero_div, zero_sub, abs_neg, abs_one] at hn
  exact lt_irrefl _ hn

end ShallowCells

/-! ### Endpoints and the top budget -/

theorem FinalStage.h_le_one_of_sqrt (F : FinalStage T) (n : ℕ) : F.h n ≤ 1 := by
  have hV := (T.opt n).admissible
  have hj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hfin := kSq_ne_top (T.γ_pos n) hV (j := F.m + 1) (by omega)
  have hle : T.k n j ≤ T.k n (F.m + 1) := by
    unfold OptSeq.k momentum
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (kSq_antitone _ hj))
  exact div_le_one_of_le₀ hle (Real.sqrt_nonneg _)

/-- `γ log(1/h) → 0` in the form used here: eventually `h² ≥ 2 e^{-b/γ}`. -/
theorem FinalStage.eventually_two_exp_le_h_sq (F : FinalStage T) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 0 < F.h n ∧ 2 * Real.exp (-(b / T.γ n)) ≤ F.h n ^ 2 := by
  have hlt : Real.exp (-(b / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h1 := (tendsto_order.1 F.shallow_flat).1 _ hlt
  have h2 := (tendsto_order.1 T.γ_lim).2 (b / 2) (by linarith)
  filter_upwards [h1, h2] with n hn hγ
  have hγ0 := T.γ_pos n
  have hh0 := F.h_nonneg n
  have hpos : 0 < F.h n := by
    rcases hh0.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have : (0 : ℝ) ^ Exps.r (T.γ n) = 0 := Real.zero_rpow (Exps.r_pos hγ0).ne'
      have e : T.k n j / T.k n (F.m + 1) = F.h n := rfl
      rw [e, ← h', this] at hn
      exact (Real.exp_pos _).not_ge hn.le
  refine ⟨hpos, ?_⟩
  have e : T.k n j / T.k n (F.m + 1) = F.h n := rfl
  rw [e, Exps.r, Real.rpow_def_of_pos hpos] at hn
  have hlog : -(b / 2) < Real.log (F.h n) * (2 * T.γ n) := Real.exp_lt_exp.1 hn
  have hsq : F.h n ^ 2 = Real.exp (2 * Real.log (F.h n)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos]; push_cast; ring_nf
  have hb2 : -(b / (2 * T.γ n)) ≤ 2 * Real.log (F.h n) := by
    rw [neg_le, le_div_iff₀ (by positivity)]; nlinarith
  have h2le : (2 : ℝ) ≤ Real.exp (b / (2 * T.γ n)) := by
    have h1le : 1 ≤ b / (2 * T.γ n) := by rw [le_div_iff₀ (by positivity)]; linarith
    have := Real.add_one_le_exp (b / (2 * T.γ n))
    linarith
  rw [hsq]
  calc 2 * Real.exp (-(b / T.γ n))
      ≤ Real.exp (b / (2 * T.γ n)) * Real.exp (-(b / T.γ n)) :=
        mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
    _ = Real.exp (-(b / (2 * T.γ n))) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
    _ ≤ Real.exp (2 * Real.log (F.h n)) := Real.exp_le_exp.2 hb2

end LTFixedRank
