import LTFixedRank.Shallow.Setup
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Shallow.Budget.Test
import LTFixedRank.Shallow.Budget.Cell
import LTFixedRank.Shallow.Budget.Loss
import LTFixedRank.Shallow.Budget.Core
import LTFixedRank.Shallow.Budget.Stage
import LTFixedRank.Analysis.RankOne
import LTFixedRank.Spectral.BSBackground

/-!
# The budget for disjoint physical cells

Paper, Section 5.3. For disjoint measurable `E_i ⊆ Ω` and `0 ≤ Ŷ_i ≤ U 𝟙_{E_i}` such that
`√Ŷ_i R^W_{P_i} √Ŷ_i` has largest eigenvalue at least one, `P_i ∈ I₊`,
`(physicalbudget)`: `Σ_i P_i^r ≤ Σ_{i=1}^q a_i^r`.
If `q = 1`, the whole `U` at the true momentum one gives a contradiction with strict increase,
through the strict term `γ(1 - α)`, `α = (L₁/L_N)^{1/γ} < 1` (`q_one_false`).

The proof: each cell gives a nonnegative source `f_i` with free potential `ψ_i`, energy `ν_i` and
deficit `c S_i ≤ ν_i - 1 + δ` (`exists_cell_source`); the disjoint test `𝒴` and its cut `X`
(`Budget.test_bound`) are removed from the optimizer, the retained moments survive up to
`2 p L s^r ∫ X D_f` (`Budget.compression_step`, with the mass bound `retained_mass`), the loss is
`o(1) S_i` per cell (`retained_loss`), and the optimizer budget gives
`Σ a_j^r ≥ Σ P_i^r (1 + γ(1 - α) - p δ)` for every `δ`, i.e. `physical_budget_strict`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- The budget at one index, from the per-index consequences of the stage interfaces. -/
theorem Budget.budget_index (F : FinalStage T) (n : ℕ) {c₀ C₀ cd θ ε : ℝ} (hc₀ : 0 < c₀)
    (hcd : 0 < cd) (hε0 : 0 ≤ ε) (hε : 4 * Exps.p (T.γ n) * ε ≤ c₀)
    (hγ1 : T.γ n < 1)
    (hscr : ∀ u ∈ shallowWindow (T.γ n) (F.h n), ScreenOut (resolventKernel (F.W n) u) u
      (F.Ω n) (F.X n) (fun l => Real.log (F.s n l / u)) c₀ C₀)
    (hdeep : ∀ l, ∀ u ∈ shallowWindow (T.γ n) (F.h n), cd / T.γ n ≤ Real.log (F.s n l / u))
    (hclear : ∀ l, ∀ x ∈ F.Ω n, Real.exp (θ * Real.log (F.s n l)) ≤ F.s n l * ‖x - F.X n l‖)
    (hloss : ∀ P ∈ shallowWindow (T.γ n) (F.h n), ∀ f : Plane → ℝ,
      Measurable f → (∀ x, 0 ≤ f x) → (∀ l, freePot P f (F.X n l) ≠ ⊤) →
      ∫⁻ x in F.Ω n, ENNReal.ofReal (F.V' n x ^ (1 - T.γ n) * F.Df n x) * freePot P f x ^ 2 ≤
        ENNReal.ofReal (ε * ∑ l, (freePot P f (F.X n l)).toReal ^ 2 / Real.log (F.s n l / P)))
    (hmass : ∀ i : Fin (T.el n).M, (i : ℕ) < F.m →
      ∫⁻ x in F.Ω n, ENNReal.ofReal (F.V' n x * F.field n i x ^ 2) ≤
        ENNReal.ofReal (T.γ n * ((T.el n).κ i / T.k n (F.m + 1)) ^ (2 * T.γ n) /
          (2 * F.m * Exps.p (T.γ n) * (L j (T.γ n)).toReal)))
    (hw : ∀ i : Fin (T.el n).M, (i : ℕ) < F.m → (T.el n).w i = 1)
    (ι : Type) [Fintype ι] (E : ι → Set Plane) (Ŷ : ι → Plane → ℝ) (P : ι → ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hEΩ : ∀ i, E i ⊆ F.Ω n)
    (hdisj : Pairwise (fun i i' => Disjoint (E i) (E i')))
    (hŶm : ∀ i, Measurable (Ŷ i)) (hŶ : ∀ i x, 0 ≤ Ŷ i x ∧ Ŷ i x ≤ (E i).indicator (F.U n) x)
    (hP : ∀ i, P i ∈ shallowWindow (T.γ n) (F.h n))
    (heig : ∀ i, 1 ≤ eig (bsBg (F.W n) (Ŷ i) (P i)) 1) :
    (1 + T.γ n * (1 - (L1 (T.γ n) / (L j (T.γ n)).toReal) ^ (1 / T.γ n))) *
        ∑ i, P i ^ Exps.r (T.γ n) ≤ ∑ i, F.a n i ^ Exps.r (T.γ n) := by
  set γ := T.γ n with hγdef
  have hγ : 0 < γ := T.γ_pos n
  set s := T.k n (F.m + 1) with hsdef
  have hs : 0 < s := Budget.k_pos F n
  set Lr := (L j γ).toReal with hLrdef
  have hj1 : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hLt : L j γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (L_one_ne_top hγ))
      (L_le_mul j hγ)
  obtain ⟨cL, hcL, hL1low⟩ := L1_lower
  have hL1pos : 0 < L1 γ := lt_of_lt_of_le (div_pos hcL hγ) (hL1low γ hγ hγ1.le)
  have hL1le : L1 γ ≤ Lr := ENNReal.toReal_mono hLt (Budget.L_one_le hj1)
  have hLr : 0 < Lr := lt_of_lt_of_le hL1pos hL1le
  set α := (L1 γ / Lr) ^ (1 / γ) with hα
  have hp := Exps.p_pos hγ
  set V' := F.V' n with hV'def
  have hV'eq : V' = rescale s 0 (T.opt n).V := F.V'_eq n
  have hV'0 : ∀ x, 0 ≤ V' x := Budget.V'_nonneg F n
  have hVadm := (T.opt n).admissible
  have hV'm : Measurable V' := by rw [hV'eq]; exact Budget.measurable_rescale' hVadm.1 s
  have hV'p : MemLp V' (ENNReal.ofReal (1 + γ)) := by
    rw [hV'eq]; exact Budget.memLp_rescale hVadm.2.2.1 hVadm.1 hs
  have hV'int : Integrable fun x => V' x ^ Exps.p γ := by
    have h := hV'p.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hV'0 x), ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 + γ)]
    rfl
  have hŶV : ∀ i x, Ŷ i x ≤ V' x := fun i x => by
    refine (hŶ i x).2.trans ?_
    by_cases hx : x ∈ E i
    · rw [Set.indicator_of_mem hx]; exact Budget.U_le F n x
    · rw [Set.indicator_of_notMem hx]; exact hV'0 x
  have hŶE : ∀ i, ∀ x ∉ E i, Ŷ i x = 0 := fun i x hx =>
    le_antisymm (by have := (hŶ i x).2; rwa [Set.indicator_of_notMem hx] at this) (hŶ i x).1
  have hŶp : ∀ i, MemLp (Ŷ i) (ENNReal.ofReal (1 + γ)) := fun i =>
    hV'p.of_le (hŶm i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hŶ i x).1, abs_of_nonneg (hV'0 x)]
      exact hŶV i x)
  have hclear' : ∀ l, ∃ ρ > 0, ∀ x ∈ F.Ω n, ρ ≤ ‖x - F.X n l‖ := fun l =>
    ⟨Real.exp (θ * Real.log (F.s n l)) / F.s n l, div_pos (Real.exp_pos _) (F.s_pos n l),
      fun x hx => (div_le_iff₀' (F.s_pos n l)).2 (hclear l x hx)⟩
  have hT : ∀ i l, 0 < Real.log (F.s n l / P i) := fun i l =>
    lt_of_lt_of_le (div_pos hcd hγ) (hdeep l (P i) (hP i))
  have hP0 : ∀ i, 0 < P i := fun i => by
    have h := (hP i).1
    have : 0 < F.h n := by
      unfold FinalStage.h
      exact div_pos (Budget.momentum_pos hγ (T.opt n) hj1 le_rfl) hs
    exact lt_of_lt_of_le (by positivity) h
  -- the reduction to a `δ`-inequality
  set B := ∑ i, P i ^ Exps.r γ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => (rpow_pos_of_pos (hP0 i) _).le
  suffices key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      (1 + γ * (1 - α)) * B - Exps.p γ * δ * B ≤ ∑ i, F.a n i ^ Exps.r γ by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set δ := min (1 / 2) (η / (Exps.p γ * B + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
    have hk := key δ hδ0 (min_le_left _ _)
    have : Exps.p γ * δ * B ≤ η := by
      have h1 : δ ≤ η / (Exps.p γ * B + 1) := min_le_right _ _
      have h2 : δ * (Exps.p γ * B + 1) ≤ η := (le_div_iff₀ (by positivity)).1 h1
      nlinarith
    linarith
  intro δ hδ hδ2
  -- the cell sources
  have hcell : ∀ i, ∃ f : Plane → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∉ E i, f x = 0) ∧
      ∃ ν : ℝ, 1 - δ ≤ ν ∧
      ENNReal.ofReal ν = ∫⁻ x, ENNReal.ofReal (f x) * freePot (P i) f x ∧
      ENNReal.ofReal (ν ^ 2) ≤ ∫⁻ x in E i, ENNReal.ofReal (Ŷ i x) * freePot (P i) f x ^ 2 ∧
      ∫⁻ x, freePot (P i) f x ^ (2 * Exps.Q γ) ≤
        ENNReal.ofReal ((L1 γ / P i ^ Exps.r γ) ^ (1 / γ) * ν ^ Exps.Q γ) ∧
      P i ^ Exps.r γ * ν ^ Exps.p γ ≤ L1 γ * potInt γ (Ŷ i) Set.univ ∧
      (∀ l, freePot (P i) f (F.X n l) ≠ ⊤) ∧
      c₀ * ∑ l, (freePot (P i) f (F.X n l)).toReal ^ 2 / Real.log (F.s n l / P i) ≤
        ν - 1 + δ := fun i =>
    exists_cell_source hγ (hP0 i) hδ (by linarith) hc₀ (hE i) (hEΩ i) (hŶm i) (fun x => (hŶ i x).1) (hŶE i)
      (hŶp i) hclear' (hT i) (hscr (P i) (hP i)) (heig i)
  choose f hfm hf0 hfE ν hν1 _ hν2 hνQ _ hfX hS using hcell
  have hνpos : ∀ i, 0 < ν i := fun i => by linarith [hν1 i]
  have hνhalf : ∀ i, 1 / 2 ≤ ν i := fun i => by linarith [hν1 i]
  set ψ : ι → Plane → ℝ := fun i x => (freePot (P i) (f i) x).toReal with hψ
  have hψm : ∀ i, Measurable (ψ i) := fun i => (measurable_freePot _ (hfm i)).ennreal_toReal
  have hψ0 : ∀ i x, 0 ≤ ψ i x := fun i x => ENNReal.toReal_nonneg
  set S : ι → ℝ := fun i => ∑ l, (freePot (P i) (f i) (F.X n l)).toReal ^ 2 /
    Real.log (F.s n l / P i) with hSdef
  have hS0 : ∀ i, 0 ≤ S i := fun i =>
    Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (hT i l).le
  have hQ := Exps.Q_pos hγ
  have hsq_le : ∀ (a : ℝ≥0∞), ENNReal.ofReal (a.toReal ^ 2) ≤ a ^ 2 := fun a => by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left₀ (by positivity) ENNReal.ofReal_toReal_le 2
  -- the two cell estimates in the form used by the test
  have h1 : ∀ i, ENNReal.ofReal (ν i ^ 2) ≤ ∫⁻ x in E i, ENNReal.ofReal (V' x * ψ i x ^ 2) := by
    intro i
    refine (hν2 i).trans (lintegral_mono_ae (ae_restrict_of_ae ?_))
    have hfin : ∀ᵐ x ∂volume, freePot (P i) (f i) x ^ (2 * Exps.Q γ) < ⊤ :=
      ae_lt_top ((measurable_freePot _ (hfm i)).pow_const _)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hνQ i))
    filter_upwards [hfin] with x hx
    have hne : freePot (P i) (f i) x ≠ ⊤ := fun h => by
      rw [h, ENNReal.top_rpow_of_pos (by positivity)] at hx; exact lt_irrefl _ hx
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (hŶ i x).1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hŶV i x) (sq_nonneg _))
  have h2 : ∀ i, ∫⁻ x in E i, ENNReal.ofReal ((ψ i x ^ 2) ^ Exps.Q γ) ≤
      ENNReal.ofReal ((L1 γ / P i ^ Exps.r γ) ^ (1 / γ) * ν i ^ Exps.Q γ) := by
    intro i
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun x => ?_).trans (hνQ i))
    rw [← rpow_natCast, ← rpow_mul (hψ0 i x), ← ENNReal.ofReal_rpow_of_nonneg (hψ0 i x)
      (by positivity)]
    push_cast
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by positivity)
  obtain ⟨hint, hT1⟩ := Budget.test_bound hγ hLr hL1pos.le hP0 hνpos hV'0 hV'm hV'int hE hdisj
    hψm h1 h2
  set X := Budget.testX γ Lr V' E ψ P ν with hXdef
  have hXm : Measurable X := Budget.measurable_testX hV'm hE hψm
  have hX0 : ∀ x, 0 ≤ X x := Budget.testX_nonneg hγ hLr hP0 hνpos
  have hXV : ∀ x, X x ≤ V' x := Budget.testX_le hγ hLr hP0 hνpos hV'0
  have hXΩ : ∀ x ∉ F.Ω n, X x = 0 := fun x hx =>
    Budget.testX_eq_zero hγ x fun i hi => hx (hEΩ i hi)
  -- the loss through the retained density
  have hDf : F.Df n = Budget.densAt (T.el n) s F.m := rfl
  have hXD : ∫⁻ x, ENNReal.ofReal (X x * F.Df n x) ≤
      ∑ i, ENNReal.ofReal (Exps.p γ * P i ^ Exps.r γ / (Lr * ν i)) * ENNReal.ofReal (ε * S i) := by
    refine (Budget.lintegral_cut_mul_le hγ hLr hP0 hνpos hV'0 hV'm hE hψm (Budget.Df_nonneg F n)
      (by rw [hDf]; exact Budget.measurable_densAt _ _ _)).trans (Finset.sum_le_sum fun i _ => ?_)
    gcongr
    refine (lintegral_mono_set (hEΩ i)).trans ((lintegral_mono fun x => ?_).trans
      (hloss (P i) (hP i) (f i) (hfm i) (hf0 i) (hfX i)))
    gcongr
    exact hsq_le _
  have hXDfin : ∫⁻ x, ENNReal.ofReal (X x * F.Df n x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hXD
  have hΛ : (∫⁻ x, ENNReal.ofReal (X x * F.Df n x)).toReal ≤
      ∑ i, Exps.p γ * P i ^ Exps.r γ / (Lr * ν i) * (ε * S i) := by
    refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun i _ => by
      have := rpow_pos_of_pos (hP0 i) (Exps.r γ); have := hνpos i; have := hS0 i; positivity) ?_
    refine hXD.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by
      have := rpow_pos_of_pos (hP0 i) (Exps.r γ); have := hνpos i; have := hS0 i; positivity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by
      have := rpow_pos_of_pos (hP0 i) (Exps.r γ); have := hνpos i; positivity)]
  -- compression and the optimizer budget
  have hmj : F.m ≤ j := by have := F.m_add_q; omega
  have hcomp := Budget.compression_step hγ hγ1 (T.el n) hmj hs hLr hLt hw (F.Ω_meas n) hXm hX0
    (fun x => hV'eq ▸ hXV x) hXΩ (fun i hi => by have := hmass i hi; rwa [hV'eq] at this)
    (by rw [← hDf]; exact hXDfin)
  rw [← hDf, ← hV'eq] at hcomp
  have hbud := Budget.budget_final_units hγ (T.el n) hs
  rw [← hV'eq] at hbud
  have hint2 : Integrable fun x => (V' x - X x) ^ Exps.p γ :=
    (hV'int.sub hint).congr (Filter.Eventually.of_forall fun x => by simp)
  rw [integral_sub hV'int hint2] at hT1
  -- the shallow moments
  have hshallow : ∑ i ∈ Finset.range j, momentum (T.opt n).V (i + 1) ^ Exps.r γ -
      ∑ i ∈ Finset.range F.m, momentum (T.opt n).V (i + 1) ^ Exps.r γ =
        s ^ Exps.r γ * ∑ i, F.a n i ^ Exps.r γ := by
    have hsplit := Finset.sum_range_add (fun i => momentum (T.opt n).V (i + 1) ^ Exps.r γ) F.m F.q
    rw [F.m_add_q] at hsplit
    rw [hsplit, add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range (fun i => momentum (T.opt n).V (F.m + i + 1) ^ Exps.r γ),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (T.k n (F.m + 1 + i) / s) ^ Exps.r γ = T.k n (F.m + 1 + i) ^ Exps.r γ /
        s ^ Exps.r γ := div_rpow (Budget.momentum_nonneg _ _) hs.le _
    rw [show F.a n i = T.k n (F.m + 1 + i) / s from rfl, e,
      mul_div_cancel₀ _ (rpow_pos_of_pos hs _).ne', add_right_comm]
    rfl
  have hsr : 0 < s ^ Exps.r γ := rpow_pos_of_pos hs _
  -- combining
  have hmain : s ^ Exps.r γ * (∑ i, (P i ^ Exps.r γ * (Exps.p γ * ν i - γ * α) -
      2 * Exps.p γ * (Exps.p γ * P i ^ Exps.r γ / ν i * (ε * S i)))) ≤
      s ^ Exps.r γ * ∑ i, F.a n i ^ Exps.r γ := by
    rw [← hshallow, Finset.sum_sub_distrib]
    have hΛ' : 2 * Exps.p γ * Lr * s ^ Exps.r γ *
        (∫⁻ x, ENNReal.ofReal (X x * F.Df n x)).toReal ≤
        s ^ Exps.r γ * ∑ i, 2 * Exps.p γ * (Exps.p γ * P i ^ Exps.r γ / ν i * (ε * S i)) := by
      have := mul_le_mul_of_nonneg_left hΛ
        (by positivity : 0 ≤ 2 * Exps.p γ * Lr * s ^ Exps.r γ)
      refine this.trans (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [(hνpos i).ne']
    have := mul_le_mul_of_nonneg_left hT1 hsr.le
    linarith
  have hmain' := le_of_mul_le_mul_left hmain hsr
  have hterm : ∀ i, P i ^ Exps.r γ * (1 + γ * (1 - α)) - Exps.p γ * δ * P i ^ Exps.r γ ≤
      P i ^ Exps.r γ * (Exps.p γ * ν i - γ * α) -
        2 * Exps.p γ * (Exps.p γ * P i ^ Exps.r γ / ν i * (ε * S i)) := by
    intro i
    have hPr := rpow_pos_of_pos (hP0 i) (Exps.r γ)
    have hSi := hS i
    have hSi0 := hS0 i
    have hνi := hνpos i
    have hνh := hνhalf i
    have hpdef : Exps.p γ = 1 + γ := rfl
    have hloss_i : 2 * Exps.p γ * (Exps.p γ * P i ^ Exps.r γ / ν i * (ε * S i)) ≤
        P i ^ Exps.r γ * (Exps.p γ * (ν i - 1 + δ)) := by
      have e1 : 2 * Exps.p γ * (Exps.p γ * P i ^ Exps.r γ / ν i * (ε * S i)) =
          P i ^ Exps.r γ * (2 * Exps.p γ ^ 2 * ε * S i / ν i) := by ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ hPr.le
      rw [div_le_iff₀ hνi]
      have hA : 2 * Exps.p γ ^ 2 * ε * S i ≤ Exps.p γ * (c₀ * S i) / 2 := by
        have := mul_le_mul_of_nonneg_right hε (mul_nonneg hp.le hSi0)
        linarith
      have hB' : Exps.p γ * (c₀ * S i) / 2 ≤ Exps.p γ * (ν i - 1 + δ) * ν i := by
        have h3 : c₀ * S i ≤ ν i - 1 + δ := hSi
        have h4 : 0 ≤ ν i - 1 + δ := le_trans (mul_nonneg hc₀.le hSi0) h3
        have h5 := mul_le_mul_of_nonneg_left h3 hp.le
        have h6 := mul_le_mul_of_nonneg_left hνh (mul_nonneg hp.le h4)
        linarith
      linarith
    have hid : P i ^ Exps.r γ * (Exps.p γ * ν i - γ * α) -
        P i ^ Exps.r γ * (Exps.p γ * (ν i - 1 + δ)) =
        P i ^ Exps.r γ * (1 + γ * (1 - α)) - Exps.p γ * δ * P i ^ Exps.r γ := by
      rw [hpdef]; ring
    linarith
  calc (1 + γ * (1 - α)) * B - Exps.p γ * δ * B
      = ∑ i, (P i ^ Exps.r γ * (1 + γ * (1 - α)) - Exps.p γ * δ * P i ^ Exps.r γ) := by
        rw [hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ _ := hmain'

theorem physical_budget_strict (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ (ι : Type) [Fintype ι] (E : ι → Set Plane) (Ŷ : ι → Plane → ℝ) (P : ι → ℝ),
      (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ F.Ω n) →
      Pairwise (fun i i' => Disjoint (E i) (E i')) →
      (∀ i, Measurable (Ŷ i)) → (∀ i x, 0 ≤ Ŷ i x ∧ Ŷ i x ≤ (E i).indicator (F.U n) x) →
      (∀ i, P i ∈ shallowWindow (T.γ n) (F.h n)) →
      (∀ i, 1 ≤ eig (bsBg (F.W n) (Ŷ i) (P i)) 1) →
      (1 + T.γ n * (1 - (L1 (T.γ n) / (L j (T.γ n)).toReal) ^ (1 / T.γ n))) *
        ∑ i, P i ^ Exps.r (T.γ n) ≤ ∑ i, F.a n i ^ Exps.r (T.γ n) := by
  obtain ⟨-, c₀, C₀, hc₀, hscr⟩ := ShallowCells.absorbed_screen_ae F
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨θ, -, hclear⟩ := F.clearance
  obtain ⟨ε, hεo, hε0, hloss⟩ := retained_loss F
  have hγ0 : Tendsto T.γ (𝔘 : Filter ℕ) (𝓝 0) := T.γ_lim
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 := hγ0.eventually (gt_mem_nhds one_pos)
  have hεs : ∀ᶠ n in (𝔘 : Filter ℕ), 4 * Exps.p (T.γ n) * ε n ≤ c₀ := by
    have hlim : Tendsto (fun n => 4 * Exps.p (T.γ n) * ε n) (𝔘 : Filter ℕ) (𝓝 0) := by
      have h1 : Tendsto (fun n => Exps.p (T.γ n)) (𝔘 : Filter ℕ) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hγ0
      have := (tendsto_const_nhds (x := (4 : ℝ))).mul (h1.mul hεo)
      simpa [mul_assoc] using this
    exact hlim.eventually (ge_mem_nhds hc₀)
  have hw : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, (i : ℕ) < F.m → (T.el n).w i = 1 := by
    rcases Nat.eq_zero_or_pos F.m with hm0 | hmpos
    · exact Eventually.of_forall fun n i hi => absurd hi (by omega)
    obtain ⟨θg, hθg, hgap⟩ := F.gap hmpos
    filter_upwards [hgap] with n hn i hi
    have hγ := T.γ_pos n
    have hj : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
    have hkm : 0 < T.k n F.m := Budget.momentum_pos hγ (T.opt n) hmpos (by omega)
    have hlt : T.k n (F.m + 1) < T.k n F.m := by
      by_contra hle
      push Not at hle
      have h1 : 1 ≤ T.k n (F.m + 1) / T.k n F.m := (one_le_div hkm).2 hle
      have := one_le_rpow h1 (Exps.r_pos hγ).le
      linarith
    refine (T.el n).w_one i ?_
    rw [(T.el n).κ_eq i (by omega)]
    calc momentum (T.opt n).V j ≤ T.k n (F.m + 1) :=
          Budget.momentum_anti hγ (T.opt n).admissible (by omega) hj
      _ < T.k n F.m := hlt
      _ ≤ momentum (T.opt n).V ((i : ℕ) + 1) :=
          Budget.momentum_anti hγ (T.opt n).admissible (by omega) (by omega)
  filter_upwards [hscr, hdeep, hclear, hloss, retained_mass F, hγ1, hεs, hw] with
    n hscr_n hdeep_n hclear_n hloss_n hmass_n hγ1_n hεs_n hw_n
  intro ι _ E Ŷ P hE hEΩ hdisj hŶm hŶ hP heig
  exact Budget.budget_index F n hc₀ hcd (hε0 n) hεs_n hγ1_n hscr_n hdeep_n hclear_n hloss_n hmass_n
    hw_n ι E Ŷ P hE hEΩ hdisj hŶm hŶ hP heig

theorem physical_budget (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ (ι : Type) [Fintype ι] (E : ι → Set Plane) (Ŷ : ι → Plane → ℝ) (P : ι → ℝ),
      (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ F.Ω n) →
      Pairwise (fun i i' => Disjoint (E i) (E i')) →
      (∀ i, Measurable (Ŷ i)) → (∀ i x, 0 ≤ Ŷ i x ∧ Ŷ i x ≤ (E i).indicator (F.U n) x) →
      (∀ i, P i ∈ shallowWindow (T.γ n) (F.h n)) →
      (∀ i, 1 ≤ eig (bsBg (F.W n) (Ŷ i) (P i)) 1) →
      ∑ i, P i ^ Exps.r (T.γ n) ≤ ∑ i, F.a n i ^ Exps.r (T.γ n) := by
  filter_upwards [physical_budget_strict F] with n hn
  intro ι _ E Ŷ P hE hEΩ hdisj hŶm hŶ hP heig
  have h := hn ι E Ŷ P hE hEΩ hdisj hŶm hŶ hP heig
  have hγ := T.γ_pos n
  have hj1 : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hLt : L j (T.γ n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (L_one_ne_top hγ))
      (L_le_mul j hγ)
  have hle : L1 (T.γ n) ≤ (L j (T.γ n)).toReal := ENNReal.toReal_mono hLt (Budget.L_one_le hj1)
  have hα : (L1 (T.γ n) / (L j (T.γ n)).toReal) ^ (1 / T.γ n) ≤ 1 := by
    refine rpow_le_one (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
      (by positivity)
    rcases (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (L j (T.γ n)).toReal).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one h0).2 hle
  have hB : 0 ≤ ∑ i, P i ^ Exps.r (T.γ n) := Finset.sum_nonneg fun i _ => by
    have h0 : 0 < P i := by
      have := (hP i).1
      have hh : 0 < F.h n := div_pos (Budget.momentum_pos hγ (T.opt n) hj1 le_rfl) (Budget.k_pos F n)
      exact lt_of_lt_of_le (by positivity) this
    exact (rpow_pos_of_pos h0 _).le
  have : 1 ≤ 1 + T.γ n * (1 - (L1 (T.γ n) / (L j (T.γ n)).toReal) ^ (1 / T.γ n)) := by
    have := mul_nonneg hγ.le (sub_nonneg.2 hα); linarith
  nlinarith

/-- Comparison of min–max values: if `∫ V f² ≤ ∫ W f² + M ∫ f²` on test functions, then
`k_j(V)² ≤ k_j(W)² + M`. -/
theorem Budget.kSq_le_kSq_add_const {V W : Plane → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hVW : ∀ f ∈ testFunctions, ∫ x, V x * f x ^ 2 ≤ (∫ x, W x * f x ^ 2) + M * massSq f)
    (j : ℕ) : kSq V j ≤ kSq W j + ENNReal.ofReal M := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  set E := b.toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hbE : b = ENNReal.ofReal E := (ENNReal.ofReal_toReal hbt).symm
  rw [hbE] at hb ⊢
  rcases le_or_gt E M with hEM | hEM
  · exact (ENNReal.ofReal_le_ofReal hEM).trans le_add_self
  obtain ⟨F, hF, hdim, hFq⟩ := exists_subspace_of_lt_kSq hE0 hb
  have key : ENNReal.ofReal (E - M) ≤ kSq W j := by
    refine le_kSq_of_subspace F hF hdim fun f hf _ => ?_
    have h1 := hFq f hf
    have h3 := hVW f (hF hf)
    rw [energy_eq] at h1 ⊢
    nlinarith
  calc ENNReal.ofReal E = ENNReal.ofReal (E - M) + ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add (by linarith) hM]; ring_nf
    _ ≤ kSq W j + ENNReal.ofReal M := add_le_add key le_rfl

/-- `eig T j ≤ eig T 1` for `j ≥ 1` when `j`-dimensional subspaces exist. -/
theorem Budget.eig_le_eig_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {j : ℕ} (hj : 1 ≤ j) (hex : ∃ V : Submodule ℝ H, Module.finrank ℝ V = j) :
    eig T j ≤ eig T 1 := by
  obtain ⟨V₀, hV₀⟩ := hex
  have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = j} := ⟨⟨V₀, hV₀⟩⟩
  refine ciSup_le fun V => ?_
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_finrank V.2 hj
  refine (minRayleigh_le hx hx0).trans ?_
  have hV : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := finrank_span_singleton hx0
  refine le_trans ?_ (minRayleigh_le_eig T hV)
  refine le_minRayleigh ⟨x, Submodule.mem_span_singleton_self x, hx0⟩ fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy0
  rw [← rayleighQuotient_eq_rayleigh, ← rayleighQuotient_eq_rayleigh,
    ContinuousLinearMap.rayleigh_smul T x hc]

theorem q_one_false (hj : 2 ≤ j) (F : FinalStage T) (hq : F.q = 1) : False := by
  have hmj : F.m + 1 = j := by have := F.m_add_q; omega
  obtain ⟨⟨cZ, hcZ, hZ⟩, -⟩ := ShallowCells.absorbed_screen_ae F
  have hwin1 : ∀ n, (1 : ℝ) ∈ shallowWindow (T.γ n) (F.h n) := fun n => by
    have hh : F.h n = 1 := by
      unfold FinalStage.h
      rw [show T.k n j = T.k n (F.m + 1) from congrArg (T.k n) hmj.symm]
      exact div_self (Budget.k_pos F n).ne'
    rw [hh]
    have h1 : Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (rpow_nonneg (T.γ_pos n).le _))
    have h2 : 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) :=
      Real.one_le_exp (rpow_nonneg (T.γ_pos n).le _)
    constructor <;> simp <;> linarith
  refine false_of_eventually_false ?_
  have hγ1ev : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 := T.γ_lim.eventually (gt_mem_nhds one_pos)
  filter_upwards [physical_budget_strict F, F.background, hZ, hγ1ev] with n hbud hback hZn hγ1n
  obtain ⟨hback0, hback4⟩ := hback
  obtain ⟨M, hZM, hZint⟩ := hZn 1 (hwin1 n)
  set γ := T.γ n with hγdef
  have hγ := T.γ_pos n
  set s := T.k n (F.m + 1) with hsdef
  have hs : 0 < s := Budget.k_pos F n
  set V' := F.V' n with hV'def
  have hV'0 := Budget.V'_nonneg F n
  have hVadm := (T.opt n).admissible
  have hV'm : Measurable V' := by
    rw [hV'def, F.V'_eq n]; exact Budget.measurable_rescale' hVadm.1 s
  have hV'p : MemLp V' (ENNReal.ofReal (1 + γ)) := by
    rw [hV'def, F.V'_eq n]; exact Budget.memLp_rescale hVadm.2.2.1 hVadm.1 hs
  have hZ0 := Budget.Z_nonneg F n
  have hDfm : Measurable (F.Df n) := Budget.measurable_densAt (T.el n) s F.m
  have hZm : Measurable (F.Z n) := by
    unfold FinalStage.Z
    exact (hV'm.min ((measurable_const.mul hDfm).pow_const _)).indicator (F.Ω_meas n)
  have hZV : ∀ x, F.Z n x ≤ V' x := fun x => by
    unfold FinalStage.Z
    by_cases hx : x ∈ F.Ω n
    · rw [Set.indicator_of_mem hx]; exact min_le_left _ _
    · rw [Set.indicator_of_notMem hx]; exact hV'0 x
  have hW₀m : Measurable (F.W₀ n) := hV'm.indicator (F.Ω_meas n).compl
  have hW₀0 : ∀ x, 0 ≤ F.W₀ n x := fun x => Set.indicator_nonneg (fun x _ => hV'0 x) x
  have hZout : ∀ x ∉ F.Ω n, F.Z n x = 0 := fun x hx => by
    simp [FinalStage.Z, Set.indicator_of_notMem hx]
  have hWV : ∀ x, F.W n x ≤ V' x := fun x => by
    simp only [FinalStage.W, FinalStage.W₀, Pi.add_apply]
    by_cases hx : x ∈ F.Ω n
    · have hx' : x ∉ (F.Ω n)ᶜ := fun h => h hx
      rw [Set.indicator_of_notMem hx', zero_add]; exact hZV x
    · have hx' : x ∈ (F.Ω n)ᶜ := hx
      rw [Set.indicator_of_mem hx', hZout x hx, add_zero]
  have hW0 : ∀ x, 0 ≤ F.W n x := fun x => add_nonneg (hW₀0 x) (hZ0 x)
  have hWm : Measurable (F.W n) := hW₀m.add hZm
  have hmemLp_le : ∀ g : Plane → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ V' x) →
      MemLp g (ENNReal.ofReal (1 + γ)) := by
    intro g hgm hg0 hgV
    refine hV'p.of_le hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 x), abs_of_nonneg (hV'0 x)]
    exact hgV x
  have hWp := hmemLp_le _ hWm hW0 hWV
  have hW₀p : IsPot γ (F.W₀ n) := ⟨hW₀m, hW₀0, hmemLp_le _ hW₀m hW₀0 fun x => by
    simp only [FinalStage.W₀]
    by_cases hx : x ∈ (F.Ω n)ᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hV'0 x⟩
  have hZp : IsPot γ (F.Z n) := ⟨hZm, hZ0, hmemLp_le _ hZm hZ0 hZV⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hZM.exists
    exact (hZ0 x).trans hx
  have hM1 : M < 1 := by
    have hexp : Real.exp (-Real.exp (cZ / γ)) < 1 :=
      (Real.exp_lt_exp.2 (neg_lt_zero.2 (Real.exp_pos _))).trans_eq Real.exp_zero
    simp only [one_pow, inv_one, one_mul] at hZint
    have h1 : ENNReal.ofReal M ≤ ENNReal.ofReal (Real.exp (-Real.exp (cZ / γ))) :=
      le_trans le_add_self hZint
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
    linarith
  -- the potential splits as `V' = W + U`
  have hsplit : F.W n + F.U n = V' := by
    funext x
    show F.W₀ n x + F.Z n x + (F.U₀ n x - F.Z n x) = V' x
    by_cases hx : x ∈ F.Ω n
    · have hx' : x ∉ (F.Ω n)ᶜ := fun h => h hx
      simp only [FinalStage.W₀, FinalStage.U₀, Set.indicator_of_notMem hx',
        Set.indicator_of_mem hx]
      ring
    · have hx' : x ∈ (F.Ω n)ᶜ := hx
      simp only [FinalStage.W₀, FinalStage.U₀, Set.indicator_of_mem hx',
        Set.indicator_of_notMem hx]
      ring
  -- min–max comparisons for `W = W₀ + Z`
  have hWup : ∀ i, kSq (F.W n) i ≤ kSq (F.W₀ n) i + ENNReal.ofReal M := fun i =>
    Budget.kSq_le_kSq_add_const hM0 (fun f hf => by
      have h1 := integrable_mul_sq_of_isPot hγ hW₀p hf
      have h2 := integrable_mul_sq_of_isPot hγ hZp hf
      have : ∫ x, F.W n x * f x ^ 2 = (∫ x, F.W₀ n x * f x ^ 2) + ∫ x, F.Z n x * f x ^ 2 := by
        rw [← integral_add h1 h2]; congr 1; funext x; simp [FinalStage.W]; ring
      rw [this]
      have h3 : ∫ x, F.Z n x * f x ^ 2 ≤ M * massSq f := by
        unfold massSq; rw [← integral_const_mul]
        refine integral_mono_ae h2 ?_ ?_
        swap
        · filter_upwards [hZM] with x hx
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
        have hc : HasCompactSupport (fun x => f x ^ 2) :=
          hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
        exact ((hf.1.continuous.pow 2).integrable_of_hasCompactSupport hc).const_mul M
      linarith) i
  have hWlow : ∀ i, kSq (F.W₀ n) i ≤ kSq (F.W n) i := fun i => by
    have := Budget.kSq_le_kSq_add_const (V := F.W₀ n) (W := F.W n) le_rfl (fun f hf => by
      have h1 := integrable_mul_sq_of_isPot hγ hW₀p hf
      have h2 := integrable_mul_sq_of_isPot hγ hZp hf
      have : ∫ x, F.W n x * f x ^ 2 = (∫ x, F.W₀ n x * f x ^ 2) + ∫ x, F.Z n x * f x ^ 2 := by
        rw [← integral_add h1 h2]; congr 1; funext x; simp [FinalStage.W]; ring
      rw [this]
      have : 0 ≤ ∫ x, F.Z n x * f x ^ 2 :=
        integral_nonneg fun x => mul_nonneg (hZ0 x) (sq_nonneg _)
      linarith) i
    simpa using this
  have hWtop : ∀ i, F.m + 1 ≤ i → kSq (F.W n) i < 1 := fun i hi => by
    refine lt_of_le_of_lt (kSq_antitone _ hi) (lt_of_le_of_lt (hWup _) ?_)
    have hb0 : kSq (F.W₀ n) (F.m + 1) = 0 := hback0
    rw [hb0, zero_add, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hM1
  -- the potential in final units has `m + 1` levels at or below `-1`
  have hk2 : ENNReal.ofReal (s ^ 2) = kSq (T.V n) (F.m + 1) := by
    rw [hsdef]
    unfold OptSeq.k momentum
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal
      (kSq_ne_top hγ hVadm (j := F.m + 1) (by omega) : kSq (T.V n) (F.m + 1) ≠ ⊤)
  have hV'dil : V' = dilate s⁻¹ (T.V n) := by
    rw [hV'def, F.V'_eq n]; funext x; simp only [rescale, dilate, zero_add]; rfl
  have hV'k : ∀ i, 1 ≤ i → i ≤ F.m + 1 → 1 ≤ kSq V' i := fun i hi1 hi => by
    rw [hV'dil, kSq_dilate (inv_pos.2 hs)]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (s⁻¹ ^ 2) * ENNReal.ofReal (s ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow,
            ENNReal.ofReal_one]
      _ ≤ _ := by rw [hk2]; gcongr; exact kSq_antitone _ hi
  -- `U` is admissible
  have hU0 : ∀ x, 0 ≤ F.U n x := fun x => by
    simp only [FinalStage.U, FinalStage.U₀, FinalStage.Z, Pi.sub_apply]
    by_cases hx : x ∈ F.Ω n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; linarith [min_le_left (V' x)
        ((2 * F.Df n x) ^ (1 / γ))]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  have hUm : Measurable (F.U n) := (hV'm.indicator (F.Ω_meas n)).sub hZm
  have hUne : ¬ F.U n =ᵐ[volume] 0 := by
    intro h0
    have hae : V' =ᵐ[volume] F.W n := by
      filter_upwards [h0] with x hx
      rw [← hsplit]; simp [hx]
    have h1 := hV'k (F.m + 1) (by omega) le_rfl
    rw [kSq_congr_ae hae] at h1
    exact absurd (hWtop (F.m + 1) le_rfl) (not_lt.2 h1)
  have hUadm : Admissible γ (F.U n) :=
    ⟨hUm, hU0, hmemLp_le _ hUm hU0 (Budget.U_le F n), hUne⟩
  -- no eigenvalue of `W` at `-1`, and the count
  have hgap : NoEigenAt (F.W n) 1 := fun i hi heq => by
    rw [one_pow, ENNReal.ofReal_one] at heq
    rcases le_or_gt (F.m + 1) i with h | h
    · exact absurd heq (hWtop i h).ne
    · have hm1 : 1 ≤ F.m := by omega
      have h4 := hback4 1 (by simpa [FinalStage.h] using hwin1 n) hm1
      have h5 : kSq (F.W₀ n) F.m ≤ kSq (F.W n) i :=
        (kSq_antitone _ (by omega : i ≤ F.m)).trans (hWlow i)
      have : ENNReal.ofReal 4 ≤ 1 := by
        rw [← heq]; simpa using h4.trans h5
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
      norm_num at this
  have hW₀int : Integrable (F.W₀ n) := by
    haveI : IsFiniteMeasure (volume.restrict (F.Ω n)ᶜ) :=
      isFiniteMeasure_restrict.2 (F.Ω_compl_bdd n).measure_lt_top.ne
    have h : IntegrableOn V' (F.Ω n)ᶜ :=
      (hV'p.restrict _).integrable (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    exact IntegrableOn.integrable_indicator h (F.Ω_meas n).compl
  have hW1 : Integrable (F.W n) := hW₀int.add (Budget.integrable_Z F n hγ1n)
  have hinert := bs_inertia_of_integrable hγ hWp hW1 hWm hW0 hUadm one_pos hgap
  rw [hsplit] at hinert
  have hleft : ((Finset.Icc 1 (F.m + 1) : Finset ℕ) : Set ℕ) ⊆
      {i : ℕ | 1 ≤ i ∧ ENNReal.ofReal ((1 : ℝ) ^ 2) ≤ kSq V' i} := fun i hi => by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi
    exact ⟨hi.1, by simpa using hV'k i hi.1 hi.2⟩
  have hright : {i : ℕ | 1 ≤ i ∧ ENNReal.ofReal ((1 : ℝ) ^ 2) < kSq (F.W n) i} ⊆
      ((Finset.Icc 1 F.m : Finset ℕ) : Set ℕ) := fun i hi => by
    simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq, one_pow, ENNReal.ofReal_one] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra h
    exact absurd hi.2 (not_lt.2 (hWtop i (by omega)).le)
  have h1 := Set.encard_le_encard hleft
  have h2 := Set.encard_le_encard hright
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc] at h1 h2
  simp only [add_tsub_cancel_right] at h1 h2
  have hcount : 1 ≤ count (bsBg (F.W n) (F.U n) 1) 1 := by
    by_contra hc
    push Not at hc
    have hc0 : count (bsBg (F.W n) (F.U n) 1) 1 = 0 := Order.lt_one_iff.1 hc
    rw [hc0, add_zero] at hinert
    have := h1.trans (hinert.le.trans h2)
    norm_cast at this
    omega
  -- an index with eigenvalue at least one, hence the top one
  have heig : 1 ≤ eig (bsBg (F.W n) (F.U n) 1) 1 := by
    have hne : {i : ℕ | 1 ≤ i ∧ (1 : ℝ) ≤ eig (bsBg (F.W n) (F.U n) 1) i}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      unfold count at hcount
      rw [hne, Set.encard_empty] at hcount
      exact absurd hcount (by norm_num)
    obtain ⟨i, hi1, hi⟩ := hne
    exact hi.trans (Budget.eig_le_eig_one _ hi1 (exists_finrank_of_eig_pos (lt_of_lt_of_le one_pos hi)))
  -- the strict budget with the single cell `U` at momentum one
  have hb := hbud Unit (fun _ => F.Ω n) (fun _ => F.U n) (fun _ => 1) (fun _ => F.Ω_meas n)
    (fun _ => le_rfl) (fun i i' h => absurd (Subsingleton.elim i i') h) (fun _ => hUm)
    (fun _ x => ⟨hU0 x, by
      by_cases hx : x ∈ F.Ω n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp [FinalStage.U, FinalStage.U₀, FinalStage.Z, Set.indicator_of_notMem hx]⟩)
    (fun _ => hwin1 n) (fun _ => heig)
  have ha : ∀ i : Fin F.q, F.a n i = 1 := fun i => by
    have hi : (i : ℕ) = 0 := by have := i.2; omega
    unfold FinalStage.a; rw [hi, add_zero]; exact div_self hs.ne'
  simp only [Finset.univ_unique, Finset.sum_singleton, one_rpow, mul_one] at hb
  rw [Finset.sum_congr rfl fun i _ => by rw [ha i, one_rpow], Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hq] at hb
  simp only [one_smul] at hb
  -- strict increase: `L₁ < L_j`, so `α < 1`
  have hLt : L j γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (L_one_ne_top hγ))
      (L_le_mul j hγ)
  have hstrict : L 1 γ < L j γ := lt_of_le_of_lt (Budget.L_one_le (by omega)) (T.strict n)
  have hlt : L1 γ < (L j γ).toReal := (ENNReal.toReal_lt_toReal (L_one_ne_top hγ) hLt).2 hstrict
  have hL1 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hLr : 0 < (L j γ).toReal := lt_of_le_of_lt hL1 hlt
  have hα : (L1 γ / (L j γ).toReal) ^ (1 / γ) < 1 :=
    rpow_lt_one (div_nonneg hL1 hLr.le) ((div_lt_one hLr).2 hlt) (by positivity)
  have : 0 < γ * (1 - (L1 γ / (L j γ).toReal) ^ (1 / γ)) := mul_pos hγ (by linarith)
  linarith

end LTFixedRank
