import LTFixedRank.Shallow.Setup
import LTFixedRank.Shallow.Budget.Core
import LTFixedRank.Analysis.RankOne

/-!
# Elementary facts about the final stage used by the budget

Monotonicity of `L_j` and of the momenta, positivity of `k_{m+1}`, and the signs of `V'`, `D_f`,
`Z` and `U ≤ V'` in final units.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace Budget

theorem L_one_le {γ : ℝ} {j : ℕ} (hj : 1 ≤ j) : L 1 γ ≤ L j γ :=
  iSup₂_mono fun _ _ => ENNReal.div_le_div_right
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hj)) _

theorem momentum_nonneg (V : Plane → ℝ) (i : ℕ) : 0 ≤ momentum V i := Real.sqrt_nonneg _

theorem momentum_anti {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) {i i' : ℕ}
    (hi : 1 ≤ i) (hii' : i ≤ i') : momentum V i' ≤ momentum V i :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono (kSq_ne_top hγ hV hi) (kSq_antitone V hii'))

theorem momentum_pos {γ : ℝ} (hγ : 0 < γ) (O : Optimizer j γ) {i : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) : 0 < momentum O.V i := by
  unfold momentum
  refine Real.sqrt_pos.2 (ENNReal.toReal_pos ?_ (kSq_ne_top hγ O.admissible hi))
  exact (lt_of_lt_of_le O.top_pos (kSq_antitone O.V hij)).ne'

variable (F : FinalStage T)

theorem V'_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq n]; unfold rescale
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

theorem Df_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Df n x := by
  unfold FinalStage.Df
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem Z_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Z n x := by
  unfold FinalStage.Z
  refine Set.indicator_nonneg (fun x _ => le_min (V'_nonneg F n x) ?_) x
  exact rpow_nonneg (mul_nonneg zero_le_two (Df_nonneg F n x)) _

theorem U_le (n : ℕ) (x : Plane) : F.U n x ≤ F.V' n x := by
  have h1 : F.U₀ n x ≤ F.V' n x := by
    unfold FinalStage.U₀
    by_cases hx : x ∈ F.Ω n
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact V'_nonneg F n x
  simp only [FinalStage.U, Pi.sub_apply]
  linarith [Z_nonneg F n x]

theorem k_pos (n : ℕ) : 0 < T.k n (F.m + 1) :=
  momentum_pos (T.γ_pos n) (T.opt n) (by omega) (by have := F.m_add_q; have := F.one_le_q; omega)


theorem min_le_rpow_mul {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ a ^ (1 - t) * b ^ t := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    calc a = a ^ (1 - t) * a ^ t := by
          rw [← rpow_add' ha (by norm_num), sub_add_cancel, rpow_one]
      _ ≤ a ^ (1 - t) * b ^ t :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow ha h ht0) (rpow_nonneg ha _)
  · rw [min_eq_right h]
    calc b = b ^ (1 - t) * b ^ t := by
          rw [← rpow_add' hb (by norm_num), sub_add_cancel, rpow_one]
      _ ≤ a ^ (1 - t) * b ^ t :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hb h (by linarith)) (rpow_nonneg hb _)

theorem measurable_V' (n : ℕ) : Measurable (F.V' n) := by
  rw [F.V'_eq n]; exact Budget.measurable_rescale' (T.opt n).admissible.1 _

theorem memLp_V' (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
  rw [F.V'_eq n]
  exact Budget.memLp_rescale (T.opt n).admissible.2.2.1 (T.opt n).admissible.1 (k_pos F n)

theorem measurable_Df (n : ℕ) : Measurable (F.Df n) :=
  Budget.measurable_densAt (T.el n) _ _

theorem measurable_Z (n : ℕ) : Measurable (F.Z n) := by
  unfold FinalStage.Z
  exact ((measurable_V' F n).min ((measurable_const.mul (measurable_Df F n)).pow_const _)).indicator
    (F.Ω_meas n)

theorem integrable_Df (n : ℕ) : Integrable (F.Df n) := by
  unfold FinalStage.Df
  refine integrable_finsetSum _ fun i _ => ?_
  split_ifs
  · set c := T.k n (F.m + 1) ^ (-T.γ n) *
      (Real.sqrt ((T.el n).w i * T.γ n / (Exps.p (T.γ n) * (L j (T.γ n)).toReal)) *
        (T.el n).κ i ^ (T.γ n - 1))
    have h2 : MemLp (fun x => toL2 ((T.el n).e i) ((T.k n (F.m + 1))⁻¹ • x)) 2 :=
      Budget.memLp_comp_smul (Lp.memLp _) (Lp.stronglyMeasurable _).measurable
        (inv_pos.2 (k_pos F n))
    refine (h2.integrable_sq.const_mul (c ^ 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [FinalStage.field, elField, c]; ring
  · exact integrable_zero _ _ _

/-- The absorbed part `Z ≤ V'^{1-γ²} (2 D_f)^γ` is integrable (Hölder with `V' ∈ L^p` and
`D_f ∈ L¹`). -/
theorem integrable_Z (n : ℕ) (hγ1 : T.γ n < 1) : Integrable (F.Z n) := by
  set γ := T.γ n with hγdef
  have hγ := T.γ_pos n
  have hV'0 := V'_nonneg F n
  have hD0 := Df_nonneg F n
  have hA : MemLp (fun x => ‖F.V' n x‖ ^ (ENNReal.ofReal (1 - γ ^ 2)).toReal)
      (ENNReal.ofReal (1 / (1 - γ))) := by
    have h := (memLp_V' F n).norm_rpow_div (ENNReal.ofReal (1 - γ ^ 2))
    have he : ENNReal.ofReal (1 + γ) / ENNReal.ofReal (1 - γ ^ 2) =
        ENNReal.ofReal (1 / (1 - γ)) := by
      rw [← ENNReal.ofReal_div_of_pos (by nlinarith)]
      congr 1
      have : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
      rw [this]; field_simp; try exact div_self (by linarith)
    rwa [he] at h
  have hB : MemLp (fun x => ‖2 * F.Df n x‖ ^ (ENNReal.ofReal γ).toReal)
      (ENNReal.ofReal (1 / γ)) := by
    have h1 : MemLp (fun x => 2 * F.Df n x) 1 :=
      memLp_one_iff_integrable.2 ((integrable_Df F n).const_mul 2)
    have h := h1.norm_rpow_div (ENNReal.ofReal γ)
    rwa [one_div, ← ENNReal.ofReal_inv_of_pos hγ, ← one_div] at h
  have hpq : (1 / (1 - γ)).HolderConjugate (1 / γ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [inv_div, inv_div, div_one, div_one]; ring
  haveI : ENNReal.HolderTriple (ENNReal.ofReal (1 / (1 - γ))) (ENNReal.ofReal (1 / γ)) 1 :=
    hpq.ennrealOfReal
  have hint := hA.integrable_mul hB
  refine hint.mono' (measurable_Z F n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [ENNReal.toReal_ofReal (by nlinarith), ENNReal.toReal_ofReal hγ.le]
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (hV'0 x),
    abs_of_nonneg (mul_nonneg zero_le_two (hD0 x))]
  have hZ0 := Z_nonneg F n x
  rw [abs_of_nonneg hZ0]
  unfold FinalStage.Z
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx]
    have hb : 0 ≤ (2 * F.Df n x) ^ (1 / γ) := rpow_nonneg (mul_nonneg zero_le_two (hD0 x)) _
    refine (min_le_rpow_mul (hV'0 x) hb (sq_nonneg γ) (by nlinarith)).trans (le_of_eq ?_)
    rw [← rpow_mul (mul_nonneg zero_le_two (hD0 x)), show 1 / γ * γ ^ 2 = γ by field_simp]
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (rpow_nonneg (hV'0 x) _) (rpow_nonneg (mul_nonneg zero_le_two (hD0 x)) _)

end Budget

end LTFixedRank
