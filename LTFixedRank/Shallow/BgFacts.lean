import LTFixedRank.Shallow.Blocks.Defs
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Spectral.Resolvent.AEInvariance

/-!
# Facts on the full shallow background

Measurability, nonnegativity, integrability and `Lᵖ` bounds of the full background
`𝒲 = C.bg n ≤ V'`, the boundedness of its resolvent kernel, and `bg_kernel_bounds`: on the
shallow window `-u²` is not an eigenvalue of `-Δ - 𝒲` and `0 ≤ Γ_u^𝒲 ≤ 2 G_u` on `Ω²`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-! ### Elementary facts on the final-stage potentials (local copies) -/

namespace FinalStage

variable (F : FinalStage T)

private theorem V'_measurable (n : ℕ) : Measurable (F.V' n) := by
  have hV := (T.opt n).admissible.1
  rw [F.V'_eq n]
  unfold rescale
  exact measurable_const.mul (hV.comp (measurable_const_add 0 |>.comp (measurable_const_smul _)))

private theorem V'_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq n]
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

private theorem V'_memLp (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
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

private theorem field_measurable (n : ℕ) (i : Fin (T.el n).M) : Measurable (F.field n i) := by
  unfold field elField
  have h := (Lp.stronglyMeasurable (toL2 ((T.el n).e i))).measurable
  exact measurable_const.mul (measurable_const.mul (h.comp (measurable_const_smul _)))

private theorem Df_measurable (n : ℕ) : Measurable (F.Df n) := by
  unfold Df
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (F.field_measurable n i).pow_const 2
  · exact measurable_const

private theorem Df_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Df n x := by
  unfold Df
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private theorem Z_measurable (n : ℕ) : Measurable (F.Z n) := by
  unfold Z
  refine Measurable.indicator ?_ (F.Ω_meas n)
  exact (F.V'_measurable n).min ((measurable_const.mul (F.Df_measurable n)).pow_const _)

private theorem Z_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Z n x := by
  unfold Z
  refine Set.indicator_nonneg (fun y _ => le_min (F.V'_nonneg n y) ?_) x
  exact Real.rpow_nonneg (mul_nonneg zero_le_two (F.Df_nonneg n y)) _

private theorem Z_le_U₀ (n : ℕ) (x : Plane) : F.Z n x ≤ F.U₀ n x := by
  unfold Z U₀
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx]; exact min_le_left _ _
  · simp only [Set.indicator_of_notMem hx, le_refl]

private theorem W₀_measurable (n : ℕ) : Measurable (F.W₀ n) :=
  (F.V'_measurable n).indicator (F.Ω_meas n).compl

private theorem W₀_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.W₀ n x :=
  Set.indicator_nonneg (fun y _ => F.V'_nonneg n y) x

private theorem U_measurable (n : ℕ) : Measurable (F.U n) :=
  ((F.V'_measurable n).indicator (F.Ω_meas n)).sub (F.Z_measurable n)

private theorem U_nonneg' (n : ℕ) (x : Plane) : 0 ≤ F.U n x :=
  sub_nonneg.2 (F.Z_le_U₀ n x)

private theorem U_le_V' (n : ℕ) (x : Plane) : F.U n x ≤ F.V' n x := by
  have h1 := F.Z_nonneg n x
  have h2 : F.U₀ n x ≤ F.V' n x := by
    unfold U₀
    by_cases hx : x ∈ F.Ω n
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, F.V'_nonneg n x]
  show F.U₀ n x - F.Z n x ≤ F.V' n x
  linarith

end FinalStage

namespace ShallowCells

variable {F : FinalStage T} (C : ShallowCells F)

private theorem Y_measurable (n : ℕ) (i : Fin F.q) : Measurable (C.Y n i) := by
  rw [C.Y_eq n i]
  exact (F.U_measurable n).indicator (isClosed_closedBall.measurableSet.inter (F.Ω_meas n))

private theorem Y_nonneg (n : ℕ) (i : Fin F.q) (x : Plane) : 0 ≤ C.Y n i x := by
  rw [C.Y_eq n i]; exact Set.indicator_nonneg (fun y _ => F.U_nonneg' n y) x

end ShallowCells



private theorem qmp_smul_fr {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : Plane => c • x) volume volume :=
  ⟨(measurable_const_smul c).aemeasurable, by
    rw [Measure.map_addHaar_smul volume hc]; exact Measure.smul_absolutelyContinuous⟩

private theorem ae_comp_smul_fr {c : ℝ} (hc : c ≠ 0) {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (c • x) :=
  QuasiMeasurePreserving.ae (qmp_smul_fr hc) h

private theorem memLp_comp_smul_fr {c : ℝ} (hc : c ≠ 0) {f : Plane → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp (fun x => f (c • x)) p volume := by
  have : MemLp f p (Measure.map (fun x : Plane => c • x) volume) := by
    rw [Measure.map_addHaar_smul volume hc]
    exact hf.smul_measure (by simp)
  exact this.comp_of_map (measurable_const_smul c).aemeasurable


private theorem integrable_exp_neg_norm_fr {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-(c * ‖x‖))) volume := by
  have := (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun y : ℝ => Real.exp (-(c * y)))).2
  apply this
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c) (by norm_num)
    one_pos hc
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp [Real.rpow_one, smul_eq_mul, neg_mul]


private theorem kSq_one_ne_top_fr (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_fr (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_fr (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem k_top_pos_fr (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (kSq_one_ne_top_fr n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

namespace FinalStage

private theorem one_le_j_fr (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

variable (F : FinalStage T)

private theorem unit_pos_fr (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (k_top_pos_fr n F.one_le_j_fr).trans_le
    (k_anti_fr n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

private theorem V'_apply_fr (n : ℕ) (x : Plane) :
    F.V' n x = (T.k n (F.m + 1))⁻¹ ^ 2 * T.V n ((T.k n (F.m + 1))⁻¹ • x) := by
  rw [F.V'_eq n, rescale, zero_add]

private theorem V'_integrable_bdd_fr (n : ℕ) :
    Integrable (F.V' n) ∧ ∃ M : ℝ, ∀ᵐ x ∂volume, F.V' n x ≤ M := by
  obtain ⟨c, K, hc, hdec⟩ := optimizer_bounded_decay (T.γ_pos n) F.one_le_j_fr (T.opt n)
  have hs := inv_ne_zero (F.unit_pos_fr n).ne'
  have hint : Integrable (T.V n) := by
    refine Integrable.mono' ((integrable_exp_neg_norm_fr hc).const_mul K)
      (T.opt n).admissible.1.aestronglyMeasurable ?_
    filter_upwards [hdec] with x hx
    show ‖(T.opt n).V x‖ ≤ _
    rw [Real.norm_of_nonneg ((T.opt n).admissible.2.1 x)]
    exact hx
  have : F.V' n = fun x => (T.k n (F.m + 1))⁻¹ ^ 2 * T.V n ((T.k n (F.m + 1))⁻¹ • x) :=
    funext (F.V'_apply_fr n)
  refine ⟨?_, (T.k n (F.m + 1))⁻¹ ^ 2 * max K 0, ?_⟩
  · rw [this]; exact (hint.comp_smul hs).const_mul _
  · filter_upwards [ae_comp_smul_fr hs hdec] with x hx
    rw [this]
    refine mul_le_mul_of_nonneg_left (hx.trans ?_) (by positivity)
    calc K * Real.exp (-(c * ‖_‖)) ≤ max K 0 * Real.exp (-(c * ‖((T.k n (F.m + 1))⁻¹ • x)‖)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max K 0 * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (by have := norm_nonneg ((T.k n (F.m + 1))⁻¹ • x); nlinarith))
          (le_max_right _ _)
      _ = max K 0 := mul_one _

private theorem Z_le_fr (n : ℕ) (x : Plane) : F.Z n x ≤ F.U₀ n x := by
  unfold Z U₀
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private theorem U_le_fr (n : ℕ) (x : Plane) : F.U n x ≤ F.U₀ n x := by
  have := F.Z_nonneg n x; simp only [U, Pi.sub_apply]; linarith

private theorem U₀_le_fr (n : ℕ) (x : Plane) : F.U₀ n x ≤ F.V' n x := by
  unfold U₀
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x

private theorem U_eq_zero_fr (n : ℕ) {x : Plane} (hx : x ∉ F.Ω n) : F.U n x = 0 := by
  simp [U, U₀, Z, Set.indicator_of_notMem hx]

private theorem W₀_add_U₀_fr (n : ℕ) : F.W₀ n + F.U₀ n = F.V' n :=
  Set.indicator_compl_add_self _ _

end FinalStage

namespace ShallowCells

variable {F : FinalStage T} (C : ShallowCells F)

private theorem Y_le_fr (n : ℕ) (i : Fin F.q) (x : Plane) : C.Y n i x ≤ F.U n x := by
  rw [C.Y_eq]; exact Set.indicator_le_self' (fun x _ => (F.U_nonneg' n x)) x

private theorem Y_eq_zero_of_notMem_fr (n : ℕ) (i : Fin F.q) {x : Plane} (hx : x ∉ F.Ω n) :
    C.Y n i x = 0 := by
  rw [C.Y_eq]
  exact Set.indicator_of_notMem (s := closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
    (fun h => hx h.2) _

private theorem sum_Y_le_fr (n : ℕ) (x : Plane) : ∑ i, C.Y n i x ≤ F.U n x := by
  by_cases h : ∃ i, x ∈ closedBall (C.x n i) (2 * C.rad n)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
    · exact C.Y_le_fr n i x
    · rw [C.Y_eq]
      exact Set.indicator_of_notMem (s := closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n)
        (fun hm => Set.disjoint_left.1 (C.disjoint n hk) hm.1 hi) _
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => by
      rw [C.Y_eq]
      exact Set.indicator_of_notMem (s := closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
        (fun hm => h i hm.1) _]
    exact F.U_nonneg' n x

/-- The residual `Z₀ = U - Σ Y_i`. -/
private def Z₀_fr (n : ℕ) : Plane → ℝ := F.U n - ∑ i, C.Y n i

/-- The addition `T = Z + Z₀` to the compact background, `𝒲 = W₀ + T`. -/
private def addT_fr (n : ℕ) : Plane → ℝ := F.Z n + C.Z₀_fr n

private theorem bg_eq_fr (n : ℕ) : C.bg n = F.W₀ n + C.addT_fr n := by
  simp only [bg, FinalStage.W, addT_fr, Z₀_fr]; abel

private theorem Z₀_nonneg_fr (n : ℕ) (x : Plane) : 0 ≤ C.Z₀_fr n x := by
  have := C.sum_Y_le_fr n x; simp only [Z₀_fr, Pi.sub_apply, Finset.sum_apply]; linarith

private theorem addT_nonneg_fr (n : ℕ) (x : Plane) : 0 ≤ C.addT_fr n x :=
  add_nonneg (F.Z_nonneg n x) (C.Z₀_nonneg_fr n x)

private theorem addT_le_fr (n : ℕ) (x : Plane) : C.addT_fr n x ≤ F.U₀ n x := by
  have := C.Y_nonneg n; have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => this i x
  simp only [addT_fr, Z₀_fr, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, FinalStage.U]
  linarith

private theorem addT_eq_zero_fr (n : ℕ) {x : Plane} (hx : x ∉ F.Ω n) : C.addT_fr n x = 0 := by
  simp [addT_fr, Z₀_fr, F.U_eq_zero_fr n hx, C.Y_eq_zero_of_notMem_fr n _ hx, FinalStage.Z,
    Set.indicator_of_notMem hx]

private theorem Z₀_measurable_fr (n : ℕ) : Measurable (C.Z₀_fr n) := by
  unfold Z₀_fr
  have : (∑ i, C.Y n i) = fun a => ∑ i, C.Y n i a := by ext; simp
  rw [this]
  exact (F.U_measurable n).sub (Finset.measurable_sum Finset.univ fun i _ => C.Y_measurable n i)

private theorem addT_measurable_fr (n : ℕ) : Measurable (C.addT_fr n) :=
  (F.Z_measurable n).add (C.Z₀_measurable_fr n)

private theorem W₀_measurable_fr (n : ℕ) : Measurable (F.W₀ n) :=
  (F.V'_measurable n).indicator (F.Ω_meas n).compl

private theorem bg_measurable_fr (n : ℕ) : Measurable (C.bg n) := by
  rw [C.bg_eq_fr]; exact (W₀_measurable_fr n).add (C.addT_measurable_fr n)

private theorem bg_nonneg_fr (n : ℕ) (x : Plane) : 0 ≤ C.bg n x := by
  rw [C.bg_eq_fr]
  exact add_nonneg (Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x) (C.addT_nonneg_fr n x)

private theorem bg_le_fr (n : ℕ) (x : Plane) : C.bg n x ≤ F.V' n x := by
  rw [C.bg_eq_fr, ← F.W₀_add_U₀_fr n]
  simp only [Pi.add_apply]
  linarith [C.addT_le_fr n x]

private theorem bg_add_sum_Y_fr (n : ℕ) : C.bg n + ∑ i, C.Y n i = F.V' n := by
  rw [← F.W₀_add_U₀_fr n]
  simp only [bg, FinalStage.W, FinalStage.U]; abel

end ShallowCells

private theorem eventually_gamma_le_fr (T : OptSeq j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ ε :=
  T.γ_lim (Iic_mem_nhds hε)

namespace FinalStage

variable (F : FinalStage T)

/-- Measurable functions between `0` and `V'` are integrable, bounded, and in `L²` and `Lᵖ`. -/
private theorem dominated_fr {f : Plane → ℝ} (n : ℕ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ F.V' n x) :
    Integrable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, f x ≤ M) ∧ MemLp f 2 ∧
      MemLp f (ENNReal.ofReal (1 + T.γ n)) := by
  obtain ⟨hVi, M, hM⟩ := F.V'_integrable_bdd_fr n
  have hnorm : ∀ x, ‖f x‖ ≤ ‖F.V' n x‖ := fun x => by
    rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg (F.V'_nonneg n x)]; exact hle x
  have hfi : Integrable f := hVi.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  have hbd : ∀ᵐ x ∂volume, f x ≤ max M 0 := by
    filter_upwards [hM] with x hx using (hle x).trans (hx.trans (le_max_left _ _))
  refine ⟨hfi, ⟨max M 0, le_max_right _ _, hbd⟩, ?_,
    (F.V'_memLp n).mono hf.aestronglyMeasurable (Eventually.of_forall hnorm)⟩
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine (hfi.const_mul (max M 0)).mono' (hf.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hbd] with x hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (h0 x)]
  nlinarith [h0 x]

private theorem h_pos_fr (n : ℕ) : 0 < F.h n :=
  div_pos (k_top_pos_fr n F.one_le_j_fr) (F.unit_pos_fr n)

private theorem gamma_log_inv_h_fr : IsO1 fun n => T.γ n * Real.log (1 / F.h n) := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (1 / F.h n) =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos_fr n), one_div, Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this


private theorem exp_neg_le_of_gamma_fr {b γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (h : γ ≤ ε * b) : Real.exp (-(b / γ)) ≤ ε := by
  have h1 : b / γ < Real.exp (b / γ) := by linarith [Real.add_one_le_exp (b / γ)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε]
  refine le_trans ?_ h1.le
  rw [le_div_iff₀ hγ, inv_mul_eq_div, div_le_iff₀ hε]; linarith

/-- `e^{-b/γ} / u² → 0` uniformly on the window. -/
private theorem eventually_exp_div_sq_le_fr {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      Real.exp (-(b / T.γ n)) / u ^ 2 ≤ ε := by
  have hlog := (isO1_iff.1 F.gamma_log_inv_h_fr) (b / 16) (by positivity)
  filter_upwards [hlog, eventually_gamma_le_fr T (show 0 < (b / 8) ^ 2 by positivity),
    eventually_gamma_le_fr T (show 0 < ε / 4 * (b / 2) by positivity)] with n hl hg1 hg2 u hu
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set h := F.h n
  have hh : 0 < h := F.h_pos_fr n
  have hl' : Real.log (1 / h) ≤ b / (16 * γ) := by
    have := (abs_lt.1 hl).2
    rw [le_div_iff₀ (by positivity)]; linarith
  set t := γ ^ (-(1 / 2 : ℝ))
  have ht : t = (Real.sqrt γ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hγ.le]
  have hsq : Real.sqrt γ ≤ b / 8 := by
    rw [Real.sqrt_le_left (by positivity)]; exact hg1
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have ht2 : 2 * t ≤ b / (4 * γ) := by
    rw [ht, le_div_iff₀ (by positivity)]
    have : (Real.sqrt γ)⁻¹ * γ = Real.sqrt γ := by
      field_simp; rw [Real.sq_sqrt hγ.le]
    nlinarith
  have hu0 : h ^ 2 * Real.exp (-t) / 2 ≤ u := hu.1
  have hpos : 0 < h ^ 2 * Real.exp (-t) / 2 := by positivity
  have hu2 : (h ^ 2 * Real.exp (-t) / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hpos.le hu0 2
  have hh4 : (h ^ 4)⁻¹ ≤ Real.exp (b / (4 * γ)) := by
    have : (h ^ 4)⁻¹ = Real.exp (((4 : ℕ) : ℝ) * Real.log (1 / h)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]; field_simp
    rw [this, Real.exp_le_exp]
    have : b / (4 * γ) = 4 * (b / (16 * γ)) := by field_simp; ring
    rw [this]; push_cast; linarith
  have hfin := exp_neg_le_of_gamma_fr (b := b / 2) hγ (by positivity : 0 < ε / 4) hg2
  calc Real.exp (-(b / γ)) / u ^ 2 ≤ Real.exp (-(b / γ)) / (h ^ 2 * Real.exp (-t) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hu2
    _ = 4 * (Real.exp (-(b / γ)) * Real.exp (2 * t) * (h ^ 4)⁻¹) := by
        rw [show Real.exp (2 * t) = (Real.exp (-t) ^ 2)⁻¹ by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf]
        field_simp; norm_num
    _ ≤ 4 * (Real.exp (-(b / γ)) * Real.exp (b / (4 * γ)) * Real.exp (b / (4 * γ))) := by
        gcongr
    _ = 4 * Real.exp (-(b / 2 / γ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; field_simp; ring
    _ ≤ 4 * (ε / 4) := by gcongr
    _ = ε := by ring

private theorem window_pos_fr {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

/-- The compact background has no eigenvalue in `(-4u², 0)` on the window. -/
private theorem W₀_gap_fr {n : ℕ}
    (hbg : kSq (F.W₀ n) (F.m + 1) = 0 ∧ ∀ u ∈ shallowWindow (T.γ n) (F.h n), 1 ≤ F.m →
      ENNReal.ofReal (4 * u ^ 2) ≤ kSq (F.W₀ n) F.m)
    {u : ℝ} (hu : u ∈ shallowWindow (T.γ n) (F.h n)) :
    ∀ i, 1 ≤ i → kSq (F.W₀ n) i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq (F.W₀ n) i := by
  intro i hi
  rcases le_or_gt i F.m with him | him
  · exact Or.inr ((hbg.2 u hu (by omega)).trans (kSq_antitone _ him))
  · exact Or.inl (le_antisymm (hbg.1 ▸ kSq_antitone _ (by omega : F.m + 1 ≤ i)) bot_le)

private theorem noEigenAt_of_gap_fr {W : Plane → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∀ i, 1 ≤ i → kSq W i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W i) : NoEigenAt W u := by
  intro i hi heq
  rcases h i hi with h0 | h4
  · rw [h0] at heq
    have := (ENNReal.ofReal_eq_zero.1 heq.symm)
    nlinarith
  · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    nlinarith

end FinalStage

private theorem ofReal_one_add_one_fr : ENNReal.ofReal (1 + 1) = 2 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat]

/-- The background kernel on the window: no eigenvalue at `-u²` and `0 ≤ Γ_u^𝒲 ≤ 2 G_u` on
`Ω²`. -/
theorem bg_kernel_bounds {F : FinalStage T} (C : ShallowCells F) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), NoEigenAt (C.bg n) u ∧
      ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        0 ≤ resolventKernel (C.bg n) u p.1 p.2 ∧
          resolventKernel (C.bg n) u p.1 p.2 ≤ 2 * freeKernel u (p.1 - p.2) := by
  obtain ⟨δ, hδ, C', hC', hadd⟩ := resolventKernel_add_le (γ := 1) one_pos (C := 2) two_pos
  obtain ⟨cs, Cs, hcs, hscr⟩ := F.screen
  obtain ⟨⟨cz, hcz, hZ⟩, -⟩ := ShallowCells.absorbed_screen_ae F
  obtain ⟨b, b', hb, hb', hres⟩ := C.residual
  set ε := min δ (1 / C') / 3 with hεdef
  have hε : 0 < ε := by positivity
  have e1 : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(cz / T.γ n)) ≤ ε := by
    filter_upwards [eventually_gamma_le_fr T (show 0 < ε * cz by positivity)] with n hn
    exact FinalStage.exp_neg_le_of_gamma_fr (T.γ_pos n) hε hn
  have e2 : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(b' / T.γ n)) ≤ ε := by
    filter_upwards [eventually_gamma_le_fr T (show 0 < ε * b' by positivity)] with n hn
    exact FinalStage.exp_neg_le_of_gamma_fr (T.γ_pos n) hε hn
  filter_upwards [F.background, hscr, hZ, hres, e1, e2, F.eventually_exp_div_sq_le_fr hb hε]
    with n hbg hsc hZn hresn h1 h2 h3 u hu
  have hu0 : 0 < u := FinalStage.window_pos_fr (F.h_pos_fr n) hu
  have hgap := F.W₀_gap_fr hbg hu
  have hW₀ := F.dominated_fr n (F.W₀_measurable n)
    (fun x => Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x)
    (fun x => Set.indicator_le_self' (fun x _ => F.V'_nonneg n x) x)
  have hWm : MemLp (F.W₀ n) (ENNReal.ofReal (1 + 1)) := by
    rw [ofReal_one_add_one_fr]; exact hW₀.2.2.1
  have hnorm := norm_resolvent_le_of_gap one_pos hWm (F.W₀_measurable n)
    (fun x => Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x) hu0 hgap
  have hT := F.dominated_fr n (C.addT_measurable_fr n) (C.addT_nonneg_fr n)
    (fun x => (C.addT_le_fr n x).trans (F.U₀_le_fr n x))
  have hZd := F.dominated_fr n (F.Z_measurable n) (F.Z_nonneg n)
    (fun x => (F.Z_le_fr n x).trans (F.U₀_le_fr n x))
  have hZ₀d := F.dominated_fr n (C.Z₀_measurable_fr n) (C.Z₀_nonneg_fr n)
    (fun x => by
      have := C.Y_nonneg n; have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => this i x
      simp only [ShallowCells.Z₀_fr, Pi.sub_apply, Finset.sum_apply]
      linarith [F.U_le_fr n x, F.U₀_le_fr n x])
  obtain ⟨MZ0, hMZ0, hZint⟩ := hZn u hu
  set MZ := max MZ0 0
  have hMZ : ∀ᵐ x ∂volume, F.Z n x ≤ MZ := by
    filter_upwards [hMZ0] with x hx using hx.trans (le_max_left _ _)
  have hZintR : (∫ x, F.Z n x) + (u ^ 2)⁻¹ * MZ ≤ Real.exp (-Real.exp (cz / T.γ n)) := by
    have hfin : ∫⁻ x, ENNReal.ofReal (F.Z n x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hZint)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZint
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.exp_pos (-Real.exp (cz / T.γ n))).le,
      ENNReal.toReal_ofReal', ← integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (F.Z_nonneg n)) (F.Z_measurable n).aestronglyMeasurable] at h
    have hu2 : 0 < (u ^ 2)⁻¹ := by have := hu0; positivity
    have : max ((u ^ 2)⁻¹ * MZ0) 0 = (u ^ 2)⁻¹ * MZ := by
      simp only [MZ]
      rcases le_total MZ0 0 with hm | hm
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hu2.le hm), max_eq_right hm, mul_zero]
      · rw [max_eq_left (mul_nonneg hu2.le hm), max_eq_left hm]
    rw [this] at h
    exact h
  have hscW : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      0 ≤ resolventKernel (F.W₀ n) u p.1 p.2 ∧
        resolventKernel (F.W₀ n) u p.1 p.2 ≤ freeKernel u (p.1 - p.2) := by
    filter_upwards [show ScreenOut _ _ _ _ _ _ _ from hsc u hu] with p hp hp1 hp2
    obtain ⟨k1, k2, -, -⟩ := hp hp1 hp2
    have hK := besselK0_nonneg (u * ‖p.1 - p.2‖)
    have hπ := Real.pi_pos
    refine ⟨?_, ?_⟩
    · have : 0 ≤ 2 * Real.pi * resolventKernel (F.W₀ n) u p.1 p.2 :=
        (by positivity : 0 ≤ cs * _).trans k1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    · unfold freeKernel
      rw [le_inv_mul_iff₀ (by positivity)]; exact k2
  set e := Real.exp (-(b / T.γ n))
  have hTle : ∀ᵐ x ∂volume, C.addT_fr n x ≤ MZ + e := by
    filter_upwards [hMZ, hresn.1] with x hx hr
    have := hr
    simp only [ShallowCells.addT_fr, ShallowCells.Z₀_fr, Pi.add_apply, Pi.sub_apply,
      Finset.sum_apply]
    linarith
  have he0 : 0 ≤ MZ + e := add_nonneg (le_max_right _ _) (Real.exp_pos _).le
  set Tc : Plane → ℝ := fun x => min (C.addT_fr n x) (MZ + e)
  have hTc : Tc =ᵐ[volume] C.addT_fr n := by
    filter_upwards [hTle] with x hx using min_eq_left hx
  have hTcint : ∫ x, Tc x = ∫ x, C.addT_fr n x := integral_congr_ae hTc
  have hbgc : F.W₀ n + Tc =ᵐ[volume] C.bg n := by
    rw [C.bg_eq_fr]
    filter_upwards [hTc] with x hx
    simp only [Pi.add_apply, hx]
  have hintT : ∫ x, C.addT_fr n x = (∫ x, F.Z n x) + ∫ x, (F.U n x - ∑ i, C.Y n i x) := by
    rw [← integral_add hZd.1 (by
      refine hZ₀d.1.congr (Eventually.of_forall fun x => ?_)
      simp [ShallowCells.Z₀_fr, Finset.sum_apply])]
    congr 1; ext x
    simp [ShallowCells.addT_fr, ShallowCells.Z₀_fr, Finset.sum_apply]
  have hzz : Real.exp (-Real.exp (cz / T.γ n)) ≤ Real.exp (-(cz / T.γ n)) :=
    Real.exp_le_exp.2 (neg_le_neg (by linarith [Real.add_one_le_exp (cz / T.γ n)]))
  have hd : (∫ x, C.addT_fr n x) + (MZ + e) / u ^ 2 ≤ 3 * ε := by
    rw [hintT, add_div]
    have : ∫ x, (F.U n x - ∑ i, C.Y n i x) ≤ Real.exp (-(b' / T.γ n)) := by
      have hi : Integrable (fun x => F.U n x - ∑ i, C.Y n i x) :=
        hZ₀d.1.congr (Eventually.of_forall fun x => by simp [ShallowCells.Z₀_fr, Finset.sum_apply])
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by
        simpa [ShallowCells.Z₀_fr, Finset.sum_apply] using C.Z₀_nonneg_fr n x)
        hi.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hresn.2
    have h3' := h3 u hu
    have : (∫ x, F.Z n x) + MZ / u ^ 2 = (∫ x, F.Z n x) + (u ^ 2)⁻¹ * MZ := by ring
    linarith [hZintR]
  have h3ε : 3 * ε = min δ (1 / C') := by rw [hεdef]; ring
  obtain ⟨hne, hdiff, hmono⟩ := hadd (F.W₀ n) Tc (F.Ω n) u (MZ + e) hWm hW₀.1
    (F.W₀_measurable n)
    (fun x => Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x) (F.Ω_meas n)
    ((C.addT_measurable_fr n).min measurable_const)
    (fun x => le_min (C.addT_nonneg_fr n x) he0)
    (fun x hx => by simp only [Tc, C.addT_eq_zero_fr n hx]; exact min_eq_left he0)
    (fun x => min_le_right _ _) (hT.1.congr hTc.symm) hu0
    (FinalStage.noEigenAt_of_gap_fr hu0 hgap) (by linarith)
    (by
      filter_upwards [hscW] with p hp hp1 hp2
      obtain ⟨k1, k2⟩ := hp hp1 hp2
      rw [abs_of_nonneg k1]; linarith [freeKernel_nonneg u (p.1 - p.2)])
    (hTcint ▸ hd.trans (h3ε ▸ min_le_left _ _))
  rw [hTcint] at hdiff
  rw [← resolventKernel_congr_ae hbgc, ← noEigenAt_congr_ae hbgc]
  refine ⟨hne, ?_⟩
  have hmono' := hmono (by filter_upwards [hscW] with p hp hp1 hp2 using (hp hp1 hp2).1)
  filter_upwards [hdiff, hmono', hscW] with p hd1 hm1 hs1 hp1 hp2
  obtain ⟨k1, k2⟩ := hs1 hp1 hp2
  have hm := hm1 hp1 hp2
  have hdd := (abs_le.1 (hd1 hp1 hp2)).2
  have hCd : C' * ((∫ x, C.addT_fr n x) + (MZ + e) / u ^ 2) ≤ 1 := by
    have : (∫ x, C.addT_fr n x) + (MZ + e) / u ^ 2 ≤ 1 / C' := hd.trans (h3ε ▸ min_le_right _ _)
    calc _ ≤ C' * (1 / C') := mul_le_mul_of_nonneg_left this hC'.le
      _ = 1 := by field_simp
  have hG := freeKernel_nonneg u (p.1 - p.2)
  refine ⟨k1.trans hm, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hCd hG]


/-! ### Public facts on the background `𝒲` -/

/-- Measurable functions between `0` and `V'` are integrable, a.e. bounded, and in `L²` and
`Lᵖ`, `p = 1 + γ`. -/
theorem FinalStage.dominated_V' (F : FinalStage T) {f : Plane → ℝ} (n : ℕ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ F.V' n x) :
    Integrable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, f x ≤ M) ∧ MemLp f 2 ∧
      MemLp f (ENNReal.ofReal (1 + T.γ n)) :=
  F.dominated_fr n hf h0 hle

namespace ShallowCells

variable {F : FinalStage T} (C : ShallowCells F)

theorem bg_measurable (n : ℕ) : Measurable (C.bg n) := C.bg_measurable_fr n

theorem bg_nonneg (n : ℕ) (x : Plane) : 0 ≤ C.bg n x := C.bg_nonneg_fr n x

theorem bg_le_V' (n : ℕ) (x : Plane) : C.bg n x ≤ F.V' n x := C.bg_le_fr n x

theorem bg_integrable (n : ℕ) : Integrable (C.bg n) :=
  (F.dominated_V' n (C.bg_measurable n) (C.bg_nonneg n) (C.bg_le_V' n)).1

theorem bg_ae_bdd (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, C.bg n x ≤ M :=
  (F.dominated_V' n (C.bg_measurable n) (C.bg_nonneg n) (C.bg_le_V' n)).2.1

theorem bg_memLp_two (n : ℕ) : MemLp (C.bg n) 2 :=
  (F.dominated_V' n (C.bg_measurable n) (C.bg_nonneg n) (C.bg_le_V' n)).2.2.1

theorem bg_memLp (n : ℕ) : MemLp (C.bg n) (ENNReal.ofReal (1 + T.γ n)) :=
  (F.dominated_V' n (C.bg_measurable n) (C.bg_nonneg n) (C.bg_le_V' n)).2.2.2

/-- The kernel of the background resolvent is a bounded (absolutely convergent) kernel. -/
theorem bg_isBoundedKernel (n : ℕ) {u : ℝ} (hu : 0 < u) (hne : NoEigenAt (C.bg n) u) :
    IsBoundedKernel volume (resolventKernel (C.bg n) u) :=
  (kernelOp_resolventKernel (T.γ_pos n) (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
    (C.bg_nonneg n) hu hne).1

theorem kernelOp_bg (n : ℕ) {u : ℝ} (hu : 0 < u) (hne : NoEigenAt (C.bg n) u) :
    kernelOp volume (resolventKernel (C.bg n) u) = resolvent (C.bg n) u :=
  (kernelOp_resolventKernel (T.γ_pos n) (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
    (C.bg_nonneg n) hu hne).2

end ShallowCells

end LTFixedRank
