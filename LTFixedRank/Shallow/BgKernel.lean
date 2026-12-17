import LTFixedRank.Shallow.Setup.Additions
import LTFixedRank.Shallow.AbsorbedScreen

/-!
# The kernel change from `W` to the full background `𝒲 = W + Z₀`

Paper, Section 5.1 ("Small positive additions"), applied to the residual `Z₀ = U - Σ_i Y_i` of
any family of cells `0 ≤ Y_i` with `Σ_i Y_i ≤ U`, whose residual is small
(`‖Z₀‖_∞ ≤ e^{-b/γ}`, `‖Z₀‖₁ ≤ e^{-b'/γ}`) and with `‖Y_i‖_p ≤ C γ`. Since `γ log(1/h) → 0`
(`FinalStage.shallow_flat`), `d_{Z₀} = ‖Z₀‖₁ + u^{-2} ‖Z₀‖_∞ = o(γ)` uniformly on the window.
`resolventKernel_add_le` applied twice to the compact background `W₀` (screened by
`FinalStage.screen`, gap from `FinalStage.background`), once with `T = Z` and once with
`T = Z + min(Z₀, e^{-b/γ})`, gives

* the pointwise bound `|Γ^𝒲 - Γ^W| ≤ ε γ G_u` on `Ω × Ω`;
* the Hilbert–Schmidt bound `∬ Y_i Y_i (Γ^𝒲 - Γ^W)² ≤ ε` (from the pointwise bound and
  `∬ Y_i Y_i G_u² ≤ ‖Y_i‖_p² ‖G_u‖_Q²`, three-function Young, with `‖Y_i‖_p ≤ Cγ` and
  `‖G_u‖_Q ≤ C Q u^{-2/Q}`).

Supplies the fields `bg_kernel` and `bg_kernel_hs` of `ShallowCells`. The helper lemmas on the
final stage are those of `Shallow/FieldRep.lean` and `Tree/Completions.lean`, restated here
privately.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace FinalStage

variable (F : FinalStage T)

private theorem V_measurable_bk (n : ℕ) : Measurable (F.V' n) := by
  have hV := (T.opt n).admissible.1
  rw [F.V'_eq n]
  unfold rescale
  exact measurable_const.mul (hV.comp (measurable_const_add 0 |>.comp (measurable_const_smul _)))

private theorem V_nonneg_bk (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq n]
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

private theorem V_memLp_bk (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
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

private theorem field_measurable_bk (n : ℕ) (i : Fin (T.el n).M) : Measurable (F.field n i) := by
  unfold field elField
  have h := (Lp.stronglyMeasurable (toL2 ((T.el n).e i))).measurable
  exact measurable_const.mul (measurable_const.mul (h.comp (measurable_const_smul _)))

private theorem Df_measurable_bk (n : ℕ) : Measurable (F.Df n) := by
  unfold Df
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (F.field_measurable_bk n i).pow_const 2
  · exact measurable_const

private theorem Df_nonneg_bk (n : ℕ) (x : Plane) : 0 ≤ F.Df n x := by
  unfold Df
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private theorem Z_measurable_bk (n : ℕ) : Measurable (F.Z n) := by
  unfold Z
  refine Measurable.indicator ?_ (F.Ω_meas n)
  exact (F.V_measurable_bk n).min ((measurable_const.mul (F.Df_measurable_bk n)).pow_const _)

private theorem Z_nonneg_bk (n : ℕ) (x : Plane) : 0 ≤ F.Z n x := by
  unfold Z
  refine Set.indicator_nonneg (fun y _ => le_min (F.V_nonneg_bk n y) ?_) x
  exact Real.rpow_nonneg (mul_nonneg zero_le_two (F.Df_nonneg_bk n y)) _

private theorem Z_le_U₀_bk (n : ℕ) (x : Plane) : F.Z n x ≤ F.U₀ n x := by
  unfold Z U₀
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx]; exact min_le_left _ _
  · simp only [Set.indicator_of_notMem hx, le_refl]

private theorem W₀_measurable_bk (n : ℕ) : Measurable (F.W₀ n) :=
  (F.V_measurable_bk n).indicator (F.Ω_meas n).compl

private theorem W₀_nonneg_bk (n : ℕ) (x : Plane) : 0 ≤ F.W₀ n x :=
  Set.indicator_nonneg (fun y _ => F.V_nonneg_bk n y) x

private theorem U_measurable_bk (n : ℕ) : Measurable (F.U n) :=
  ((F.V_measurable_bk n).indicator (F.Ω_meas n)).sub (F.Z_measurable_bk n)

private theorem U_nonneg_bk (n : ℕ) (x : Plane) : 0 ≤ F.U n x :=
  sub_nonneg.2 (F.Z_le_U₀_bk n x)


end FinalStage

private theorem qmp_smul_bk {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : Plane => c • x) volume volume :=
  ⟨(measurable_const_smul c).aemeasurable, by
    rw [Measure.map_addHaar_smul volume hc]; exact Measure.smul_absolutelyContinuous⟩

private theorem ae_comp_smul_bk {c : ℝ} (hc : c ≠ 0) {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (c • x) :=
  QuasiMeasurePreserving.ae (qmp_smul_bk hc) h

private theorem memLp_comp_smul_bk {c : ℝ} (hc : c ≠ 0) {f : Plane → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp (fun x => f (c • x)) p volume := by
  have : MemLp f p (Measure.map (fun x : Plane => c • x) volume) := by
    rw [Measure.map_addHaar_smul volume hc]
    exact hf.smul_measure (by simp)
  exact this.comp_of_map (measurable_const_smul c).aemeasurable


private theorem integrable_exp_neg_norm_bk {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-(c * ‖x‖))) volume := by
  have := (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun y : ℝ => Real.exp (-(c * y)))).2
  apply this
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c) (by norm_num)
    one_pos hc
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp [Real.rpow_one, smul_eq_mul, neg_mul]


private theorem kSq_one_ne_top_bk (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_bk (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_bk (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem k_top_pos_bk (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (kSq_one_ne_top_bk n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

namespace FinalStage

private theorem one_le_j_bk (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

variable (F : FinalStage T)

private theorem unit_pos_bk (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (k_top_pos_bk n F.one_le_j_bk).trans_le
    (k_anti_bk n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

private theorem V'_apply_bk (n : ℕ) (x : Plane) :
    F.V' n x = (T.k n (F.m + 1))⁻¹ ^ 2 * T.V n ((T.k n (F.m + 1))⁻¹ • x) := by
  rw [F.V'_eq n, rescale, zero_add]

private theorem V'_integrable_bdd_bk (n : ℕ) :
    Integrable (F.V' n) ∧ ∃ M : ℝ, ∀ᵐ x ∂volume, F.V' n x ≤ M := by
  obtain ⟨c, K, hc, hdec⟩ := optimizer_bounded_decay (T.γ_pos n) F.one_le_j_bk (T.opt n)
  have hs := inv_ne_zero (F.unit_pos_bk n).ne'
  have hint : Integrable (T.V n) := by
    refine Integrable.mono' ((integrable_exp_neg_norm_bk hc).const_mul K)
      (T.opt n).admissible.1.aestronglyMeasurable ?_
    filter_upwards [hdec] with x hx
    show ‖(T.opt n).V x‖ ≤ _
    rw [Real.norm_of_nonneg ((T.opt n).admissible.2.1 x)]
    exact hx
  have : F.V' n = fun x => (T.k n (F.m + 1))⁻¹ ^ 2 * T.V n ((T.k n (F.m + 1))⁻¹ • x) :=
    funext (F.V'_apply_bk n)
  refine ⟨?_, (T.k n (F.m + 1))⁻¹ ^ 2 * max K 0, ?_⟩
  · rw [this]; exact (hint.comp_smul hs).const_mul _
  · filter_upwards [ae_comp_smul_bk hs hdec] with x hx
    rw [this]
    refine mul_le_mul_of_nonneg_left (hx.trans ?_) (by positivity)
    calc K * Real.exp (-(c * ‖_‖)) ≤ max K 0 * Real.exp (-(c * ‖((T.k n (F.m + 1))⁻¹ • x)‖)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max K 0 * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (by have := norm_nonneg ((T.k n (F.m + 1))⁻¹ • x); nlinarith))
          (le_max_right _ _)
      _ = max K 0 := mul_one _

private theorem Z_le_bk (n : ℕ) (x : Plane) : F.Z n x ≤ F.U₀ n x := by
  unfold Z U₀
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private theorem U_le_bk (n : ℕ) (x : Plane) : F.U n x ≤ F.U₀ n x := by
  have := F.Z_nonneg_bk n x; simp only [U, Pi.sub_apply]; linarith

private theorem U₀_le_bk (n : ℕ) (x : Plane) : F.U₀ n x ≤ F.V' n x := by
  unfold U₀
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact F.V_nonneg_bk n x

private theorem U_eq_zero_bk (n : ℕ) {x : Plane} (hx : x ∉ F.Ω n) : F.U n x = 0 := by
  simp [U, U₀, Z, Set.indicator_of_notMem hx]

private theorem W₀_add_U₀_bk (n : ℕ) : F.W₀ n + F.U₀ n = F.V' n :=
  Set.indicator_compl_add_self _ _

end FinalStage

private theorem eventually_gamma_le_bk (T : OptSeq j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ ε :=
  T.γ_lim (Iic_mem_nhds hε)

namespace FinalStage

variable (F : FinalStage T)

/-- Measurable functions between `0` and `V'` are integrable, bounded, and in `L²` and `Lᵖ`. -/
private theorem dominated_bk {f : Plane → ℝ} (n : ℕ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ F.V' n x) :
    Integrable f ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, f x ≤ M) ∧ MemLp f 2 ∧
      MemLp f (ENNReal.ofReal (1 + T.γ n)) := by
  obtain ⟨hVi, M, hM⟩ := F.V'_integrable_bdd_bk n
  have hnorm : ∀ x, ‖f x‖ ≤ ‖F.V' n x‖ := fun x => by
    rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg (F.V_nonneg_bk n x)]; exact hle x
  have hfi : Integrable f := hVi.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  have hbd : ∀ᵐ x ∂volume, f x ≤ max M 0 := by
    filter_upwards [hM] with x hx using (hle x).trans (hx.trans (le_max_left _ _))
  refine ⟨hfi, ⟨max M 0, le_max_right _ _, hbd⟩, ?_,
    (F.V_memLp_bk n).mono hf.aestronglyMeasurable (Eventually.of_forall hnorm)⟩
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine (hfi.const_mul (max M 0)).mono' (hf.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hbd] with x hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (h0 x)]
  nlinarith [h0 x]

private theorem h_pos_bk (n : ℕ) : 0 < F.h n :=
  div_pos (k_top_pos_bk n F.one_le_j_bk) (F.unit_pos_bk n)

private theorem gamma_log_inv_h_bk : IsO1 fun n => T.γ n * Real.log (1 / F.h n) := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (1 / F.h n) =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos_bk n), one_div, Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this


private theorem exp_neg_le_of_gamma_bk {b γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (h : γ ≤ ε * b) : Real.exp (-(b / γ)) ≤ ε := by
  have h1 : b / γ < Real.exp (b / γ) := by linarith [Real.add_one_le_exp (b / γ)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε]
  refine le_trans ?_ h1.le
  rw [le_div_iff₀ hγ, inv_mul_eq_div, div_le_iff₀ hε]; linarith

/-- `e^{-b/γ} / u² → 0` uniformly on the window. -/
private theorem eventually_exp_div_sq_le_bk {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      Real.exp (-(b / T.γ n)) / u ^ 2 ≤ ε := by
  have hlog := (isO1_iff.1 F.gamma_log_inv_h_bk) (b / 16) (by positivity)
  filter_upwards [hlog, eventually_gamma_le_bk T (show 0 < (b / 8) ^ 2 by positivity),
    eventually_gamma_le_bk T (show 0 < ε / 4 * (b / 2) by positivity)] with n hl hg1 hg2 u hu
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set h := F.h n
  have hh : 0 < h := F.h_pos_bk n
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
  have hfin := exp_neg_le_of_gamma_bk (b := b / 2) hγ (by positivity : 0 < ε / 4) hg2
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

private theorem window_pos_bk {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

/-- The compact background has no eigenvalue in `(-4u², 0)` on the window. -/
private theorem W₀_gap_bk {n : ℕ}
    (hbg : kSq (F.W₀ n) (F.m + 1) = 0 ∧ ∀ u ∈ shallowWindow (T.γ n) (F.h n), 1 ≤ F.m →
      ENNReal.ofReal (4 * u ^ 2) ≤ kSq (F.W₀ n) F.m)
    {u : ℝ} (hu : u ∈ shallowWindow (T.γ n) (F.h n)) :
    ∀ i, 1 ≤ i → kSq (F.W₀ n) i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq (F.W₀ n) i := by
  intro i hi
  rcases le_or_gt i F.m with him | him
  · exact Or.inr ((hbg.2 u hu (by omega)).trans (kSq_antitone _ him))
  · exact Or.inl (le_antisymm (hbg.1 ▸ kSq_antitone _ (by omega : F.m + 1 ≤ i)) bot_le)

private theorem noEigenAt_of_gap_bk {W : Plane → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∀ i, 1 ≤ i → kSq W i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W i) : NoEigenAt W u := by
  intro i hi heq
  rcases h i hi with h0 | h4
  · rw [h0] at heq
    have := (ENNReal.ofReal_eq_zero.1 heq.symm)
    nlinarith
  · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    nlinarith

end FinalStage
/-! ### Potentials equal almost everywhere have the same resolvent kernel -/

private theorem formBounded_congr_bk {V V' : Plane → ℝ} (h : V =ᵐ[volume] V')
    (hV : FormBounded V) : FormBounded V' := by
  obtain ⟨C, hC⟩ := hV.2
  refine ⟨fun f g => (hV.1 f g).congr (h.mono fun x hx => by simp only [hx]), C, fun f g => ?_⟩
  rw [← integral_congr_ae (h.mono fun x hx => by simp only [hx] :
    (fun x => V x * toL2 f x * toL2 g x) =ᵐ[volume] fun x => V' x * toL2 f x * toL2 g x)]
  exact hC f g

private theorem formV_congr_bk {V V' : Plane → ℝ} (h : V =ᵐ[volume] V') : formV V = formV V' := by
  ext f g
  by_cases hV : FormBounded V
  · rw [formV_apply hV, formV_apply (formBounded_congr_bk h hV)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  · have hV' : ¬ FormBounded V' := fun hV' => hV (formBounded_congr_bk h.symm hV')
    simp [formV, hV, hV']

private theorem resolventKernel_congr_bk {V V' : Plane → ℝ} (h : V =ᵐ[volume] V') (u : ℝ) :
    resolventKernel V u = resolventKernel V' u := by
  have hR : resolvent V u = resolvent V' u := by
    unfold resolvent; rw [formV_congr_bk h]
  unfold resolventKernel; rw [hR]

/-! ### Exponentially small quantities are `o(γ)` -/

private theorem exp_neg_le_mul_bk {c η γ : ℝ} (hc : 0 < c) (hη : 0 < η) (hγ : 0 < γ)
    (h : γ ≤ η * c ^ 2 / 2) : Real.exp (-(c / γ)) ≤ η * γ := by
  have hx : 0 < c / γ := div_pos hc hγ
  have hq := Real.quadratic_le_exp_of_nonneg hx.le
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans ?_ hq
  rw [div_pow]
  have : (η * γ)⁻¹ ≤ c ^ 2 / γ ^ 2 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    field_simp
    nlinarith [sq_nonneg γ, hγ]
  nlinarith [sq_nonneg (c / γ), hx]

private theorem eventually_exp_neg_le_mul_bk (T : OptSeq j) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(c / T.γ n)) ≤ η * T.γ n := by
  filter_upwards [eventually_gamma_le_bk T (show 0 < η * c ^ 2 / 2 by positivity)] with n hn
  exact exp_neg_le_mul_bk hc hη (T.γ_pos n) hn

private theorem ofReal_one_add_one_bk : ENNReal.ofReal (1 + 1) = 2 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat]

/-- The pointwise kernel change, with the residual bounds as hypotheses. -/
private theorem bg_kernel_pt (F : FinalStage T) (Y : ℕ → Fin F.q → Plane → ℝ)
    (hYm : ∀ n i, Measurable (Y n i)) (hY0 : ∀ n i x, 0 ≤ Y n i x)
    (hYU : ∀ n x, ∑ i, Y n i x ≤ F.U n x)
    (hres : ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ᵐ x ∂volume, F.U n x - ∑ i, Y n i x ≤ Real.exp (-(b / T.γ n))) ∧
        ∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, Y n i x) ≤ ENNReal.ofReal (Real.exp (-(b' / T.γ n)))) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ∀ᵐ p ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        |resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u p.1 p.2 -
            resolventKernel (F.W n) u p.1 p.2| ≤ ε * T.γ n * freeKernel u (p.1 - p.2) := by
  intro ε hε
  obtain ⟨δ, hδ, C', hC', hadd⟩ := resolventKernel_add_le (γ := 1) one_pos (C := 2) two_pos
  obtain ⟨cs, Cs, hcs, hscr⟩ := F.screen
  obtain ⟨cz, hcz, hZ⟩ := absorbed_Z_small F
  obtain ⟨b, b', hb, hb', hres'⟩ := hres
  set η := min δ (ε / C') / 4 with hηdef
  have hη : 0 < η := by positivity
  filter_upwards [F.background, hscr, hZ, hres', eventually_exp_neg_le_mul_bk T hcz hη,
    eventually_exp_neg_le_mul_bk T hb' hη, eventually_exp_neg_le_mul_bk T (half_pos hb) one_pos,
    F.eventually_exp_div_sq_le_bk (half_pos hb) hη, eventually_gamma_le_bk T one_pos]
    with n hbg hsc hZn hresn h1 h2 h3 h4 h5 u hu
  have hγ : 0 < T.γ n := T.γ_pos n
  have hu0 : 0 < u := FinalStage.window_pos_bk (F.h_pos_bk n) hu
  have hgap := F.W₀_gap_bk hbg hu
  have hW₀ := F.dominated_bk n (F.W₀_measurable_bk n) (F.W₀_nonneg_bk n)
    (fun x => Set.indicator_le_self' (fun x _ => F.V_nonneg_bk n x) x)
  have hWm : MemLp (F.W₀ n) (ENNReal.ofReal (1 + 1)) := by
    rw [ofReal_one_add_one_bk]; exact hW₀.2.2.1
  have hnorm := norm_resolvent_le_of_gap one_pos hWm (F.W₀_measurable_bk n) (F.W₀_nonneg_bk n)
    hu0 hgap
  have hne := FinalStage.noEigenAt_of_gap_bk hu0 hgap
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
  have hkb : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W₀ n) u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2) := by
    filter_upwards [hscW] with p hp hp1 hp2
    obtain ⟨k1, k2⟩ := hp hp1 hp2
    rw [abs_of_nonneg k1]; linarith [freeKernel_nonneg u (p.1 - p.2)]
  obtain ⟨MZ, hMZ, hZint⟩ := hZn u hu
  have hMZ0 : 0 ≤ MZ := by
    obtain ⟨x, hx⟩ := hMZ.exists
    exact (F.Z_nonneg_bk n x).trans hx
  -- `Z` modified on a null set: `Z_t = min(Z, M_Z)`
  set Zt : Plane → ℝ := fun x => min (F.Z n x) MZ with hZtdef
  have hZtm : Measurable Zt := (F.Z_measurable_bk n).min measurable_const
  have hZt0 : ∀ x, 0 ≤ Zt x := fun x => le_min (F.Z_nonneg_bk n x) hMZ0
  have hZtle : ∀ x, Zt x ≤ F.Z n x := fun x => min_le_left _ _
  have hZtM : ∀ x, Zt x ≤ MZ := fun x => min_le_right _ _
  have hZtΩ : ∀ x, x ∉ F.Ω n → Zt x = 0 := fun x hx => by
    simp only [hZtdef, FinalStage.Z, Set.indicator_of_notMem hx, min_eq_left hMZ0]
  have hZtae : Zt =ᵐ[volume] F.Z n := by
    filter_upwards [hMZ] with x hx using min_eq_left hx
  have hZint' : (∫ x, Zt x) + (u ^ 2)⁻¹ * MZ ≤ Real.exp (-Real.exp (cz / T.γ n)) := by
    have hfin : ∫⁻ x, ENNReal.ofReal (F.Z n x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hZint)
    have h1 : ∫ x, Zt x ≤ (∫⁻ x, ENNReal.ofReal (F.Z n x)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hZt0) hZtm.aestronglyMeasurable]
      exact ENNReal.toReal_mono hfin (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hZtle x))
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZint
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    linarith
  have hzz : Real.exp (-Real.exp (cz / T.γ n)) ≤ Real.exp (-(cz / T.γ n)) :=
    Real.exp_le_exp.2 (neg_le_neg (by linarith [Real.add_one_le_exp (cz / T.γ n)]))
  -- the residual and its truncation
  set e := Real.exp (-(b / T.γ n)) with he
  have he0 : 0 < e := Real.exp_pos _
  set Z₀ : Plane → ℝ := fun x => F.U n x - ∑ i, Y n i x with hZ₀
  have hZ₀0 : ∀ x, 0 ≤ Z₀ x := fun x => sub_nonneg.2 (hYU n x)
  have hZ₀m : Measurable Z₀ :=
    (F.U_measurable_bk n).sub (Finset.measurable_sum _ fun i _ => hYm n i)
  have hZ₀Ω : ∀ x, x ∉ F.Ω n → Z₀ x = 0 := fun x hx => by
    have h1 := F.U_eq_zero_bk n hx
    have h2 := hYU n x
    have h3 : 0 ≤ ∑ i, Y n i x := Finset.sum_nonneg fun i _ => hY0 n i x
    simp only [hZ₀]; linarith
  set Z₀' : Plane → ℝ := fun x => min (Z₀ x) e with hZ₀'
  have hZ₀'m : Measurable Z₀' := hZ₀m.min measurable_const
  have hZ₀'0 : ∀ x, 0 ≤ Z₀' x := fun x => le_min (hZ₀0 x) he0.le
  have hZ₀'le : ∀ x, Z₀' x ≤ Z₀ x := fun x => min_le_left _ _
  have hZ₀'Ω : ∀ x, x ∉ F.Ω n → Z₀' x = 0 := fun x hx => by
    simp only [hZ₀', hZ₀Ω x hx, min_eq_left he0.le]
  have hZ₀'ae : Z₀' =ᵐ[volume] Z₀ := by
    filter_upwards [hresn.1] with x hx
    exact min_eq_left hx
  set T₂ : Plane → ℝ := Zt + Z₀' with hT₂
  have hT₂le : ∀ x, T₂ x ≤ F.V' n x := fun x => by
    have h0 := hZtle x
    have h1 := F.Z_le_U₀_bk n x
    have h2 := F.U₀_le_bk n x
    have h3 : 0 ≤ ∑ i, Y n i x := Finset.sum_nonneg fun i _ => hY0 n i x
    have h4 := hZ₀'le x
    simp only [hT₂, Pi.add_apply, hZ₀, FinalStage.U, Pi.sub_apply] at h4 ⊢
    linarith
  have hZd := F.dominated_bk n hZtm hZt0
    (fun x => ((hZtle x).trans (F.Z_le_U₀_bk n x)).trans (F.U₀_le_bk n x))
  have hZ₀'d := F.dominated_bk n hZ₀'m hZ₀'0 (fun x => by
    have := hT₂le x; have := hZt0 x
    simp only [hT₂, Pi.add_apply] at *; linarith)
  have hT₂d := F.dominated_bk n (hZtm.add hZ₀'m)
    (fun x => add_nonneg (hZt0 x) (hZ₀'0 x)) hT₂le
  -- `∫ Z₀' ≤ e^{-b'/γ}`
  have hintZ₀' : ∫ x, Z₀' x ≤ Real.exp (-(b' / T.γ n)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hZ₀'0)
      hZ₀'m.aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hZ₀'le x)).trans hresn.2)).trans
      (le_of_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le))
  have heu : e / u ^ 2 ≤ η * T.γ n := by
    have : e = Real.exp (-(b / 2 / T.γ n)) * Real.exp (-(b / 2 / T.γ n)) := by
      rw [he, ← Real.exp_add]; congr 1; ring
    rw [this, mul_div_assoc]
    calc Real.exp (-(b / 2 / T.γ n)) * (Real.exp (-(b / 2 / T.γ n)) / u ^ 2)
        ≤ (1 * T.γ n) * η := mul_le_mul h3 (h4 u hu) (by positivity) (by positivity)
      _ = η * T.γ n := by ring
  have hd1 : (∫ x, Zt x) + MZ / u ^ 2 ≤ η * T.γ n := by
    rw [div_eq_inv_mul]; linarith
  have hd2 : (∫ x, T₂ x) + (MZ + e) / u ^ 2 ≤ 3 * (η * T.γ n) := by
    have : ∫ x, T₂ x = (∫ x, Zt x) + ∫ x, Z₀' x := integral_add hZd.1 hZ₀'d.1
    rw [this, add_div]
    linarith
  have hηδ : 4 * η ≤ δ := by rw [hηdef]; linarith [min_le_left δ (ε / C')]
  have hηε : 4 * η ≤ ε / C' := by rw [hηdef]; linarith [min_le_right δ (ε / C')]
  obtain ⟨-, hdiff1, -⟩ := hadd (F.W₀ n) Zt (F.Ω n) u MZ hWm hW₀.1 (F.W₀_measurable_bk n)
    (F.W₀_nonneg_bk n) (F.Ω_meas n) hZtm hZt0 hZtΩ hZtM hZd.1 hu0 hne hnorm hkb
    (by nlinarith)
  obtain ⟨-, hdiff2, -⟩ := hadd (F.W₀ n) T₂ (F.Ω n) u (MZ + e) hWm hW₀.1 (F.W₀_measurable_bk n)
    (F.W₀_nonneg_bk n) (F.Ω_meas n) (hZtm.add hZ₀'m)
    (fun x => add_nonneg (hZt0 x) (hZ₀'0 x))
    (fun x hx => by simp only [hT₂, Pi.add_apply, hZ₀'Ω x hx, hZtΩ x hx, add_zero])
    (fun x => add_le_add (hZtM x) (min_le_right _ _)) hT₂d.1 hu0 hne hnorm hkb (by nlinarith)
  have hk1 : resolventKernel (F.W₀ n + Zt) u = resolventKernel (F.W n) u := by
    refine resolventKernel_congr_bk ?_ u
    filter_upwards [hZtae] with x hx
    simp only [FinalStage.W, Pi.add_apply, hx]
  have hk2 : resolventKernel (F.W₀ n + T₂) u =
      resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u := by
    refine resolventKernel_congr_bk ?_ u
    filter_upwards [hZ₀'ae, hZtae] with x hx hx'
    simp only [hT₂, FinalStage.W, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [hx, hx']; simp only [hZ₀]; ring
  rw [← hk1, ← hk2]
  filter_upwards [hdiff1, hdiff2] with p hp1 hp2 hx hy
  have a1 := hp1 hx hy
  have a2 := hp2 hx hy
  have hG := freeKernel_nonneg u (p.1 - p.2)
  have hsum : C' * ((∫ x, T₂ x) + (MZ + e) / u ^ 2) + C' * ((∫ x, Zt x) + MZ / u ^ 2) ≤
      ε * T.γ n := by
    have : C' * (4 * η) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hηε hC'.le
      rwa [mul_div_cancel₀ _ hC'.ne'] at this
    nlinarith
  calc |resolventKernel (F.W₀ n + T₂) u p.1 p.2 - resolventKernel (F.W₀ n + Zt) u p.1 p.2|
      ≤ |resolventKernel (F.W₀ n + T₂) u p.1 p.2 - resolventKernel (F.W₀ n) u p.1 p.2| +
          |resolventKernel (F.W₀ n + Zt) u p.1 p.2 - resolventKernel (F.W₀ n) u p.1 p.2| :=
        abs_sub_le_iff.2 ⟨by linarith [le_abs_self (resolventKernel (F.W₀ n + T₂) u p.1 p.2 -
            resolventKernel (F.W₀ n) u p.1 p.2), neg_abs_le (resolventKernel (F.W₀ n + Zt) u
            p.1 p.2 - resolventKernel (F.W₀ n) u p.1 p.2)],
          by linarith [neg_abs_le (resolventKernel (F.W₀ n + T₂) u p.1 p.2 -
            resolventKernel (F.W₀ n) u p.1 p.2), le_abs_self (resolventKernel (F.W₀ n + Zt) u
            p.1 p.2 - resolventKernel (F.W₀ n) u p.1 p.2)]⟩
    _ ≤ C' * ((∫ x, T₂ x) + (MZ + e) / u ^ 2) * freeKernel u (p.1 - p.2) +
          C' * ((∫ x, Zt x) + MZ / u ^ 2) * freeKernel u (p.1 - p.2) := add_le_add a2 a1
    _ ≤ ε * T.γ n * freeKernel u (p.1 - p.2) := by nlinarith

/-! ### The Hilbert–Schmidt form -/

/-- `‖G_u‖_Q^2 ≤ (2π)^{-2} e^2 (C Q)^2` once `u^{-2} ≤ e^{1/γ}`, in the integrated form used by
the three-function Young inequality. -/
private theorem lintegral_freeKernel_sq_rpow_le {γ u CB : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hu : 0 < u) (hCB : 0 < CB)
    (hB : ∫ x : Plane, (Real.exp (u * ‖x‖ / 4) * freeKernel u x) ^ Exps.Q γ ≤
      ((2 * Real.pi)⁻¹) ^ Exps.Q γ * (u ^ 2)⁻¹ * (CB * Exps.Q γ) ^ Exps.Q γ)
    (hBi : Integrable fun x : Plane => (Real.exp (u * ‖x‖ / 4) * freeKernel u x) ^ Exps.Q γ)
    (hwin : (u ^ 2)⁻¹ ≤ Real.exp (1 / γ)) :
    (∫⁻ z : Plane, ‖freeKernel u z ^ 2‖ₑ ^ (Exps.Q γ / 2)) ^ (1 / (Exps.Q γ / 2)) ≤
      ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2 * Real.exp 2 * (CB * Exps.Q γ) ^ 2) := by
  set Q := Exps.Q γ with hQ
  have hQ0 : 0 < Q := Exps.Q_pos hγ
  have hγQ : γ * Q = 1 + γ := Exps.gamma_mul_Q hγ
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  set X := ((2 * Real.pi)⁻¹) ^ Q * (u ^ 2)⁻¹ * (CB * Q) ^ Q with hX
  have hX0 : 0 ≤ X := by positivity
  have hGi := integrable_freeKernel_rpow hu (Exps.one_lt_Q hγ).le
  have hint : ∫⁻ z : Plane, ‖freeKernel u z ^ 2‖ₑ ^ (Q / 2) ≤ ENNReal.ofReal X := by
    have e1 : ∀ z, ‖freeKernel u z ^ 2‖ₑ ^ (Q / 2) = ENNReal.ofReal (freeKernel u z ^ Q) := by
      intro z
      have h0 := freeKernel_nonneg u z
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
      congr 2; push_cast; ring
    simp_rw [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun z =>
      Real.rpow_nonneg (freeKernel_nonneg u z) _)]
    refine ENNReal.ofReal_le_ofReal ((integral_mono hGi hBi fun z => ?_).trans hB)
    have h0 := freeKernel_nonneg u z
    refine Real.rpow_le_rpow h0 ?_ hQ0.le
    exact le_mul_of_one_le_left h0 (Real.one_le_exp (by positivity))
  have hQ2 : 0 < 1 / (Q / 2) := by positivity
  refine (ENNReal.rpow_le_rpow hint hQ2.le).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hX0 hQ2.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : 1 / (Q / 2) = 2 / Q := by field_simp
  rw [e2, hX, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hpi.le,
    ← Real.rpow_mul (by positivity), show Q * (2 / Q) = 2 by field_simp]
  simp only [Real.rpow_two]
  have hu2 : ((u ^ 2)⁻¹) ^ (2 / Q) ≤ Real.exp 2 := by
    calc ((u ^ 2)⁻¹) ^ (2 / Q) ≤ (Real.exp (1 / γ)) ^ (2 / Q) :=
          Real.rpow_le_rpow (by positivity) hwin (by positivity)
      _ = Real.exp (2 / (γ * Q)) := by
          rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ Real.exp 2 := by
          rw [Real.exp_le_exp, hγQ, div_le_iff₀ (by linarith)]; nlinarith
  have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg (2 * Real.pi)⁻¹)
  nlinarith [sq_nonneg (CB * Q)]

/-- The Hilbert–Schmidt kernel change, from the pointwise one. -/
private theorem bg_kernel_hs_of (F : FinalStage T) (Y : ℕ → Fin F.q → Plane → ℝ)
    (hYm : ∀ n i, Measurable (Y n i)) (hY0 : ∀ n i x, 0 ≤ Y n i x)
    (hYU : ∀ n x, ∑ i, Y n i x ≤ F.U n x)
    (hpt : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ∀ᵐ p ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        |resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u p.1 p.2 -
            resolventKernel (F.W n) u p.1 p.2| ≤ ε * T.γ n * freeKernel u (p.1 - p.2))
    (hlp : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eLpNorm (Y n i) (ENNReal.ofReal (Exps.p (T.γ n))) volume ≤ ENNReal.ofReal (C * T.γ n)) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y n i x * Y n i y *
        (resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u x y - resolventKernel (F.W n) u x y) ^ 2) ≤
        ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨C, hC⟩ := hlp
  obtain ⟨CB, hCB, hBes⟩ := integral_exp_mul_freeKernel_rpow_le
  set K := (|C| + 1) ^ 2 * (((2 * Real.pi)⁻¹) ^ 2 * Real.exp 2 * (CB * 2) ^ 2) + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε₁ := Real.sqrt (ε / K) with hε₁def
  have hε₁ : 0 < ε₁ := Real.sqrt_pos.2 (by positivity)
  have hε₁sq : ε₁ ^ 2 * K ≤ ε := by
    rw [hε₁def, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hK0.ne']
  filter_upwards [hpt ε₁ hε₁, hC, eventually_gamma_le_bk T one_pos,
    F.eventually_exp_div_sq_le_bk one_pos one_pos] with n hpn hCn hγ1 hwin u hu i
  have hγ : 0 < T.γ n := T.γ_pos n
  have hu0 : 0 < u := FinalStage.window_pos_bk (F.h_pos_bk n) hu
  set γ := T.γ n
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp0 : 0 < p := Exps.p_pos hγ
  have hQ0 : 0 < Q := Exps.Q_pos hγ
  have hγQ : γ * Q = 1 + γ := Exps.gamma_mul_Q hγ
  have hQ2 : 1 ≤ Q / 2 := by
    rw [le_div_iff₀ two_pos]; nlinarith
  -- zero off `Ω`
  have hYΩ : ∀ x, x ∉ F.Ω n → Y n i x = 0 := fun x hx => by
    have h1 := F.U_eq_zero_bk n hx
    have h2 := hYU n x
    have h3 : ∀ k, 0 ≤ Y n k x := fun k => hY0 n k x
    have h4 : Y n i x ≤ ∑ k, Y n k x :=
      Finset.single_le_sum (fun k _ => h3 k) (Finset.mem_univ i)
    linarith [h3 i]
  set D := fun x y => resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u x y -
    resolventKernel (F.W n) u x y
  -- the pointwise bound under the integral
  have hptw : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume,
      ENNReal.ofReal (Y n i x * Y n i y * D x y ^ 2) ≤
        ENNReal.ofReal ((ε₁ * γ) ^ 2) *
          (‖Y n i x‖ₑ * ‖freeKernel u (x - y) ^ 2‖ₑ * ‖Y n i y‖ₑ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hpn u hu)] with x hx
    filter_upwards [hx] with y hy
    have hG := freeKernel_nonneg u (x - y)
    rw [Real.eNorm_eq_ofReal (hY0 n i x), Real.eNorm_eq_ofReal (sq_nonneg _),
      Real.eNorm_eq_ofReal (hY0 n i y), ← ENNReal.ofReal_mul (hY0 n i x),
      ← ENNReal.ofReal_mul (mul_nonneg (hY0 n i x) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxy : x ∈ F.Ω n ∧ y ∈ F.Ω n
    · have h := hy hxy.1 hxy.2
      have hD2 : D x y ^ 2 ≤ (ε₁ * γ * freeKernel u (x - y)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have hYY : 0 ≤ Y n i x * Y n i y := mul_nonneg (hY0 n i x) (hY0 n i y)
      calc Y n i x * Y n i y * D x y ^ 2 ≤ Y n i x * Y n i y * (ε₁ * γ * freeKernel u (x - y)) ^ 2 :=
            mul_le_mul_of_nonneg_left hD2 hYY
        _ = _ := by ring
    · have h0 : Y n i x * Y n i y = 0 := by
        rcases not_and_or.1 hxy with h | h
        · rw [hYΩ x h, zero_mul]
        · rw [hYΩ y h, mul_zero]
      rw [h0, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (hY0 n i x) (sq_nonneg _))
        (hY0 n i y))
  have hmono : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y n i x * Y n i y * D x y ^ 2) ≤
      ENNReal.ofReal ((ε₁ * γ) ^ 2) *
        ∫⁻ x, ∫⁻ y, ‖Y n i x‖ₑ * ‖freeKernel u (x - y) ^ 2‖ₑ * ‖Y n i y‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hptw] with x hx
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae hx
  -- Young
  have hY := lintegral_mul_sub_le (μ := (volume : Measure Plane))
    (hYm n i).eNorm.aemeasurable (((measurable_freeKernel u).pow_const 2).eNorm)
    (hYm n i).eNorm.aemeasurable (Exps.one_lt_p hγ).le hQ2 (Exps.one_lt_p hγ).le
    (by
      have h := Exps.inv_p_add_inv_Q hγ
      rw [show 1 / (Q / 2) = 2 * (1 / Q) by field_simp]
      linarith)
  have hA : (∫⁻ x, ‖Y n i x‖ₑ ^ p) ^ (1 / p) ≤ ENNReal.ofReal ((|C| + 1) * γ) := by
    have e := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume) (p := ENNReal.ofReal p)
      (by simp [hp0]) ENNReal.ofReal_ne_top (hYm n i).aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at e
    rw [← e]
    refine (hCn i).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [le_abs_self C]
  have hBv := lintegral_freeKernel_sq_rpow_le hγ hγ1 hu0 hCB (hBes Q u (Exps.one_lt_Q hγ).le hu0).2
    (hBes Q u (Exps.one_lt_Q hγ).le hu0).1 (by
      have h := hwin u hu
      rw [div_le_one (by positivity)] at h
      calc (u ^ 2)⁻¹ ≤ (Real.exp (-(1 / γ)))⁻¹ := inv_anti₀ (Real.exp_pos _) h
        _ = Real.exp (1 / γ) := by rw [← Real.exp_neg, neg_neg])
  have hfinal : ENNReal.ofReal ((ε₁ * γ) ^ 2) *
      (ENNReal.ofReal ((|C| + 1) * γ) *
        ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2 * Real.exp 2 * (CB * Q) ^ 2) *
          ENNReal.ofReal ((|C| + 1) * γ)) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hε₁sq)
    have hQγ : γ * Q ≤ 2 := by rw [hγQ]; linarith
    have hγQ' : (CB * Q) * γ ≤ CB * 2 := by nlinarith
    have hsq : ((CB * Q) * γ) ^ 2 ≤ (CB * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hγQ' 2
    have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
    calc (ε₁ * γ) ^ 2 * ((|C| + 1) * γ * (((2 * Real.pi)⁻¹) ^ 2 * Real.exp 2 * (CB * Q) ^ 2) *
          ((|C| + 1) * γ))
        = ε₁ ^ 2 * γ ^ 2 * ((|C| + 1) ^ 2 * (((2 * Real.pi)⁻¹) ^ 2 * Real.exp 2 *
            ((CB * Q) * γ) ^ 2)) := by ring
      _ ≤ ε₁ ^ 2 * 1 * ((|C| + 1) ^ 2 * (((2 * Real.pi)⁻¹) ^ 2 * Real.exp 2 * (CB * 2) ^ 2)) := by
          gcongr
      _ ≤ ε₁ ^ 2 * K := by rw [hK]; nlinarith [sq_nonneg ε₁]
  calc _ ≤ _ := hmono
    _ ≤ ENNReal.ofReal ((ε₁ * γ) ^ 2) * ((∫⁻ x, ‖Y n i x‖ₑ ^ p) ^ (1 / p) *
          (∫⁻ z, ‖freeKernel u z ^ 2‖ₑ ^ (Q / 2)) ^ (1 / (Q / 2)) *
          (∫⁻ x, ‖Y n i x‖ₑ ^ p) ^ (1 / p)) := by gcongr
    _ ≤ _ := by gcongr
    _ ≤ _ := hfinal

theorem bg_kernel_of (F : FinalStage T) (Y : ℕ → Fin F.q → Plane → ℝ)
    (hYm : ∀ n i, Measurable (Y n i)) (hY0 : ∀ n i x, 0 ≤ Y n i x)
    (hYU : ∀ n x, ∑ i, Y n i x ≤ F.U n x)
    (hres : ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ᵐ x ∂volume, F.U n x - ∑ i, Y n i x ≤ Real.exp (-(b / T.γ n))) ∧
        ∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, Y n i x) ≤ ENNReal.ofReal (Real.exp (-(b' / T.γ n))))
    (hlp : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eLpNorm (Y n i) (ENNReal.ofReal (Exps.p (T.γ n))) volume ≤ ENNReal.ofReal (C * T.γ n)) :
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ∀ᵐ p ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        |resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u p.1 p.2 -
            resolventKernel (F.W n) u p.1 p.2| ≤ ε * T.γ n * freeKernel u (p.1 - p.2)) ∧
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y n i x * Y n i y *
        (resolventKernel (F.W n + (F.U n - ∑ i, Y n i)) u x y - resolventKernel (F.W n) u x y) ^ 2) ≤
        ENNReal.ofReal ε :=
  ⟨bg_kernel_pt F Y hYm hY0 hYU hres,
    bg_kernel_hs_of F Y hYm hY0 hYU (bg_kernel_pt F Y hYm hY0 hYU hres) hlp⟩

end LTFixedRank
