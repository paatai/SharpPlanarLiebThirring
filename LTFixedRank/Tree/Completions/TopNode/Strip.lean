import LTFixedRank.Shallow.Blocks.BaseHyp
import LTFixedRank.Tree.Completions.TopBlocks

/-!
# Smoothness, block norms and strip bounds of the top blocks

For the top node (`A = C.topBlock`, window `[topLo, topHi]`):

* `ShallowCells.topNode_smooth`: `A_{ik}` is `C^∞` on `(lo - 1, hi + 1)`, which lies in the shallow
  window (`exp_mem_window_wide`), from `eventually_baseHyp` and `topBlock_strip`;
* `ShallowCells.eventually_norm_topBlock_le`: `‖A_{ik}(t)‖ ≤ K` on the shallow window, by kernel
  domination `|Γ^𝒲| ≤ 2 G_u` on `Ω²` (`bg_kernel_bounds`, the cells live in `Ω`) and the two-sided
  Young bound `‖a G_u b‖ ≤ ‖G_u‖_Q ‖a‖_{2p} ‖b‖_{2p}`, with `‖G_u‖_Q = u^{-2/Q} ‖G_1‖_Q ≤ 2 C Q`
  and `‖√Y_i‖_{2p}² = ‖Y_i‖_p ≤ C γ`;
* `ShallowCells.topNode_strip`, `ShallowCells.topNode_bounds`: the `strip` and `bounds` fields.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- `‖√V‖_{2p} = ‖V‖_p^{1/2}` for `V ≥ 0`. -/
theorem norm2p_sqrt_eq {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) :
    norm2p γ (fun x => Real.sqrt (V x)) =
      eLpNorm V (ENNReal.ofReal (Exps.p γ)) volume ^ (1 / 2 : ℝ) := by
  have hp := Exps.p_pos hγ
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
      hVm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, norm2p, ← ENNReal.rpow_mul]
  congr 1
  · refine lintegral_congr fun x => ?_
    rw [eNorm_sqrt_rpow_two_mul (hV0 x), Real.eNorm_eq_ofReal (hV0 x)]
  · field_simp

/-- `‖G_u‖_Q = (u²)^{-1/Q} ‖G_1‖_Q`. -/
theorem normGQ_eq_scale {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) :
    normGQ γ u = ENNReal.ofReal (u ^ 2)⁻¹ ^ (1 / Exps.Q γ) * normGQ γ 1 := by
  unfold normGQ
  have e : (fun x : Plane => ‖freeKernel u x‖ₑ ^ Exps.Q γ) =
      fun x => ‖freeKernel 1 (u • x)‖ₑ ^ Exps.Q γ := by
    funext x
    unfold freeKernel
    rw [norm_smul, Real.norm_of_nonneg hu.le, one_mul]
  have hm : Measurable fun x : Plane => ‖freeKernel 1 x‖ₑ ^ Exps.Q γ :=
    ((measurable_freeKernel 1).eNorm).pow_const _
  rw [e, lintegral_smul_comp_eq hu hm, ENNReal.mul_rpow_of_nonneg _ _ (by
    have := Exps.Q_pos hγ; positivity)]

theorem normGQ_one_eq {γ : ℝ} (hγ : 0 < γ) :
    normGQ γ 1 = ENNReal.ofReal (normG1 (Exps.Q γ)) := by
  have hQ := Exps.one_lt_Q hγ
  have hint := integrable_freeKernel_rpow (u := 1) one_pos hQ.le
  unfold normGQ normG1
  have e : ∫⁻ x, ‖freeKernel 1 x‖ₑ ^ Exps.Q γ = ENNReal.ofReal (∫ x, freeKernel 1 x ^ Exps.Q γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (freeKernel_nonneg 1 x) _)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (freeKernel_nonneg 1 x),
      ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg 1 x) (by linarith)]
  rw [e, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x =>
    Real.rpow_nonneg (freeKernel_nonneg 1 x) _) (by have := Exps.Q_pos hγ; positivity)]

/-- On the window, `(u²)^{-1/Q} ≤ 2` eventually (`γ log(1/h) → 0`, `γ^{1/2} → 0`). -/
theorem eventually_window_rpow_le (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ((u ^ 2)⁻¹) ^ (1 / Exps.Q (T.γ n)) ≤ 2 := by
  obtain ⟨hpos, hlog⟩ := gamma_log_h_tendsto F
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hpos, (isO1_iff.1 hlog) (Real.log 2 / 8) (by positivity),
    (tendsto_order.1 T.γ_lim).2 (min (1 / 8) ((Real.log 2 / 8) ^ 2)) (by positivity)]
    with n hh hl hγs u hu
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set h := F.h n
  have hh1 : h ≤ 1 := F.h_le_one_of_sqrt n
  set s := γ ^ (-(1 / 2 : ℝ))
  have hs : 0 ≤ s := by positivity
  set L := h ^ 2 * Real.exp (-s) / 2
  have hL : 0 < L := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le hL hu.1
  have hQ := Exps.Q_pos hγ
  have hiQ : 0 ≤ 1 / Exps.Q γ := by positivity
  have hiQ' : 1 / Exps.Q γ ≤ γ := by
    unfold Exps.Q; rw [one_div_div, div_le_iff₀ (by linarith)]; nlinarith
  have h1 : ((u ^ 2)⁻¹) ^ (1 / Exps.Q γ) ≤ ((L ^ 2)⁻¹) ^ (1 / Exps.Q γ) :=
    Real.rpow_le_rpow (by positivity)
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hL.le hu.1 2)) hiQ
  refine h1.trans ?_
  have hlogL : Real.log ((L ^ 2)⁻¹) = 2 * (2 * Real.log (1 / h) + s + Real.log 2) := by
    rw [Real.log_inv, Real.log_pow, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, one_div,
      Real.log_inv]
    push_cast; ring
  have hB : 0 ≤ 2 * Real.log (1 / h) + s + Real.log 2 := by
    have : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
    positivity
  rw [Real.rpow_def_of_pos (by positivity), hlogL]
  have hsγ : γ * s ≤ Real.log 2 / 8 := by
    have e : γ * s = Real.sqrt γ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hγ.le (by norm_num)]; norm_num
    rw [e, Real.sqrt_le_left (by positivity)]
    exact hγs.le.trans (min_le_right _ _)
  have hγ8 : γ ≤ 1 / 8 := hγs.le.trans (min_le_left _ _)
  have hlh : γ * Real.log (1 / h) ≤ Real.log 2 / 8 := by
    rw [one_div, Real.log_inv]; have := (abs_lt.1 hl).1; linarith
  have key : 2 * (2 * Real.log (1 / h) + s + Real.log 2) * (1 / Exps.Q γ) ≤ Real.log 2 := by
    calc 2 * (2 * Real.log (1 / h) + s + Real.log 2) * (1 / Exps.Q γ)
        ≤ 2 * (2 * Real.log (1 / h) + s + Real.log 2) * γ :=
          mul_le_mul_of_nonneg_left hiQ' (by positivity)
      _ = 4 * (γ * Real.log (1 / h)) + 2 * (γ * s) + 2 * γ * Real.log 2 := by ring
      _ ≤ 4 * (Real.log 2 / 8) + 2 * (Real.log 2 / 8) + 2 * (1 / 8) * Real.log 2 := by
          gcongr
      _ ≤ Real.log 2 := by linarith
  calc Real.exp (2 * (2 * Real.log (1 / h) + s + Real.log 2) * (1 / Exps.Q γ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 key
    _ = 2 := Real.exp_log (by norm_num)

namespace ShallowCells

variable (C : ShallowCells F)

/-- **Norm bound for the top blocks on the shallow window**: `‖A_{ik}(t)‖ ≤ K`. -/
theorem eventually_norm_topBlock_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) → ∀ i k, ‖C.topBlock n i k t‖ ≤ K := by
  obtain ⟨CY, hY⟩ := C.Y_lp
  obtain ⟨CG, hCG1, hCG⟩ := normG1_le
  set c := max CY 0
  obtain ⟨C₀, K₀, -, -, hbase⟩ := C.eventually_baseHyp
  refine ⟨8 * CG * c, by positivity, ?_⟩
  filter_upwards [hY, bg_kernel_bounds C, eventually_window_rpow_le F,
    (tendsto_order.1 T.γ_lim).2 1 one_pos, hbase] with n hYn hbk hwin hγ1 hbn t ht i k
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set u := Real.exp t
  have hu : 0 < u := Real.exp_pos t
  obtain ⟨hne, hker⟩ := hbk u ht
  have hY0 : ∀ i x, 0 ≤ C.Y n i x := fun i x => C.Y_nonneg n i x
  have hYm : ∀ i, Measurable (C.Y n i) := fun i => C.Y_meas n i
  have hYe : ∀ i, eLpNorm (C.Y n i) (ENNReal.ofReal (Exps.p γ)) volume ≤ ENNReal.ofReal (c * γ) :=
    fun i => (hYn i).trans (ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left CY 0]))
  have hYp : ∀ i, MemLp (C.Y n i) (ENNReal.ofReal (1 + γ)) := fun i =>
    memLp_iff.2 (lt_of_le_of_lt (hYe i) ENNReal.ofReal_lt_top)
  have h4Y0 : ∀ x, 0 ≤ 4 * C.Y n i x := fun x => by have := hY0 i x; positivity
  have h4Ym : Measurable fun x => 4 * C.Y n i x := (hYm i).const_mul 4
  have h4Yp : MemLp (fun x => 4 * C.Y n i x) (ENNReal.ofReal (1 + γ)) := (hYp i).const_mul 4
  set a : Plane → ℝ := fun x => Real.sqrt (4 * C.Y n i x)
  set b : Plane → ℝ := fun x => Real.sqrt (C.Y n k x)
  have ha : Measurable a := h4Ym.sqrt
  have hb : Measurable b := (hYm k).sqrt
  have ha' : norm2p γ a ≠ ⊤ := norm2p_sqrt_ne_top hγ h4Y0 h4Yp
  have hb' : norm2p γ b ≠ ⊤ := norm2p_sqrt_ne_top hγ (hY0 k) (hYp k)
  set κ : Plane → Plane → ℝ := fun x y =>
    Real.sqrt (C.Y n i x) * resolventKernel (C.bg n) u x y * Real.sqrt (C.Y n k y)
  set β : Plane → Plane → ℝ := fun x y => a x * freeKernel u (x - y) * b y
  have hdom : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), |κ p.1 p.2| ≤ |β p.1 p.2| := by
    filter_upwards [hker] with p hp
    by_cases h1 : C.Y n i p.1 = 0
    · simp [κ, h1]
    by_cases h2 : C.Y n k p.2 = 0
    · simp [κ, h2]
    obtain ⟨k0, k2⟩ := hp (C.mem_of_Y_ne_zero h1).2 (C.mem_of_Y_ne_zero h2).2
    have hG := freeKernel_nonneg u (p.1 - p.2)
    have e4 : a p.1 = 2 * Real.sqrt (C.Y n i p.1) := by
      simp only [a]
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    simp only [κ, β, e4]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hs1 := Real.sqrt_nonneg (C.Y n i p.1)
    have hs2 := Real.sqrt_nonneg (C.Y n k p.2)
    have := mul_le_mul_of_nonneg_left k2 (mul_nonneg hs1 hs2)
    nlinarith
  set κ' : Plane → Plane → ℝ := fun x y => if |κ x y| ≤ |β x y| then κ x y else 0
  have hκ' : Function.uncurry κ' =ᵐ[volume.prod volume] Function.uncurry κ := by
    filter_upwards [hdom] with p hp
    simp only [Function.uncurry, κ', ite_eq_left_iff]
    intro h; exact absurd hp h
  have hκb : IsBoundedKernel volume κ := (hbn t ht i k).ba
  have hop : C.topBlock n i k t = kernelOp volume κ' := kernelOp_congr hκ'.symm
  have hm : AEStronglyMeasurable (Function.uncurry κ') (volume.prod volume) :=
    hκb.aestronglyMeasurable.congr hκ'.symm
  have hKB := (kernelBound_two hγ hu ha hb ha' hb').mono (k' := κ') fun x y => by
    simp only [κ']
    split_ifs with h
    · exact h
    · simp only [abs_zero]; exact abs_nonneg _
  have hnorm := norm_kernelOp_le hm hKB
  rw [hop]
  refine hnorm.trans ?_
  rw [ENNReal.coe_toNNReal_eq_toReal]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  -- the numerical bound
  have hQ := Exps.Q_pos hγ
  have hQ2 : Exps.Q γ * γ ≤ 2 := by
    unfold Exps.Q; rw [div_mul_cancel₀ _ hγ.ne']; linarith
  have hc0 : 0 ≤ c := le_max_right _ _
  have hG : normGQ γ u ≤ ENNReal.ofReal 2 * ENNReal.ofReal (CG * Exps.Q γ) := by
    rw [normGQ_eq_scale hγ hu, normGQ_one_eq hγ,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    gcongr
    · exact hwin u ht
    · exact hCG _ (Exps.one_lt_Q hγ).le
  have hA : norm2p γ a ≤ ENNReal.ofReal ((4 * (c * γ)) ^ (1 / 2 : ℝ)) := by
    rw [norm2p_sqrt_eq hγ h4Ym h4Y0, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
    have e : (fun x => 4 * C.Y n i x) = (4 : ℝ) • C.Y n i := by funext x; rfl
    rw [e, eLpNorm_const_smul, show ‖(4 : ℝ)‖ₑ = ENNReal.ofReal 4 by
      rw [Real.eNorm_eq_ofReal (by norm_num)], ENNReal.ofReal_mul (by norm_num)]
    gcongr
    exact hYe i
  have hB : norm2p γ b ≤ ENNReal.ofReal ((c * γ) ^ (1 / 2 : ℝ)) := by
    rw [norm2p_sqrt_eq hγ (hYm k) (hY0 k),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
    exact hYe k
  calc normGQ γ u * norm2p γ a * norm2p γ b
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (CG * Exps.Q γ) *
          ENNReal.ofReal ((4 * (c * γ)) ^ (1 / 2 : ℝ)) * ENNReal.ofReal ((c * γ) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (2 * (CG * Exps.Q γ) * ((4 * (c * γ)) ^ (1 / 2 : ℝ) *
          (c * γ) ^ (1 / 2 : ℝ))) := by
        have hCG0 : 0 ≤ CG := by linarith
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * (CG * Exps.Q γ) by positivity),
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * (CG * Exps.Q γ) *
            (4 * (c * γ)) ^ (1 / 2 : ℝ) by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (8 * CG * c) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (4 * (c * γ)) ^ (1 / 2 : ℝ) * (c * γ) ^ (1 / 2 : ℝ) = 2 * (c * γ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            show 4 * (c * γ) * (c * γ) = (2 * (c * γ)) ^ 2 by ring, ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity)]
        rw [e]
        have hCc : 0 ≤ CG * c := mul_nonneg (by linarith) hc0
        calc 2 * (CG * Exps.Q γ) * (2 * (c * γ)) = 4 * (CG * c) * (Exps.Q γ * γ) := by ring
          _ ≤ 4 * (CG * c) * 2 := mul_le_mul_of_nonneg_left hQ2 (by positivity)
          _ = 8 * CG * c := by ring

/-- `smooth` for the top node: `C^∞` on `(lo - 1, hi + 1)`. -/
theorem topNode_smooth : ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧
    Set.Icc (C.topLo n) (C.topHi n) ⊆ U ∧ ∀ i ∈ (Finset.univ : Finset (Fin F.q)),
      ∀ k ∈ (Finset.univ : Finset (Fin F.q)), ContDiffOn ℝ ⊤ (C.topBlock n i k) U := by
  obtain ⟨C₀, K, -, -, hb⟩ := C.eventually_baseHyp
  filter_upwards [topBlock_strip C hb] with n hn
  refine ⟨Set.Ioo (C.topLo n - 1) (C.topHi n + 1), isOpen_Ioo,
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun i _ k _ t ht => ?_⟩
  exact ((hn t (C.exp_mem_window_wide (Set.Ioo_subset_Icc_self ht)) i k).1).contDiffWithinAt

/-- `strip` for the top node: `‖A‖ ≤ K` and `‖∂_t^m A‖ ≤ K γ m! ρ^{-m}` for `m ≥ 1`. -/
theorem topNode_strip : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n), ∀ i ∈ (Finset.univ : Finset (Fin F.q)),
      ∀ k ∈ (Finset.univ : Finset (Fin F.q)), ‖C.topBlock n i k t‖ ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (C.topBlock n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m := by
  obtain ⟨C₀, K, hC₀, -, hb⟩ := C.eventually_baseHyp
  obtain ⟨KA, -, hA⟩ := C.eventually_norm_topBlock_le
  set ρ := stripRadius C₀ / 2
  refine ⟨max KA (5 * ρ * K ^ 2), ρ, by have := stripRadius_pos hC₀; positivity, ?_⟩
  filter_upwards [topBlock_strip C hb, hA] with n hn hAn t ht i _ k _
  have hte := C.exp_mem_window ht
  refine ⟨(hAn t hte i k).trans (le_max_left _ _), fun m hm => ?_⟩
  refine ((hn t hte i k).2 m hm).trans ?_
  have hγ := T.γ_pos n
  have hρ : 0 < ρ := by have := stripRadius_pos hC₀; positivity
  have : 0 ≤ T.γ n * m.factorial * ρ⁻¹ ^ m := by positivity
  calc 5 * ρ * K ^ 2 * T.γ n * m.factorial * ρ⁻¹ ^ m
      = 5 * ρ * K ^ 2 * (T.γ n * m.factorial * ρ⁻¹ ^ m) := by ring
    _ ≤ max KA (5 * ρ * K ^ 2) * (T.γ n * m.factorial * ρ⁻¹ ^ m) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) this
    _ = _ := by ring

/-- `bounds` for the top node: `‖A‖ ≤ K` and `‖A'‖ + ‖A''‖ ≤ K γ`. -/
theorem topNode_bounds : ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n), ∀ i ∈ (Finset.univ : Finset (Fin F.q)),
      ∀ k ∈ (Finset.univ : Finset (Fin F.q)), ‖C.topBlock n i k t‖ ≤ K ∧
        ‖iteratedDeriv 1 (C.topBlock n i k) t‖ + ‖iteratedDeriv 2 (C.topBlock n i k) t‖ ≤
          K * T.γ n := by
  obtain ⟨K, ρ, hρ, hs⟩ := C.topNode_strip
  refine ⟨max K (K * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2)), ?_⟩
  filter_upwards [hs] with n hn t ht i hi k hk
  obtain ⟨h0, hd⟩ := hn t ht i hi k hk
  have hγ := T.γ_pos n
  have hK : 0 ≤ K := (norm_nonneg _).trans h0
  refine ⟨h0.trans (le_max_left _ _), ?_⟩
  have h1 := hd 1 le_rfl
  have h2 := hd 2 (by norm_num)
  simp only [Nat.factorial, Nat.cast_one, Nat.succ_eq_add_one, pow_one, mul_one, zero_add]
    at h1 h2
  calc ‖iteratedDeriv 1 (C.topBlock n i k) t‖ + ‖iteratedDeriv 2 (C.topBlock n i k) t‖
      ≤ K * T.γ n * ρ⁻¹ + K * T.γ n * 2 * ρ⁻¹ ^ 2 := by
        refine add_le_add (by simpa using h1) ?_
        convert h2 using 1
    _ = K * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2) * T.γ n := by ring
    _ ≤ max K (K * (ρ⁻¹ + 2 * ρ⁻¹ ^ 2)) * T.γ n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le

end ShallowCells

end LTFixedRank
