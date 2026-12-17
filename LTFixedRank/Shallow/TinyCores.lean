import LTFixedRank.Shallow.Setup
import LTFixedRank.Cut.Proposition.Data
import LTFixedRank.Analysis.RankOne
import LTFixedRank.Optimizer.Existence.LocalCompact.Mollify
import LTFixedRank.Shallow.TinyCores.Kernel

/-!
# The tiny cores of the shallow problem (paper, Section 5.2)

In the final units of a `FinalStage`, with `s = e^{-ε/γ}`, the tiny cores are
`Y_i = U 𝟙_{B(x_i, 2s) ∩ Ω}` about the final shallow seeds `x_i`.

* `measurable_U`, `U_nonneg`, `U_le`: the residual exterior potential is measurable and
  `0 ≤ U ≤ V' 𝟙_Ω`; the same for the cores (`Ycore_measurable`, `Ycore_nonneg`, `Ycore_le`).
* `Ycore_memLp`, `Ycore_integrable`: the cores are in `Lᵖ` and integrable.
* `lpNorm_exterior_le`, `Y_lp`: `‖V' 𝟙_Ω‖_p ≤ C γ`, hence `‖Y_i‖_p ≤ C γ`, from the exterior
  price and `L_j ≥ L_1 ≥ c/γ`.
* `free_diag` (paper l.529): the free diagonal estimate
  `∬ Y_i(x) Y_i(y) (G_u(x-y) - c)² ≤ δ` on the shallow window. Proof: `Y_i = S' + A` with
  `S' = Y_i 𝟙_{seed} ≤ V' 𝟙_{seed}` (the seed, controlled by `seed_hs`) and the addition
  `A = Y_i 𝟙_{seedᶜ} ≤ V' 𝟙_{Ω \ ⋃ seeds}`, of price `o(1)`, so `∫ A = o(γ)`; every row
  `∫ Y_i(y) (G_u(x-y) - c)² dy` is `O(1/γ)` (`lintegral_row_le`, with `log(1/u) = o(1/γ)` from
  `shallow_flat` and `c ≤ C/γ` from the seed radius `ρ ≥ e^{-C/γ}`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

theorem rpow_self_inv_le {γ : ℝ} (hγ : 0 < γ) : γ ^ (-γ) ≤ Real.exp 1 := by
  rw [Real.rpow_def_of_pos hγ]
  refine Real.exp_le_exp.2 ?_
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hγ)
  rw [Real.log_inv] at h
  have : γ * (-Real.log γ) ≤ γ * (γ⁻¹ - 1) := mul_le_mul_of_nonneg_left h hγ.le
  rw [mul_sub, mul_inv_cancel₀ hγ.ne'] at this
  nlinarith

/-- `γ^{1/p} ≤ e γ` for `0 < γ ≤ 1`. -/
theorem rpow_inv_p_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ^ (1 / Exps.p γ) ≤ Real.exp 1 * γ := by
  have hp : Exps.p γ = 1 + γ := rfl
  have e : γ ^ (1 / Exps.p γ) = γ ^ (1 / Exps.p γ - 1) * γ := by
    rw [← Real.rpow_add_one hγ.ne']; ring_nf
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hγ.le
  refine le_trans (Real.rpow_le_rpow_of_exponent_ge hγ hγ1 ?_) (rpow_self_inv_le hγ)
  rw [hp, div_sub_one (by linarith)]
  rw [show (1 - (1 + γ)) / (1 + γ) = -(γ / (1 + γ)) by ring, neg_le_neg_iff]
  exact div_le_self hγ.le (by linarith)

theorem OptSeq.measurable_V (T : OptSeq j) (n : ℕ) : Measurable (T.V n) :=
  (T.opt n).admissible.1

theorem OptSeq.V_nonneg (T : OptSeq j) (n : ℕ) (x : Plane) : 0 ≤ T.V n x :=
  (T.opt n).admissible.2.1 x

theorem measurable_elField {γ : ℝ} {O : Optimizer j γ} (D : ELData O) (i : Fin D.M) :
    Measurable (elField D i) :=
  measurable_const.mul (Lp.stronglyMeasurable _).measurable

namespace FinalStage

variable (F : FinalStage T)

theorem measurable_V' (n : ℕ) : Measurable (F.V' n) := by
  rw [F.V'_eq]
  exact Cut.CutData.measurable_rescale (T.measurable_V n) _ _

theorem V'_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq]
  exact Cut.CutData.rescale_nonneg (T.V_nonneg n) _ _ _

/-- `∫ V'^p < ∞`. -/
theorem lintegral_V'_rpow_ne_top (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (F.V' n x ^ Exps.p (T.γ n)) ≠ ⊤ := by
  have hγ := T.γ_pos n
  have hp : 0 < Exps.p (T.γ n) := by unfold Exps.p; linarith
  set s := T.k n (F.m + 1)
  rcases (show 0 ≤ s from Real.sqrt_nonneg _).eq_or_lt with hs | hs
  · have h0 : F.V' n = 0 := by
      rw [F.V'_eq]; ext x; simp [rescale]; left; exact hs.symm
    simp [h0, Real.zero_rpow hp.ne']
  · have h := Cut.CutData.lintegral_rescale_indicator_univ (V := T.V n) hs 0 hp Set.univ
      MeasurableSet.univ
    simp only [Set.indicator_univ, Measure.restrict_univ] at h
    have e : ∀ W : Plane → ℝ, (∀ x, 0 ≤ W x) →
        ∫⁻ x, ENNReal.ofReal (W x ^ Exps.p (T.γ n)) = ∫⁻ x, ENNReal.ofReal (W x) ^ Exps.p (T.γ n) :=
      fun W hW => lintegral_congr fun x => (ENNReal.ofReal_rpow_of_nonneg (hW x) hp.le).symm
    rw [e _ (F.V'_nonneg n), F.V'_eq, h]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← e _ (T.V_nonneg n)]
    exact potentialNorm_ne_top_of_isPot hγ (T.opt n).admissible.isPot

theorem integrable_V'_rpow (n : ℕ) : Integrable (fun x => F.V' n x ^ Exps.p (T.γ n)) := by
  refine ⟨((F.measurable_V' n).pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
    Real.rpow_nonneg (F.V'_nonneg n x) _)]
  exact (F.lintegral_V'_rpow_ne_top n).lt_top

theorem memLp_V' (n : ℕ) : MemLp (F.V' n) (ENNReal.ofReal (1 + T.γ n)) := by
  have hγ := T.γ_pos n
  have hp0 : ENNReal.ofReal (1 + T.γ n) ≠ 0 := by simp; linarith
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
    (F.measurable_V' n).aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have e : ∫⁻ x, ‖F.V' n x‖ₑ ^ (1 + T.γ n) = ∫⁻ x, ENNReal.ofReal (F.V' n x ^ Exps.p (T.γ n)) :=
    lintegral_congr fun x => by
      rw [Real.enorm_of_nonneg (F.V'_nonneg n x),
        ENNReal.ofReal_rpow_of_nonneg (F.V'_nonneg n x) (by linarith)]
      rfl
  rw [e]
  exact F.lintegral_V'_rpow_ne_top n

theorem measurable_field (n : ℕ) (i : Fin (T.el n).M) : Measurable (F.field n i) :=
  measurable_const.mul ((measurable_elField _ i).comp (measurable_const_smul _))

theorem measurable_Df (n : ℕ) : Measurable (F.Df n) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases h : (i : ℕ) < F.m
  · simpa [h] using (F.measurable_field n i).pow_const 2
  · simp [h]

theorem Df_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Df n x :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem measurable_Z (n : ℕ) : Measurable (F.Z n) :=
  ((F.measurable_V' n).min (((F.measurable_Df n).const_mul 2).pow_const _)).indicator
    (F.Ω_meas n)

theorem Z_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.Z n x :=
  Set.indicator_nonneg (fun x _ => le_min (F.V'_nonneg n x)
    (Real.rpow_nonneg (mul_nonneg zero_le_two (F.Df_nonneg n x)) _)) x

theorem Z_le (n : ℕ) (x : Plane) : F.Z n x ≤ F.U₀ n x := by
  unfold Z U₀
  by_cases hx : x ∈ F.Ω n
  · simp only [Set.indicator_of_mem hx]; exact min_le_left _ _
  · simp [Set.indicator_of_notMem hx]

theorem measurable_U (n : ℕ) : Measurable (F.U n) :=
  ((F.measurable_V' n).indicator (F.Ω_meas n)).sub (F.measurable_Z n)

theorem U_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.U n x := by
  have := F.Z_le n x
  simp only [U, Pi.sub_apply]; linarith

theorem U_le (n : ℕ) (x : Plane) : F.U n x ≤ (F.Ω n).indicator (F.V' n) x := by
  have := F.Z_nonneg n x
  simp only [U, Pi.sub_apply, U₀]; linarith

/-- The tiny-core radius `s = e^{-ε/γ}`. -/
def tinyRad (ε : ℝ) (n : ℕ) : ℝ := Real.exp (-(ε / T.γ n))

/-- The cell `U 𝟙_{B(c, r) ∩ Ω}` about an arbitrary centre `c`. -/
def cell (c : Plane) (r : ℝ) (n : ℕ) : Plane → ℝ :=
  (closedBall c r ∩ F.Ω n).indicator (F.U n)

theorem cell_measurable (c : Plane) (r : ℝ) (n : ℕ) : Measurable (F.cell c r n) :=
  (F.measurable_U n).indicator (measurableSet_closedBall.inter (F.Ω_meas n))

theorem cell_nonneg (c : Plane) (r : ℝ) (n : ℕ) (x : Plane) : 0 ≤ F.cell c r n x :=
  Set.indicator_nonneg (fun x _ => F.U_nonneg n x) x

theorem cell_le_U (c : Plane) (r : ℝ) (n : ℕ) (x : Plane) : F.cell c r n x ≤ F.U n x := by
  unfold cell
  by_cases hx : x ∈ closedBall c r ∩ F.Ω n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact F.U_nonneg n x

theorem cell_le (c : Plane) (r : ℝ) (n : ℕ) (x : Plane) :
    F.cell c r n x ≤ (F.Ω n).indicator (F.V' n) x :=
  (F.cell_le_U c r n x).trans (F.U_le n x)

theorem cell_le_V' (c : Plane) (r : ℝ) (n : ℕ) (x : Plane) : F.cell c r n x ≤ F.V' n x := by
  refine (F.cell_le c r n x).trans ?_
  by_cases hx : x ∈ F.Ω n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x

theorem cell_eq_zero (c : Plane) (r : ℝ) (n : ℕ) {x : Plane}
    (hx : x ∉ closedBall c r) : F.cell c r n x = 0 :=
  Set.indicator_of_notMem
    (fun h : x ∈ closedBall c r ∩ F.Ω n => hx h.1) _

theorem cell_memLp (c : Plane) (r : ℝ) (n : ℕ) :
    MemLp (F.cell c r n) (ENNReal.ofReal (1 + T.γ n)) :=
  (F.memLp_V' n).mono (F.cell_measurable c r n).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (F.cell_nonneg c r n x), Real.norm_of_nonneg (F.V'_nonneg n x)]
      exact F.cell_le_V' c r n x)

theorem cell_integrable (c : Plane) (r : ℝ) (n : ℕ) : Integrable (F.cell c r n) := by
  have hγ := T.γ_pos n
  have hP : potentialNorm (T.γ n) (fun x => |F.cell c r n x|) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (F.lintegral_V'_rpow_ne_top n) (lintegral_mono fun x => ?_)
    simp only [abs_of_nonneg (F.cell_nonneg c r n x)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (F.cell_nonneg c r n x)
      (F.cell_le_V' c r n x) (by linarith))
  have hon : IntegrableOn (F.cell c r n) (closedBall c r) :=
    integrableOn_of_potentialNorm hγ (F.cell_measurable c r n) hP measure_closedBall_lt_top.ne
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hon
  by_contra h
  exact hx (F.cell_eq_zero c r n h)

/-- The tiny core `Y_i = U 𝟙_{B(x_i, 2s) ∩ Ω}` about the final seed `x_i`. -/
def Ycore (ε : ℝ) (n : ℕ) (i : Fin F.q) : Plane → ℝ :=
  F.cell (F.seed n i) (2 * tinyRad (T := T) ε n) n

theorem Ycore_measurable (ε : ℝ) (n : ℕ) (i : Fin F.q) : Measurable (F.Ycore ε n i) :=
  F.cell_measurable _ _ n

theorem Ycore_nonneg (ε : ℝ) (n : ℕ) (i : Fin F.q) (x : Plane) : 0 ≤ F.Ycore ε n i x :=
  F.cell_nonneg _ _ n x

theorem Ycore_le_U (ε : ℝ) (n : ℕ) (i : Fin F.q) (x : Plane) : F.Ycore ε n i x ≤ F.U n x :=
  F.cell_le_U _ _ n x

theorem Ycore_le (ε : ℝ) (n : ℕ) (i : Fin F.q) (x : Plane) :
    F.Ycore ε n i x ≤ (F.Ω n).indicator (F.V' n) x :=
  F.cell_le _ _ n x

theorem Ycore_le_V' (ε : ℝ) (n : ℕ) (i : Fin F.q) (x : Plane) : F.Ycore ε n i x ≤ F.V' n x :=
  F.cell_le_V' _ _ n x

theorem Ycore_eq_zero (ε : ℝ) (n : ℕ) (i : Fin F.q) {x : Plane}
    (hx : x ∉ closedBall (F.seed n i) (2 * tinyRad (T := T) ε n)) : F.Ycore ε n i x = 0 :=
  F.cell_eq_zero _ _ n hx

theorem Ycore_memLp (ε : ℝ) (n : ℕ) (i : Fin F.q) :
    MemLp (F.Ycore ε n i) (ENNReal.ofReal (1 + T.γ n)) :=
  F.cell_memLp _ _ n

theorem Ycore_integrable (ε : ℝ) (n : ℕ) (i : Fin F.q) : Integrable (F.Ycore ε n i) :=
  F.cell_integrable _ _ n

theorem L1_le_L {γ : ℝ} (hj : 1 ≤ j) : L 1 γ ≤ L j γ := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_rfl
    · exact (ih hk).trans (by simpa using L_pred_le (k + 1) γ)

theorem k_div_le_one (n i : ℕ) (hi : F.m + 1 ≤ i) : T.k n i / T.k n (F.m + 1) ≤ 1 := by
  have h1 : kSq (T.V n) 1 ≠ ⊤ := by
    intro h
    have := T.normalized n
    simp [OptSeq.V] at h
    simp [momentum, h] at this
  have hki : T.k n i ≤ T.k n (F.m + 1) := by
    have htop : kSq (T.V n) (F.m + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top h1 (kSq_antitone (T.V n) (by omega))
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono htop (kSq_antitone (T.V n) hi))
  rcases (Real.sqrt_nonneg (kSq (T.V n) (F.m + 1)).toReal).eq_or_lt with h | h
  · have h' : T.k n (F.m + 1) = 0 := h.symm
    rw [h', div_zero]; exact zero_le_one
  · exact div_le_one_of_le₀ hki h.le

theorem k_div_nonneg (n i : ℕ) : 0 ≤ T.k n i / T.k n (F.m + 1) :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem h_le_one (n : ℕ) : F.h n ≤ 1 :=
  F.k_div_le_one n j (by have := F.m_add_q; have := F.one_le_q; omega)

theorem h_nonneg (n : ℕ) : 0 ≤ F.h n := F.k_div_nonneg n j

theorem ratio_rpow_le_one (n i : ℕ) (hi : F.m + 1 ≤ i) :
    (T.k n i / T.k n (F.m + 1)) ^ Exps.r (T.γ n) ≤ 1 := by
  have hr : 0 ≤ Exps.r (T.γ n) := by unfold Exps.r; linarith [T.γ_pos n]
  exact Real.rpow_le_one (F.k_div_nonneg n i) (F.k_div_le_one n i hi) hr

/-- The core balls `B(x_i, 2s)` are eventually pairwise disjoint (from the seed separation). -/
theorem Ycore_disjoint {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in (𝔘 : Filter ℕ),
    Pairwise fun i i' : Fin F.q => Disjoint (closedBall (F.seed n i) (2 * tinyRad (T := T) ε n))
      (closedBall (F.seed n i') (2 * tinyRad (T := T) ε n)) := by
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < ε / 4 :=
    T.γ_lim.eventually (gt_mem_nhds (by positivity))
  have hsep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ p : Fin F.q × Fin F.q, p.1 ≠ p.2 →
      Real.exp (-(ε / 2 / T.γ n)) ≤ T.k n j / T.k n (F.m + 1) * ‖F.seed n p.1 - F.seed n p.2‖ :=
    Filter.eventually_all.2 fun p => by
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (F.seed_sep p.1 p.2 hp (ε / 2) (by positivity)).mono fun n hn _ => hn
  filter_upwards [hsmall, hsep] with n hn hs i i' hii'
  have hγ := T.γ_pos n
  have h1 := hs (i, i') hii'
  have hh : T.k n j / T.k n (F.m + 1) * ‖F.seed n i - F.seed n i'‖ ≤ ‖F.seed n i - F.seed n i'‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (F.h_le_one n)
  have h4 : 4 * tinyRad (T := T) ε n < Real.exp (-(ε / 2 / T.γ n)) := by
    unfold tinyRad
    have e : Real.exp (-(ε / 2 / T.γ n)) = Real.exp (-(ε / T.γ n)) * Real.exp (ε / 2 / T.γ n) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h2 : 2 < ε / 2 / T.γ n := by
      rw [lt_div_iff₀ hγ]; linarith
    have h3 : (4 : ℝ) < Real.exp (ε / 2 / T.γ n) := by
      have := Real.add_one_le_exp (ε / 2 / T.γ n)
      have h7 : (4 : ℝ) < Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      exact h7.trans (Real.exp_lt_exp.2 h2)
    have := Real.exp_pos (-(ε / T.γ n))
    nlinarith
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  linarith

/-- `‖V' 𝟙_Ω‖_p^p ≤ K γ`. -/
theorem potInt_exterior_le : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    potInt (T.γ n) (F.V' n) (F.Ω n) ≤ K * T.γ n := by
  obtain ⟨c, hc, hL1⟩ := L1_lower
  refine ⟨(F.q + 1) / c, by positivity, ?_⟩
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    T.γ_lim.eventually (ge_mem_nhds one_pos)
  filter_upwards [F.exterior_price 1 one_pos, hγ1] with n hn hn1
  have hγ := T.γ_pos n
  have hj : 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have hLj : c / T.γ n ≤ (L j (T.γ n)).toReal :=
    (hL1 _ hγ hn1).trans (ENNReal.toReal_mono (L_ne_top hγ j) (L1_le_L hj))
  have hsum : ∑ i ∈ Finset.Ioc F.m j, (T.k n i / T.k n (F.m + 1)) ^ Exps.r (T.γ n) ≤ F.q := by
    calc _ ≤ ∑ i ∈ Finset.Ioc F.m j, (1 : ℝ) :=
          Finset.sum_le_sum fun i hi => F.ratio_rpow_le_one n i (Finset.mem_Ioc.1 hi).1
      _ = F.q := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          have := F.m_add_q
          congr 1; omega
  have hP : 0 ≤ potInt (T.γ n) (F.V' n) (F.Ω n) :=
    setIntegral_nonneg (F.Ω_meas n) fun x _ => Real.rpow_nonneg (F.V'_nonneg n x) _
  have h1 : c / T.γ n * potInt (T.γ n) (F.V' n) (F.Ω n) ≤ F.q + 1 :=
    (mul_le_mul_of_nonneg_right hLj hP).trans (hn.trans (by linarith))
  rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- `‖Y‖_p ≤ C γ` for every `0 ≤ Y ≤ V' 𝟙_Ω`. -/
theorem lpNorm_exterior_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ Y : Plane → ℝ, Measurable Y → (∀ x, 0 ≤ Y x) → (∀ x, Y x ≤ (F.Ω n).indicator (F.V' n) x) →
      lpNorm (T.γ n) Y ≤ C * T.γ n := by
  obtain ⟨K, hK, hev⟩ := F.potInt_exterior_le
  refine ⟨max K 1 * Real.exp 1, by positivity, ?_⟩
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    T.γ_lim.eventually (ge_mem_nhds one_pos)
  filter_upwards [hev, hγ1] with n hn hn1 Y hYm hY0 hYle
  have hγ := T.γ_pos n
  have hp : 0 < Exps.p (T.γ n) := by unfold Exps.p; linarith
  have hpow : ∀ x, Y x ^ Exps.p (T.γ n) ≤ (F.Ω n).indicator (fun x => F.V' n x ^ Exps.p (T.γ n)) x :=
    fun x => by
      by_cases hx : x ∈ F.Ω n
      · have := hYle x
        rw [Set.indicator_of_mem hx] at this ⊢
        exact Real.rpow_le_rpow (hY0 x) this hp.le
      · have := hYle x
        rw [Set.indicator_of_notMem hx] at this ⊢
        rw [le_antisymm this (hY0 x), Real.zero_rpow hp.ne']
  have hI : potInt (T.γ n) Y Set.univ ≤ potInt (T.γ n) (F.V' n) (F.Ω n) := by
    unfold potInt
    rw [Measure.restrict_univ, ← integral_indicator (F.Ω_meas n)]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hY0 x) _)
      ((F.integrable_V'_rpow n).indicator (F.Ω_meas n)) (Eventually.of_forall hpow)
  have hI0 : 0 ≤ potInt (T.γ n) Y Set.univ :=
    integral_nonneg fun x => Real.rpow_nonneg (hY0 x) _
  have hpi : 0 < 1 / Exps.p (T.γ n) := by positivity
  calc lpNorm (T.γ n) Y = potInt (T.γ n) Y Set.univ ^ (1 / Exps.p (T.γ n)) := rfl
    _ ≤ (K * T.γ n) ^ (1 / Exps.p (T.γ n)) :=
        Real.rpow_le_rpow hI0 (hI.trans hn) hpi.le
    _ = K ^ (1 / Exps.p (T.γ n)) * T.γ n ^ (1 / Exps.p (T.γ n)) :=
        Real.mul_rpow hK.le hγ.le
    _ ≤ max K 1 * (Real.exp 1 * T.γ n) := by
        gcongr
        · calc K ^ (1 / Exps.p (T.γ n)) ≤ (max K 1) ^ (1 / Exps.p (T.γ n)) :=
                Real.rpow_le_rpow hK.le (le_max_left _ _) hpi.le
            _ ≤ max K 1 := Real.rpow_le_self_of_one_le (le_max_right _ _)
                (by rw [div_le_one hp]; unfold Exps.p; linarith)
        · exact rpow_inv_p_le hγ hn1
    _ = max K 1 * Real.exp 1 * T.γ n := by ring

/-- `‖Y_i‖_p ≤ C γ` (real-valued norm). -/
theorem Y_lpNorm (ε : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    lpNorm (T.γ n) (F.Ycore ε n i) ≤ C * T.γ n := by
  obtain ⟨C, hC, hev⟩ := F.lpNorm_exterior_le
  exact ⟨C, hC, hev.mono fun n hn i => hn _ (F.Ycore_measurable ε n i) (F.Ycore_nonneg ε n i)
    (F.Ycore_le ε n i)⟩

/-- `eLpNorm Y p = lpNorm Y` for `0 ≤ Y ≤ V' 𝟙_Ω`. -/
theorem eLpNorm_eq_lpNorm (n : ℕ) {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYle : ∀ x, Y x ≤ F.V' n x) :
    eLpNorm Y (ENNReal.ofReal (1 + T.γ n)) = ENNReal.ofReal (lpNorm (T.γ n) Y) := by
  have hγ := T.γ_pos n
  have hp : (0 : ℝ) < 1 + T.γ n := by linarith
  have hp0 : ENNReal.ofReal (1 + T.γ n) ≠ 0 := by simp; linarith
  have hi : Integrable fun x => Y x ^ Exps.p (T.γ n) :=
    (F.integrable_V'_rpow n).mono' ((hYm.pow_const _).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY0 x) _)]
        exact Real.rpow_le_rpow (hY0 x) (hYle x) hp.le)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hYm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have e : ∫⁻ x, ‖Y x‖ₑ ^ (1 + T.γ n) = ENNReal.ofReal (potInt (T.γ n) Y Set.univ) := by
    rw [potInt, Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => Real.rpow_nonneg (hY0 x) _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_of_nonneg (hY0 x), ENNReal.ofReal_rpow_of_nonneg (hY0 x) hp.le]
    rfl
  have h0 : 0 ≤ potInt (T.γ n) Y Set.univ := by
    rw [potInt, Measure.restrict_univ]
    exact integral_nonneg fun x => Real.rpow_nonneg (hY0 x) _
  rw [e, ENNReal.ofReal_rpow_of_nonneg h0 (by positivity)]
  rfl

/-- **`Y_lp`** for arbitrary cells: `‖U 𝟙_{B(c,r) ∩ Ω}‖_p ≤ C γ`, uniformly in `c` and `r`. -/
theorem Y_lp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ (c : Plane) (r : ℝ),
    eLpNorm (F.cell c r n) (ENNReal.ofReal (1 + T.γ n)) ≤ ENNReal.ofReal (C * T.γ n) := by
  obtain ⟨C, hC, hev⟩ := F.lpNorm_exterior_le
  refine ⟨C, hC, hev.mono fun n hn c r => ?_⟩
  rw [F.eLpNorm_eq_lpNorm n (F.cell_measurable c r n) (F.cell_nonneg c r n) (F.cell_le_V' c r n)]
  exact ENNReal.ofReal_le_ofReal
    (hn _ (F.cell_measurable c r n) (F.cell_nonneg c r n) (F.cell_le c r n))

/-! ### The free diagonal estimate -/

theorem mul_rpow_inv_p_le {x γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (x * γ) ^ (1 / Exps.p γ) ≤ Real.sqrt x * (Real.exp 1 * γ) := by
  have hp : Exps.p γ = 1 + γ := rfl
  rw [Real.mul_rpow hx0 hγ.le]
  refine mul_le_mul ?_ (rpow_inv_p_le hγ hγ1) (by positivity) (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by norm_num) ?_
  rw [hp, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

theorem const_mul_rpow_inv_p_le {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (K * γ) ^ (1 / Exps.p γ) ≤ max K 1 * Real.exp 1 * γ := by
  have hp : 0 < Exps.p γ := by unfold Exps.p; linarith
  have hpi : 0 < 1 / Exps.p γ := by positivity
  rw [Real.mul_rpow hK.le hγ.le, mul_assoc]
  refine mul_le_mul ?_ (rpow_inv_p_le hγ hγ1) (by positivity) (by positivity)
  calc K ^ (1 / Exps.p γ) ≤ (max K 1) ^ (1 / Exps.p γ) :=
        Real.rpow_le_rpow hK.le (le_max_left _ _) hpi.le
    _ ≤ max K 1 := Real.rpow_le_self_of_one_le (le_max_right _ _)
        (by rw [div_le_one hp]; unfold Exps.p; linarith)

theorem ennreal_rpow_inv_p_le {γ : ℝ} (hγ : 0 < γ) {N : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (hN : N ≤ ENNReal.ofReal t) : N ^ (1 / Exps.p γ) ≤ ENNReal.ofReal (t ^ (1 / Exps.p γ)) := by
  have hp : 0 < Exps.p γ := by unfold Exps.p; linarith
  rw [← ENNReal.ofReal_rpow_of_nonneg ht (by positivity)]
  exact ENNReal.rpow_le_rpow hN (by positivity)

/-- `∫ W^p ≤ ∫_E V'^p` for `0 ≤ W ≤ V' 𝟙_E`. -/
theorem lintegral_rpow_le_potInt (n : ℕ) {E : Set Plane} (hE : MeasurableSet E)
    {W : Plane → ℝ} (hW0 : ∀ x, 0 ≤ W x) (hWle : ∀ x, W x ≤ E.indicator (F.V' n) x) :
    ∫⁻ x, ENNReal.ofReal (W x) ^ Exps.p (T.γ n) ≤ ENNReal.ofReal (potInt (T.γ n) (F.V' n) E) := by
  have hp : 0 < Exps.p (T.γ n) := by unfold Exps.p; linarith [T.γ_pos n]
  rw [potInt, ofReal_integral_eq_lintegral_ofReal (F.integrable_V'_rpow n).integrableOn
    (Eventually.of_forall fun x => Real.rpow_nonneg (F.V'_nonneg n x) _),
    ← lintegral_indicator hE]
  refine lintegral_mono fun x => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (hW0 x) hp.le]
  by_cases hx : x ∈ E
  · have := hWle x
    rw [Set.indicator_of_mem hx] at this ⊢
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hW0 x) this hp.le)
  · have := hWle x
    rw [Set.indicator_of_notMem hx] at this ⊢
    rw [le_antisymm this (hW0 x), Real.zero_rpow hp.ne', ENNReal.ofReal_zero]

/-- On the shallow window, `log₊(1/u) ≤ 4/γ` once `h^{2γ} ≥ 1/2` and `γ ≤ 1`. -/
theorem logPlus_inv_le_of_window {γ hh u : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh0 : 0 < hh)
    (hflat : 1 / 2 ≤ hh ^ Exps.r γ) (hu : u ∈ shallowWindow γ hh) :
    0 < u ∧ max 0 (Real.log u⁻¹) ≤ 4 / γ := by
  set e := Real.exp (-(γ ^ (-(1 / 2 : ℝ))))
  have hlow : 0 < hh ^ 2 * e / 2 := by positivity
  have hu0 : 0 < u := hlow.trans_le hu.1
  refine ⟨hu0, max_le (by positivity) ?_⟩
  have hlogh : -(1 / (2 * γ)) ≤ Real.log hh := by
    have h1 := Real.log_le_log (by norm_num) hflat
    rw [Real.log_rpow hh0, Exps.r] at h1
    have h2 : -1 ≤ Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    have h3 : -1 ≤ 2 * γ * Real.log hh := h2.trans h1
    rw [show -(1 / (2 * γ)) = (-1) / (2 * γ) by ring, div_le_iff₀ (by positivity)]
    linarith
  have hsq : γ ^ (-(1 / 2 : ℝ)) ≤ 1 / γ := by
    have h : γ ≤ γ ^ (1 / 2 : ℝ) := by
      calc γ = γ ^ (1 : ℝ) := (Real.rpow_one γ).symm
        _ ≤ γ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
    rw [Real.rpow_neg hγ.le]
    exact (inv_anti₀ hγ h).trans_eq (one_div γ).symm
  have hlu : Real.log (hh ^ 2 * e / 2) ≤ Real.log u := Real.log_le_log hlow hu.1
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp] at hlu
  rw [Real.log_inv]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have h4 : (2 : ℝ) * (1 / (2 * γ)) = 1 / γ := by field_simp
  have h5 : 4 / γ = 4 * (1 / γ) := by ring
  push_cast at hlu
  nlinarith

theorem freeKernelAt_nonneg (u ρ : ℝ) : 0 ≤ freeKernelAt u ρ :=
  mul_nonneg (by positivity) (besselK0_nonneg _)

theorem freeKernelAt_le {u ρ γ Λ C : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hΛ : max 0 (Real.log u⁻¹) ≤ Λ)
    (hρ : Real.exp (-(C / γ)) ≤ ρ) :
    freeKernelAt u ρ ≤ (2 * Real.pi)⁻¹ * (Λ + max C 0 / γ + 2) := by
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans_le hρ
  unfold freeKernelAt
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (besselK0_le_logPlus_add (mul_pos hu hρ0)).trans ?_
  have h1 := logPlus_mul_le hu hρ0
  have h2 : max 0 (Real.log ρ⁻¹) ≤ max C 0 / γ := by
    refine max_le (by positivity) ?_
    rw [Real.log_inv, neg_le]
    have := Real.log_le_log (Real.exp_pos _) hρ
    rw [Real.log_exp] at this
    have : C / γ ≤ max C 0 / γ := div_le_div_of_nonneg_right (le_max_left _ _) hγ.le
    linarith
  linarith

/-- **The free diagonal estimate** (paper l.529): for `0 < ε < 1/2` and every `δ > 0`,
eventually on the shallow window every tiny core satisfies
`∬ Y_i(x) Y_i(y) (G_u(x-y) - c)² ≤ δ` for some constant `c`. -/
theorem free_diag {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : ∀ δ > 0,
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i, ∃ c : ℝ,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F.Ycore ε n i x * F.Ycore ε n i y *
        (freeKernel u (x - y) - c) ^ 2) ≤ ENNReal.ofReal δ := by
  intro δ hδ
  obtain ⟨ρ, ⟨Cρ, hρ⟩, hHS⟩ := F.seed_hs
  obtain ⟨K, hK, hrow⟩ := lintegral_row_le
  obtain ⟨K₁, hK₁, hNev⟩ := F.potInt_exterior_le
  obtain ⟨c₁, hc₁, hL1⟩ := L1_lower
  set V2 : ℝ := (volume (closedBall (0 : Plane) 2)).toReal with hV2
  set Vb : ℝ := max V2 1 with hVb
  have hVb1 : 1 ≤ Vb := le_max_right _ _
  set a : ℝ := 4 * ((2 * Real.pi)⁻¹) ^ 2 with ha
  set M : ℝ := max K₁ 1 * Real.exp 1 with hM
  set cγ : ℝ := (2 * Real.pi)⁻¹ * (4 + max Cρ 0 + 2) with hcγ
  set bγ : ℝ := a * 6 ^ 2 + 2 * cγ ^ 2 with hbγ
  set M₂ : ℝ := 16 * a * M * K ^ 2 + bγ * M * Vb with hM₂def
  have hM0 : 0 < M := by positivity
  have hM₂ : 0 < M₂ := by positivity
  set η : ℝ := min 1 (δ / (4 * M₂ * Real.exp 1 * Vb)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set τ : ℝ := c₁ * η ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  set ε' : ℝ := (1 / 2 - ε) / 2 with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hcγ0 : 0 ≤ cγ := by rw [hcγ]; positivity
  have hbγ0 : 0 ≤ bγ := by rw [hbγ]; positivity
  have hVb0 : 0 ≤ Vb := by linarith
  clear_value V2 Vb a M cγ bγ M₂ η τ ε'
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := T.γ_lim.eventually (ge_mem_nhds one_pos)
  have hflat : ∀ᶠ n in (𝔘 : Filter ℕ), 1 / 2 < F.h n ^ Exps.r (T.γ n) :=
    F.shallow_flat.eventually (lt_mem_nhds (by norm_num))
  have hres : ∀ᶠ n in (𝔘 : Filter ℕ),
      price (T.γ n) (F.V' n) (F.Ω n \ ⋃ i, F.seedSet n i) < τ :=
    F.seed_residual.eventually (gt_mem_nhds hτ0)
  have hHSall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F.seedSet n i).indicator (F.V' n) x *
        (F.seedSet n i).indicator (F.V' n) y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal (δ / 2) :=
    Filter.eventually_all.2 fun i => hHS i (δ / 2) (by positivity)
  filter_upwards [hγ1, hflat, hres, hHSall, hNev, F.seed_radius ε' hε'0, F.Ycore_disjoint hε]
    with n hn1 hnflat hnres hnHS hnN hnrad hndisj u hu i
  have hγ := T.γ_pos n
  have hp : 0 < Exps.p (T.γ n) := by unfold Exps.p; linarith
  have hh0 : 0 < F.h n := by
    rcases (F.h_nonneg n).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by unfold Exps.r; linarith)] at hnflat; norm_num at hnflat
    · exact h0
  obtain ⟨hu0, hΛ⟩ := logPlus_inv_le_of_window hγ hn1 hh0 hnflat.le hu
  set c := freeKernelAt u (ρ n i) with hc
  have hc0 : 0 ≤ c := freeKernelAt_nonneg _ _
  have hcle : c ≤ cγ / T.γ n := by
    have h1 := freeKernelAt_le hu0 hγ hΛ (hρ n i)
    have h2 : (2 * Real.pi)⁻¹ * (4 / T.γ n + max Cρ 0 / T.γ n + 2) ≤ cγ / T.γ n := by
      rw [hcγ, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ hγ]
      have : (4 / T.γ n + max Cρ 0 / T.γ n + 2) * T.γ n = 4 + max Cρ 0 + 2 * T.γ n := by
        field_simp
      rw [this]; linarith
    exact h1.trans h2
  refine ⟨c, ?_⟩
  -- the decomposition
  set Y := F.Ycore ε n i with hY
  set B := closedBall (F.seed n i) (2 * tinyRad (T := T) ε n) with hB
  set S := (F.seedSet n i).indicator (F.V' n) with hS
  set S' := (F.seedSet n i).indicator Y with hS'
  set A := (F.seedSet n i)ᶜ.indicator Y with hA
  have hYm : Measurable Y := F.Ycore_measurable ε n i
  have hY0 : ∀ x, 0 ≤ Y x := F.Ycore_nonneg ε n i
  have hseedm := F.seed_meas n i
  have hAm : Measurable A := hYm.indicator hseedm.compl
  have hA0 : ∀ x, 0 ≤ A x := fun x => Set.indicator_nonneg (fun x _ => hY0 x) x
  have hS'0 : ∀ x, 0 ≤ S' x := fun x => Set.indicator_nonneg (fun x _ => hY0 x) x
  have hS'S : ∀ x, S' x ≤ S x := fun x => by
    by_cases hx : x ∈ F.seedSet n i
    · simp only [hS', hS, Set.indicator_of_mem hx]; exact F.Ycore_le_V' ε n i x
    · simp [hS', hS, Set.indicator_of_notMem hx]
  have hsplit : ∀ x, Y x = S' x + A x := fun x => by
    simp only [hS', hA]; rw [Set.indicator_self_add_compl_apply]
  have hYB : ∀ x, x ∉ B → Y x = 0 := fun x hx => F.Ycore_eq_zero ε n i hx
  have hAB : ∀ x, x ∉ B → A x = 0 := fun x hx => by
    simp only [hA, Set.indicator]; split_ifs <;> simp [hYB x hx]
  -- `A ≤ V' 𝟙_{Ω \ ⋃ seeds}`
  set E := F.Ω n \ ⋃ i, F.seedSet n i with hE
  have hEm : MeasurableSet E :=
    (F.Ω_meas n).diff (MeasurableSet.iUnion fun i => F.seed_meas n i)
  have hseedB : ∀ i', F.seedSet n i' ⊆ closedBall (F.seed n i') (2 * tinyRad (T := T) ε n) := by
    intro i' x hx
    have h1 := hnrad i' hx
    rw [mem_closedBall] at h1 ⊢
    refine h1.trans ?_
    unfold tinyRad
    have : Real.exp (-(1 / 2 - ε') / T.γ n) ≤ Real.exp (-(ε / T.γ n)) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hγ, hε']; linarith
    linarith [Real.exp_pos (-(ε / T.γ n))]
  have hAE : ∀ x, A x ≤ E.indicator (F.V' n) x := by
    intro x
    by_cases hAx : A x = 0
    · rw [hAx]; exact Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x
    have hxs : x ∉ F.seedSet n i := fun h => hAx (by simp [hA, h])
    have hYx : A x = Y x := by simp [hA, hxs]
    have hxB : x ∈ B := by by_contra h; exact hAx (hAB x h)
    have hxΩ : x ∈ F.Ω n := by
      by_contra h
      apply hAx
      rw [hYx]
      have h1 := F.Ycore_le ε n i x
      rw [Set.indicator_of_notMem h] at h1
      exact le_antisymm h1 (hY0 x)
    have hxE : x ∈ E := by
      refine ⟨hxΩ, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro i' hi'
      by_cases hii : i' = i
      · exact hxs (hii ▸ hi')
      · exact (Set.disjoint_left.1 (hndisj hii) (hseedB i' hi')) hxB
    rw [Set.indicator_of_mem hxE, hYx]
    exact F.Ycore_le_V' ε n i x
  -- `p`-th power bounds
  have hNY : ∫⁻ x, ENNReal.ofReal (Y x) ^ Exps.p (T.γ n) ≤ ENNReal.ofReal (K₁ * T.γ n) :=
    (F.lintegral_rpow_le_potInt n (F.Ω_meas n) hY0 (F.Ycore_le ε n i)).trans
      (ENNReal.ofReal_le_ofReal hnN)
  have hpotE : potInt (T.γ n) (F.V' n) E ≤ η ^ 2 * T.γ n := by
    have hL : c₁ / T.γ n ≤ L1 (T.γ n) := hL1 _ hγ hn1
    have hP0 : 0 ≤ potInt (T.γ n) (F.V' n) E :=
      setIntegral_nonneg hEm fun x _ => Real.rpow_nonneg (F.V'_nonneg n x) _
    have h1 : c₁ / T.γ n * potInt (T.γ n) (F.V' n) E ≤ τ :=
      (mul_le_mul_of_nonneg_right hL hP0).trans hnres.le
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
    nlinarith
  have hNA : ∫⁻ x, ENNReal.ofReal (A x) ^ Exps.p (T.γ n) ≤ ENNReal.ofReal (η ^ 2 * T.γ n) :=
    (F.lintegral_rpow_le_potInt n hEm hA0 hAE).trans (ENNReal.ofReal_le_ofReal hpotE)
  have hNY' := ennreal_rpow_inv_p_le hγ (by positivity) hNY
  have hNA' := ennreal_rpow_inv_p_le hγ (by positivity) hNA
  have hNYr : (K₁ * T.γ n) ^ (1 / Exps.p (T.γ n)) ≤ M * T.γ n := by
    rw [hM]; exact const_mul_rpow_inv_p_le hK₁ hγ hn1
  have hNAr : (η ^ 2 * T.γ n) ^ (1 / Exps.p (T.γ n)) ≤ η * (Real.exp 1 * T.γ n) := by
    have := mul_rpow_inv_p_le (sq_nonneg η) (pow_le_one₀ hη0.le (by rw [hη]; exact min_le_left _ _)) hγ hn1
    rwa [Real.sqrt_sq hη0.le] at this
  -- the volume of the ball
  have hvolB : volume B ^ (1 / Exps.Q (T.γ n)) ≤ ENNReal.ofReal Vb := by
    have hQ0 := Exps.Q_pos hγ
    have hQ1 : 1 / Exps.Q (T.γ n) ≤ 1 := by rw [div_le_one hQ0]; exact (Exps.one_lt_Q hγ).le
    have h2s : 2 * tinyRad (T := T) ε n ≤ 2 := by
      unfold tinyRad
      have : Real.exp (-(ε / T.γ n)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := div_pos hε hγ; linarith)
      linarith
    have hfin : volume (closedBall (0 : Plane) 2) ≠ ⊤ := measure_closedBall_lt_top.ne
    have h1 : volume B ≤ ENNReal.ofReal Vb := by
      calc volume B ≤ volume (closedBall (F.seed n i) 2) := measure_mono (closedBall_subset_closedBall h2s)
        _ = volume (closedBall (0 : Plane) 2) := Measure.addHaar_closedBall_center _ _ _
        _ = ENNReal.ofReal V2 := by rw [hV2]; exact (ENNReal.ofReal_toReal hfin).symm
        _ ≤ ENNReal.ofReal Vb := ENNReal.ofReal_le_ofReal (by rw [hVb]; exact le_max_left _ _)
    calc volume B ^ (1 / Exps.Q (T.γ n)) ≤ ENNReal.ofReal Vb ^ (1 / Exps.Q (T.γ n)) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = ENNReal.ofReal (Vb ^ (1 / Exps.Q (T.γ n))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ ≤ ENNReal.ofReal Vb := ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hVb1 hQ1)
  -- masses
  have hmY : ∫⁻ x, ENNReal.ofReal (Y x) ≤ ENNReal.ofReal (M * T.γ n * Vb) := by
    refine (lintegral_le_of_support hγ hYm measurableSet_closedBall hYB).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (hNY'.trans (ENNReal.ofReal_le_ofReal hNYr)) hvolB
  have hmA : ∫⁻ x, ENNReal.ofReal (A x) ≤ ENNReal.ofReal (η * (Real.exp 1 * T.γ n) * Vb) := by
    refine (lintegral_le_of_support hγ hAm measurableSet_closedBall hAB).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (hNA'.trans (ENNReal.ofReal_le_ofReal hNAr)) hvolB
  -- the row bound
  have hΛ' : max 0 (Real.log u⁻¹) ≤ 4 / T.γ n := hΛ
  set R : ℝ≥0∞ := ENNReal.ofReal (M₂ / T.γ n) with hR
  have hrowY : ∀ x, ∫⁻ y, ENNReal.ofReal (Y y * (freeKernel u (x - y) - c) ^ 2) ≤ R := by
    intro x
    refine (hrow (T.γ n) hγ Y hYm hY0 u hu0 (4 / T.γ n) hΛ' c hc0 x).trans ?_
    have hQ : Exps.Q (T.γ n) ≤ 2 / T.γ n := by
      unfold Exps.Q; rw [div_le_div_iff_of_pos_right hγ]; linarith
    have hb : 4 * ((2 * Real.pi)⁻¹) ^ 2 * (4 / T.γ n + 2) ^ 2 + 2 * c ^ 2 ≤ bγ / T.γ n ^ 2 := by
      have h6 : 4 / T.γ n + 2 ≤ 6 / T.γ n := by
        rw [div_add' _ _ _ hγ.ne', div_le_div_iff_of_pos_right hγ]; linarith
      have hc' : c ^ 2 ≤ (cγ / T.γ n) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      have h6' : (4 / T.γ n + 2) ^ 2 ≤ (6 / T.γ n) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      rw [hbγ, add_div]
      have e1 : a * 6 ^ 2 / T.γ n ^ 2 = a * (6 / T.γ n) ^ 2 := by ring
      have e2 : 2 * cγ ^ 2 / T.γ n ^ 2 = 2 * (cγ / T.γ n) ^ 2 := by ring
      rw [e1, e2, ← ha]
      exact add_le_add (mul_le_mul_of_nonneg_left h6' (by rw [ha]; positivity)) (by linarith)
    have hK2 : (2 * K * Exps.Q (T.γ n)) ^ 2 ≤ 16 * K ^ 2 / T.γ n ^ 2 := by
      have h1 : 2 * K * Exps.Q (T.γ n) ≤ 4 * K / T.γ n := by
        calc 2 * K * Exps.Q (T.γ n) ≤ 2 * K * (2 / T.γ n) := by gcongr
          _ = 4 * K / T.γ n := by ring
      calc (2 * K * Exps.Q (T.γ n)) ^ 2 ≤ (4 * K / T.γ n) ^ 2 :=
            pow_le_pow_left₀ (by have := Exps.Q_pos hγ; positivity) h1 2
        _ = 16 * K ^ 2 / T.γ n ^ 2 := by ring
    calc _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (M * T.γ n) * ENNReal.ofReal (16 * K ^ 2 / T.γ n ^ 2)) +
          ENNReal.ofReal (bγ / T.γ n ^ 2) * ENNReal.ofReal (M * T.γ n * Vb) := by
          gcongr
          all_goals first
            | exact hNY'.trans (ENNReal.ofReal_le_ofReal hNYr)
            | exact ENNReal.ofReal_le_ofReal hK2
            | exact ENNReal.ofReal_le_ofReal hb
            | exact hmY
            | exact hK2
            | (rw [ha]; exact hb)
      _ = ENNReal.ofReal (M₂ / T.γ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          congr 1
          rw [hM₂def]
          field_simp
  -- assemble
  have hmain := lintegral_double_le_of_split (k := fun x y => (freeKernel u (x - y) - c) ^ 2)
    (fun x y => sq_nonneg _) (((measurable_freeKernel_sub u).sub measurable_const).pow_const 2)
    (fun x y => by simp only [freeKernel, norm_sub_rev]) hYm
    ((F.measurable_V' n).indicator hseedm) hAm hS'0 hS'S hA0 hsplit hrowY
  refine hmain.trans ?_
  have h2 : 2 * R * ∫⁻ x, ENNReal.ofReal (A x) ≤ ENNReal.ofReal (δ / 2) := by
    have hle : 2 * (M₂ / T.γ n) * (η * (Real.exp 1 * T.γ n) * Vb) ≤ δ / 2 := by
      have e : 2 * (M₂ / T.γ n) * (η * (Real.exp 1 * T.γ n) * Vb) =
          η * (2 * M₂ * Real.exp 1 * Vb) := by field_simp
      rw [e]
      have hη2 : η ≤ δ / (4 * M₂ * Real.exp 1 * Vb) := by rw [hη]; exact min_le_right _ _
      have hpos : 0 < 2 * M₂ * Real.exp 1 * Vb := by positivity
      calc η * (2 * M₂ * Real.exp 1 * Vb) ≤ δ / (4 * M₂ * Real.exp 1 * Vb) *
            (2 * M₂ * Real.exp 1 * Vb) := mul_le_mul_of_nonneg_right hη2 hpos.le
        _ = δ / 2 := by field_simp; ring
    calc 2 * R * ∫⁻ x, ENNReal.ofReal (A x)
        ≤ 2 * R * ENNReal.ofReal (η * (Real.exp 1 * T.γ n) * Vb) := by gcongr
      _ = ENNReal.ofReal (2 * (M₂ / T.γ n) * (η * (Real.exp 1 * T.γ n) * Vb)) := by
          rw [hR, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hle
  calc (∫⁻ x, ∫⁻ y, ENNReal.ofReal (S x * S y * (freeKernel u (x - y) - c) ^ 2)) +
        2 * R * ∫⁻ x, ENNReal.ofReal (A x)
      ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add (hnHS i u hu0) h2
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end FinalStage

end LTFixedRank
