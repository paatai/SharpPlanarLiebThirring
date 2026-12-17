import LTFixedRank.Tree.Completions.Endpoints
import LTFixedRank.Tree.Termination.Sep

/-!
# Trial vectors and the top-node estimates used by the charge gap

Paper, Section 6.6, first paragraph. Ingredients of `charge_gap` (`Crossing.lean`):

* `ChargeGap.trialVec U α y = Σ_{i ∈ U} α_i e_i y_i` and the trial form
  `trialA = Σ_{i,k ∈ U} α_i α_k ⟨A_ik(t) y_k, y_i⟩`, which is antitone in `t` on the window when the
  `y_i` lie in the support spaces (`−∂_t A ≥ 0`, `trialA_antitoneOn`);
* the slope bound `f(b) - f(a) ≥ (b - a)/2` for `|f' - 1| ≤ 1/2`;
* the window `[log(h/2), log 2] ⊆ [lo, hi]` of the top node (`topWindow_mem`);
* masses `2πγ ≤ μ_i ≤ 8πγ`, completed charges `‖ζ_i‖ ≤ 2`, and the mixed blocks
  `‖A_ik(t)‖ ≤ 5γ K(e^t D_ik)`;
* `K(z) ≤ δ` for `z ≥ c/γ`, eventually.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

open SiteSpace

namespace ChargeGap

/-! ### Trial vectors -/

section TrialVec

variable {q : ℕ}

/-- `Σ_{i ∈ U} α_i e_i y_i`. -/
def trialVec (U : Finset (Fin q)) (α : Fin q → ℝ) (y : Fin q → L2) : SiteSpace q :=
  ∑ i ∈ U, α i • sing i (y i)

theorem trialVec_apply (U : Finset (Fin q)) (α : Fin q → ℝ) (y : Fin q → L2) (k : Fin q) :
    trialVec U α y k = if k ∈ U then α k • y k else 0 := by
  rw [trialVec, sum_apply']
  simp only [PiLp.smul_apply, sing_apply, smul_ite, smul_zero]
  exact Finset.sum_ite_eq U k (fun i => α i • y i)

theorem trialVec_of_not_mem (U : Finset (Fin q)) (α : Fin q → ℝ) (y : Fin q → L2) {k : Fin q}
    (hk : k ∉ U) : trialVec U α y k = 0 := by
  rw [trialVec_apply, if_neg hk]

theorem inner_blockOp_trialVec (B : Fin q → Fin q → L2 →L[ℝ] L2) {U G : Finset (Fin q)}
    (hUG : U ⊆ G) (α : Fin q → ℝ) (y : Fin q → L2) :
    ⟪blockOp B G (trialVec U α y), trialVec U α y⟫_ℝ =
      ∑ i ∈ U, ∑ k ∈ U, α i * α k * ⟪B i k (y k), y i⟫_ℝ := by
  rw [inner_blockOp_of_support B hUG (fun i hi => trialVec_of_not_mem U α y hi), inner_blockOp]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  rw [trialVec_apply, trialVec_apply, if_pos hi, if_pos hk, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem norm_trialVec_sq (U : Finset (Fin q)) (α : Fin q → ℝ) (y : Fin q → L2) :
    ‖trialVec U α y‖ ^ 2 = ∑ i ∈ U, α i ^ 2 * ‖y i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  have e : ∀ k, ⟪trialVec U α y k, trialVec U α y k⟫_ℝ =
      if k ∈ U then α k ^ 2 * ‖y k‖ ^ 2 else 0 := fun k => by
    rw [trialVec_apply]
    split_ifs
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · simp
  simp_rw [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end TrialVec

/-! ### Scalar facts -/

/-- A function with `|f' - 1| ≤ 1/2` on an interval grows at least at rate `1/2`. -/
theorem half_le_sub_of_abs_deriv {f : ℝ → ℝ} {lo hi : ℝ}
    (h : ∀ t ∈ Set.Icc lo hi, |deriv f t - 1| ≤ 1 / 2) {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b)
    (hb : b ≤ hi) : (b - a) / 2 ≤ f b - f a := by
  have hd : ∀ τ ∈ Set.Icc lo hi, DifferentiableAt ℝ f τ := fun τ hτ =>
    differentiableAt_of_deriv_ne_zero (by have := (abs_le.1 (h τ hτ)).1; linarith)
  have hsub : Set.Icc a b ⊆ Set.Icc lo hi := Set.Icc_subset_Icc ha hb
  set g : ℝ → ℝ := fun τ => f τ - τ / 2
  have hgd : ∀ τ ∈ Set.Icc a b, HasDerivAt g (deriv f τ - 1 / 2) τ := fun τ hτ => by
    have := (hd τ (hsub hτ)).hasDerivAt.fun_sub ((hasDerivAt_id' τ).div_const 2)
    simpa [g] using this
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun τ hτ => (hgd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hgd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ => ?_
    rw [(hgd τ (interior_subset hτ)).deriv]
    have := (abs_le.1 (h τ (hsub (interior_subset hτ)))).1; linarith
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [g] at this
  linarith

theorem one_sub_inv_le_log {y : ℝ} (hy : 0 < y) : 1 - y⁻¹ ≤ Real.log y := by
  have := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
  rw [Real.log_inv] at this
  linarith

/-- `K(z) ≤ δ` for `z ≥ c/γ`, eventually. -/
theorem besselK0_le_of_ge {j : ℕ} (T : OptSeq j) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ z, c / T.γ n ≤ z → besselK0 z ≤ δ := by
  have hlim := T.γ_lim.eventually (ge_mem_nhds (show (0 : ℝ) < c * δ / 24 by positivity))
  filter_upwards [hlim] with n hn z hz
  have hγ := T.γ_pos n
  have hz0 : 0 < z := (div_pos hc hγ).trans_le hz
  have h1 := mul_exp_quarter_mul_besselK0_le hz0
  have h2 : 1 ≤ Real.exp (z / 4) := Real.one_le_exp (by positivity)
  have h3 : z * besselK0 z ≤ 24 := by
    have := besselK0_nonneg z
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hz0.le this)]
  have h4 : c ≤ T.γ n * z := by rwa [div_le_iff₀ hγ, mul_comm] at hz
  -- `c K ≤ γ z K ≤ 24 γ ≤ c δ`
  have h5 : c * besselK0 z ≤ c * δ := by
    have := besselK0_nonneg z
    nlinarith [mul_le_mul_of_nonneg_right h4 this]
  exact le_of_mul_le_mul_left h5 hc

/-! ### The top node -/

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} (C : ShallowCells F)

/-- The trial form `Σ_{i,k ∈ U} α_i α_k ⟨A_ik(t) y_k, y_i⟩` of the top blocks. -/
def trialA (n : ℕ) (U : Finset (Fin F.q)) (α : Fin F.q → ℝ) (y : Fin F.q → L2) (t : ℝ) : ℝ :=
  ∑ i ∈ U, ∑ k ∈ U, α i * α k * ⟪C.topBlock n i k t (y k), y i⟫_ℝ

/-- `−∂_t A ≥ 0`: trial forms of vectors in the support spaces are antitone on the window. -/
theorem trialA_antitoneOn : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ (U : Finset (Fin F.q)) (α : Fin F.q → ℝ)
    (y : Fin F.q → L2), (∀ i ∈ U, C.topNode.hyp.P n i (y i) = y i) →
      AntitoneOn ((trialA C) n U α y) (Set.Icc (C.topLo n) (C.topHi n)) := by
  filter_upwards [C.topNode.hyp.strict_anti, C.topNode.hyp.smooth] with n hanti hsm U α y hy
  have hD : ∀ τ ∈ Set.Icc (C.topLo n) (C.topHi n), HasDerivAt ((trialA C) n U α y)
      ⟪blockOp (fun i i' => deriv (C.topNode.hyp.A n i i') τ) C.topNode.sites (trialVec U α y),
        trialVec U α y⟫_ℝ τ := by
    intro τ hτ
    have hS := TreeNode.smoothAt_of_window (S := C.topNode.sites) subset_rfl hsm hτ
    rw [inner_blockOp_trialVec _ (show U ⊆ C.topNode.sites from Finset.subset_univ U)]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ => ?_
    have hA := (TreeNode.differentiableAt_A hS (Finset.mem_univ i) (Finset.mem_univ k)).hasDerivAt
    have h1 := (hA.clm_apply (hasDerivAt_const τ (y k))).inner ℝ (hasDerivAt_const τ (y i))
    simp only [inner_zero_right, map_zero, add_zero, zero_add] at h1
    exact h1.const_mul (α i * α k)
  have hneg : ∀ τ ∈ Set.Icc (C.topLo n) (C.topHi n),
      ⟪blockOp (fun i i' => deriv (C.topNode.hyp.A n i i') τ) C.topNode.sites (trialVec U α y),
        trialVec U α y⟫_ℝ ≤ 0 := by
    intro τ hτ
    by_cases hx : trialVec U α y = 0
    · rw [hx, inner_zero_right]
    refine (hanti τ hτ _ hx (fun i hi => absurd (Finset.mem_univ i) hi) fun i => ?_).le
    rw [trialVec_apply]
    split_ifs with hi
    · rw [map_smul, hy i hi]
    · rw [map_zero]
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun τ hτ => (hD τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hD τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    fun τ hτ => ?_
  rw [(hD τ (interior_subset hτ)).deriv]
  exact hneg τ (interior_subset hτ)

/-- The top window contains `[log(h/2), log 2]`. -/
theorem topWindow_mem : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.log (F.h n / 2) ≤ t →
    t ≤ Real.log 2 → t ∈ Set.Icc (C.topLo n) (C.topHi n) := by
  filter_upwards [T.γ_lim.eventually (ge_mem_nhds one_pos)] with n hγ1 t ht1 ht2
  have hh := F.h_pos n
  have hh1 := F.h_le_one n
  set g := T.γ n ^ (-(1 / 2 : ℝ))
  have hg : 1 ≤ g := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (T.γ_pos n) hγ1 (by norm_num)
  constructor
  · show Real.log (F.h n ^ 2 * Real.exp (-g) / 2) + 1 ≤ t
    rw [← Real.log_exp 1, ← Real.log_mul (by positivity) (by positivity)]
    refine le_trans (Real.log_le_log (by positivity) ?_) ht1
    have he : Real.exp (-g) * Real.exp 1 ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have : F.h n * (Real.exp (-g) * Real.exp 1) ≤ 1 := by nlinarith [Real.exp_pos (-g), Real.exp_pos 1]
    nlinarith
  · show t ≤ Real.log (2 * (F.h n)⁻¹ * Real.exp g) - 1
    rw [← Real.log_exp 1, ← Real.log_div (by positivity) (by positivity)]
    refine ht2.trans (Real.log_le_log (by norm_num) ?_)
    have he : Real.exp 1 ≤ Real.exp g := Real.exp_le_exp.2 hg
    have hi : 1 ≤ (F.h n)⁻¹ := one_le_inv₀ hh |>.2 hh1
    rw [le_div_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_pos 1]

/-- `2πγ ≤ μ_i ≤ 8πγ`, eventually. -/
theorem topMass_bounds : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    2 * Real.pi * T.γ n ≤ C.topMass n i ∧ C.topMass n i ≤ 8 * Real.pi * T.γ n := by
  rw [eventually_all]
  intro i
  have h := (C.top_mass i (Finset.mem_univ i)).eventually
    (Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h] with n hn
  have hγ := T.γ_pos n
  have h4 : 0 < 4 * Real.pi * T.γ n := by positivity
  obtain ⟨h1, h2⟩ := hn
  have h1' : 1 / 2 < C.topMass n i / (4 * Real.pi * T.γ n) := by linarith
  have h2' : C.topMass n i / (4 * Real.pi * T.γ n) < 2 := by linarith
  rw [lt_div_iff₀ h4] at h1'
  rw [div_lt_iff₀ h4] at h2'
  constructor <;> linarith

theorem chargeWeight_le {q : ℕ} {μ : Fin q → ℝ} {γ : ℝ} {i k : Fin q} (hi0 : 0 ≤ μ i)
    (hk0 : 0 ≤ μ k) (hi : μ i ≤ 8 * Real.pi * γ) (hk : μ k ≤ 8 * Real.pi * γ) :
    chargeWeight μ i k ≤ 4 * γ := by
  unfold chargeWeight
  rw [div_le_iff₀ (by positivity)]
  have hγ : 0 ≤ 8 * Real.pi * γ := hi0.trans hi
  calc Real.sqrt (μ i * μ k) ≤ Real.sqrt ((8 * Real.pi * γ) * (8 * Real.pi * γ)) :=
        Real.sqrt_le_sqrt (mul_le_mul hi hk hk0 hγ)
    _ = 4 * γ * (2 * Real.pi) := by rw [Real.sqrt_mul_self hγ]; ring

theorem chargeWeight_self {q : ℕ} {μ : Fin q → ℝ} {i : Fin q} (hi : 0 ≤ μ i) :
    chargeWeight μ i i = μ i / (2 * Real.pi) := by
  rw [chargeWeight, Real.sqrt_mul_self hi]

theorem norm_rankOneOp_le (v w : L2) : ‖rankOneOp v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [rankOneOp_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪w, x⟫_ℝ| * ‖v‖ ≤ ‖w‖ * ‖x‖ * ‖v‖ := by gcongr; exact abs_real_inner_le_norm _ _
    _ = ‖v‖ * ‖w‖ * ‖x‖ := by ring

/-- The mixed top blocks: `‖A_ik(t)‖ ≤ 5 γ K(e^t D_ik)` on the window. -/
theorem norm_topBlock_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n),
    ∀ i k, i ≠ k → ‖C.topBlock n i k t‖ ≤ 5 * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) := by
  filter_upwards [C.topBlock_mixed 1 one_pos, (topMass_bounds C)] with n hM hμ t ht i k hik
  set K := besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
  set m := chargeWeight (C.topMass n) i k
  have hK := besselK0_nonneg (Real.exp t * ‖C.x n i - C.x n k‖)
  have hγ := T.γ_pos n
  have hm : m ≤ 4 * T.γ n := chargeWeight_le (C.topMass_nonneg n i) (C.topMass_nonneg n k)
    (hμ i).2 (hμ k).2
  have h1 : ‖C.topBlock n i k t - (m * K) • rankOneOp (C.topW n i) (C.topW n k)‖ ≤
      1 * T.γ n * K := hM t ht i (Finset.mem_univ i) k (Finset.mem_univ k) hik
  have hm0 : 0 ≤ m := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have h2 : ‖(m * K) • rankOneOp (C.topW n i) (C.topW n k)‖ ≤ m * K := by
    have hR : ‖rankOneOp (C.topW n i) (C.topW n k)‖ ≤ 1 := by
      have := norm_rankOneOp_le (C.topW n i) (C.topW n k)
      rwa [C.topW_norm, C.topW_norm, one_mul] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hK)]
    calc m * K * ‖rankOneOp (C.topW n i) (C.topW n k)‖ ≤ m * K * 1 :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg hm0 hK)
      _ = m * K := mul_one _
  have h3 : m * K ≤ 4 * T.γ n * K := mul_le_mul_of_nonneg_right hm hK
  calc ‖C.topBlock n i k t‖ = ‖(C.topBlock n i k t - (m * K) • rankOneOp (C.topW n i) (C.topW n k)) +
        (m * K) • rankOneOp (C.topW n i) (C.topW n k)‖ := by rw [sub_add_cancel]
    _ ≤ ‖C.topBlock n i k t - (m * K) • rankOneOp (C.topW n i) (C.topW n k)‖ +
        ‖(m * K) • rankOneOp (C.topW n i) (C.topW n k)‖ := norm_add_le _ _
    _ ≤ 1 * T.γ n * K + m * K := add_le_add h1 h2
    _ ≤ 5 * T.γ n * K := by linarith

/-- `‖ζ_i(t)‖ ≤ 2` and `⟨w_i, ζ_i(t)⟩ = 1` on the window. -/
theorem zeta_bounds : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n), ∀ i,
    ‖C.topNode.zeta n i t‖ ≤ 2 ∧ ⟪C.topW n i, C.topNode.zeta n i t⟫_ℝ = 1 := by
  filter_upwards [C.topBlock_neutral (1 / 2) (by norm_num)] with n hN t ht i
  obtain ⟨h1, -, h2⟩ := compVec_spec (C.topW_norm n i) (hN t ht i (Finset.mem_univ i)) le_rfl
  exact ⟨h2, h1⟩

end ChargeGap

end LTFixedRank
