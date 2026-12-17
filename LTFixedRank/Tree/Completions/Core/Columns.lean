import LTFixedRank.Tree.Completions.Core.Defs
import LTFixedRank.Tree.Completions.Columns

/-!
# Mixed entries and the completion error of a core node

The lemmas of `Columns.lean` for a `CoreNode`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace CoreNode

variable (P : CoreNode C)

/-- Eventually `μ_i ≥ 2πγ` on every site. -/
theorem mass_ge : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites, 2 * Real.pi * T.γ n ≤ P.hyp.μ n i := by
  refine (Filter.eventually_all_finset P.sites).2 fun i hi => ?_
  have h := (P.hyp.mass i hi).eventually (lt_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0))
  filter_upwards [h] with n hn
  have hγ := T.γ_pos n
  have h4 : 0 < 4 * Real.pi * T.γ n := by positivity
  have : 1 / 2 < P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
  rw [lt_div_iff₀ h4] at this
  linarith

/-- `K(e^t D) ≤ K(e^{lo} D)` for `t ≥ lo`, `D > 0`. -/
theorem besselK0_le_lo {lo t D : ℝ} (ht : lo ≤ t) (hD : 0 < D) :
    besselK0 (Real.exp t * D) ≤ besselK0 (Real.exp lo * D) :=
  besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht) hD.le)

theorem dist_pos (n : ℕ) {i k : Fin F.q} (hi : i ∈ P.sites) (hk : k ∈ P.sites) (hik : i ≠ k) :
    0 < C.dist n i k :=
  norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n i hi k hk hik))

/-- **Mixed entries**: `c_ik = (1 + o(1)) K(e^t D_ik)` on the window. -/
theorem compC_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
    ∀ i ∈ P.sites, ∀ k ∈ P.sites, i ≠ k →
      |P.compC n i k t - besselK0 (Real.exp t * C.dist n i k)| ≤
        ε * besselK0 (Real.exp t * C.dist n i k) := by
  intro ε hε
  filter_upwards [P.hyp.neutral (1 / 2) (by norm_num), P.hyp.mixed (ε / 4) (by positivity),
    P.mass_ge] with n hN hM hμ t ht i hi k hk hik
  have hγ := T.γ_pos n
  obtain ⟨-, -, hζi⟩ := compVec_spec (P.hyp.norm_w n i) (hN t ht i hi) le_rfl
  obtain ⟨hwk, -, hζk⟩ := compVec_spec (P.hyp.norm_w n k) (hN t ht k hk) le_rfl
  obtain ⟨hwi, -, -⟩ := compVec_spec (P.hyp.norm_w n i) (hN t ht i hi) le_rfl
  set m := chargeWeight (P.hyp.μ n) i k with hm_def
  set K := besselK0 (Real.exp t * C.dist n i k) with hK_def
  have hK0 : 0 ≤ K := besselK0_nonneg _
  have hm : T.γ n ≤ m := chargeWeight_ge hγ (hμ i hi) (hμ k hk)
  have hm0 : 0 < m := hγ.trans_le hm
  set A := P.hyp.A n i k t
  set R := A - (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k) with hR_def
  have hR : ‖R‖ ≤ ε / 4 * T.γ n * K := hM t ht i hi k hk hik
  set ζi := P.zeta n i t
  set ζk := P.zeta n k t
  have hdec : ⟪ζi, A ζk⟫_ℝ = m * K + ⟪ζi, R ζk⟫_ℝ := by
    have e : A = (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k) + R := by
      rw [hR_def]; abel
    rw [e, ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply,
      rankOneOp_apply, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪P.hyp.w n k, ζk⟫_ℝ = 1 := hwk
    have h2 : ⟪ζi, P.hyp.w n i⟫_ℝ = 1 := by rw [real_inner_comm]; exact hwi
    rw [h1, h2]; ring
  have hc : P.compC n i k t = m⁻¹ * ⟪ζi, A ζk⟫_ℝ := by
    simp only [compC, if_neg hik]; rfl
  have hRz : |⟪ζi, R ζk⟫_ℝ| ≤ ε * T.γ n * K := by
    calc |⟪ζi, R ζk⟫_ℝ| ≤ ‖ζi‖ * ‖R ζk‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * (‖R‖ * 2) := by
          gcongr
          · exact hζi
          · exact (R.le_opNorm _).trans (by gcongr; exact hζk)
      _ ≤ 2 * (ε / 4 * T.γ n * K * 2) := by gcongr
      _ = ε * T.γ n * K := by ring
  rw [hc, hdec, mul_add, inv_mul_cancel_left₀ hm0.ne', add_sub_cancel_left, abs_mul,
    abs_of_pos (inv_pos.2 hm0)]
  calc m⁻¹ * |⟪ζi, R ζk⟫_ℝ| ≤ m⁻¹ * (ε * T.γ n * K) := by gcongr
    _ = (T.γ n / m) * (ε * K) := by ring
    _ ≤ 1 * (ε * K) := by
        gcongr
        rw [div_le_one hm0]; exact hm
    _ = ε * K := one_mul _

/-! #### The joint neutral block -/

theorem siteNeutral_apply (n : ℕ) (S : Finset (Fin F.q)) (x : SiteSpace F.q) (i : Fin F.q) :
    P.siteNeutral n S x i = if i ∈ S then neutralProj (P.hyp.w n i) (x i) else 0 := by
  rw [siteNeutral, blockOp_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
  · rfl

theorem siteNeutral_idem (n : ℕ) (S : Finset (Fin F.q)) :
    P.siteNeutral n S ∘L P.siteNeutral n S = P.siteNeutral n S := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  rw [ContinuousLinearMap.comp_apply, P.siteNeutral_apply, P.siteNeutral_apply]
  by_cases hi : i ∈ S
  · simp only [if_pos hi]; exact neutralProj_idem (P.hyp.norm_w n i) _
  · simp only [if_neg hi]

/-- `Π A_S Π`. -/
def jointB (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) : SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  P.siteNeutral n S ∘L blockOp (fun i k => P.hyp.A n i k t) S ∘L P.siteNeutral n S

theorem jointNeutral_eq (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) :
    P.jointNeutral n S t = 1 - P.jointB n S t := by
  have h := P.siteNeutral_idem n S
  rw [jointNeutral, jointB, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  have e : (1 : SiteSpace F.q →L[ℝ] SiteSpace F.q) ∘L P.siteNeutral n S = P.siteNeutral n S :=
    ContinuousLinearMap.id_comp _
  rw [e, h]
  abel

theorem jointB_apply (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) (x : SiteSpace F.q) (i : Fin F.q) :
    P.jointB n S t x i = if i ∈ S then ∑ k ∈ S, (neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L
      neutralProj (P.hyp.w n k)) (x k) else 0 := by
  rw [jointB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    P.siteNeutral_apply, blockOp_apply]
  split_ifs with hi
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [P.siteNeutral_apply, if_pos hk]
    rfl
  · rfl

theorem norm_jointB_le (n : ℕ) (S : Finset (Fin F.q)) (t : ℝ) :
    ‖P.jointB n S t‖ ≤ ∑ i ∈ S, ∑ k ∈ S, ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L
      neutralProj (P.hyp.w n k)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg _) fun x => ?_
  refine (norm_le_sum_norm _).trans ?_
  simp_rw [P.jointB_apply, apply_ite norm, norm_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact PiLp.norm_apply_le x k)

/-- Eventually on the window, every block of `Π A_S Π` has norm at most `ε`. -/
theorem jointB_blocks_le (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S,
      ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L neutralProj (P.hyp.w n k)‖ ≤ ε := by
  filter_upwards [P.hyp.neutral ε hε, P.hyp.mixed ε hε, P.hyp.sep_far 1 one_pos]
    with n hN hM hF t ht i hi k hk
  by_cases hik : i = k
  · subst hik
    exact (norm_QBQ_le (P.hyp.norm_w n i) _).trans (hN t ht i (hS hi))
  have hi' := hS hi
  have hk' := hS hk
  set Q := neutralProj (P.hyp.w n i)
  set Qk := neutralProj (P.hyp.w n k)
  set m := chargeWeight (P.hyp.μ n) i k
  set K := besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
  set R := P.hyp.A n i k t - (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k) with hR_def
  have hR : ‖R‖ ≤ ε * T.γ n * K := hM t ht i hi' k hk' hik
  have e : Q ∘L P.hyp.A n i k t ∘L Qk = Q ∘L R ∘L Qk := by
    have eA : P.hyp.A n i k t = (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k) + R := by
      rw [hR_def]; abel
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eA,
      ContinuousLinearMap.add_apply, map_add, ContinuousLinearMap.smul_apply, map_smul,
      neutralProj_rankOneOp (P.hyp.norm_w n i), smul_zero, zero_add]
    rfl
  have hD := P.dist_pos n hi' hk' hik
  have hKle : T.γ n * K ≤ 1 := by
    have := hF i hi' k hk' hik
    have h2 : K ≤ besselK0 (Real.exp (P.hyp.lo n) * ‖C.x n i - C.x n k‖) :=
      besselK0_le_lo ht.1 hD
    nlinarith [T.γ_pos n]
  rw [e]
  calc ‖Q ∘L R ∘L Qk‖ ≤ ‖Q‖ * (‖R‖ * ‖Qk‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖R‖ * 1) := by
        gcongr
        · exact norm_neutralProj_le (P.hyp.norm_w n i)
        · exact norm_neutralProj_le (P.hyp.norm_w n k)
    _ ≤ ε * (T.γ n * K) := by rw [one_mul, mul_one]; linarith
    _ ≤ ε * 1 := by gcongr
    _ = ε := mul_one ε

/-- Eventually on the window, `‖Π A_S Π‖ ≤ 1/2`. -/
theorem norm_jointB_le_half (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ‖P.jointB n S t‖ ≤ 1 / 2 := by
  set ε : ℝ := 1 / (2 * ((S.card : ℝ) ^ 2 + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (S.card : ℝ)]
  filter_upwards [P.jointB_blocks_le S hS hε0 hε1] with n hn t ht
  refine (P.norm_jointB_le n S t).trans ?_
  calc ∑ i ∈ S, ∑ k ∈ S, ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L
        neutralProj (P.hyp.w n k)‖ ≤ ∑ i ∈ S, ∑ k ∈ S, ε :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => hn t ht i hi k hk
    _ = (S.card : ℝ) ^ 2 * ε := by simp [Finset.sum_const]; ring
    _ ≤ 1 / 2 := by
        rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-! #### `E ≥ 0` and the column bound -/

theorem compE_nonneg (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ v : S → ℝ,
      0 ≤ ∑ i : S, ∑ k : S, v i * P.compE n S i k t * v k := by
  filter_upwards [P.norm_jointB_le_half S hS] with n hn t ht v
  have hB : ‖P.jointB n S t‖ < 1 := (hn t ht).trans_lt (by norm_num)
  set a : Fin F.q → ℝ := fun i => (Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹
  set N := Ring.inverse (P.jointNeutral n S t)
  set y : SiteSpace F.q := ∑ i : S, (v i * a i) • P.column n S i t
  have h := inner_inverse_one_sub_nonneg hB y
  rw [← P.jointNeutral_eq] at h
  have e : ⟪y, N y⟫_ℝ = ∑ i : S, ∑ k : S, v i * P.compE n S i k t * v k := by
    simp only [y, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, compE]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [a, N]
    ring
  rw [← e]; exact h

/-- `‖X_{·i}‖ ≤ 2 ε γ W_i^S` when the `mixed` remainders are at most `ε γ K` and `‖ζ_i‖ ≤ 2`. -/
theorem norm_column_le (n : ℕ) (S : Finset (Fin F.q)) (i : Fin F.q) (t : ℝ) {ε : ℝ}
    (hζ : ‖P.zeta n i t‖ ≤ 2)
    (hM : ∀ k ∈ S, k ≠ i → ‖P.hyp.A n k i t - (chargeWeight (P.hyp.μ n) k i *
        besselK0 (Real.exp t * ‖C.x n k - C.x n i‖)) • rankOneOp (P.hyp.w n k) (P.hyp.w n i)‖ ≤
      ε * T.γ n * besselK0 (Real.exp t * ‖C.x n k - C.x n i‖)) :
    ‖P.column n S i t‖ ≤ 2 * ε * T.γ n * C.colWeight n S i t := by
  refine (norm_le_sum_norm _).trans ?_
  have e : ∀ k, ‖P.column n S i t k‖ = if k ∈ S.erase i then
      ‖neutralProj (P.hyp.w n k) (P.hyp.A n k i t (P.zeta n i t))‖ else 0 := fun k => by
    have : P.column n S i t k = if k ∈ S ∧ k ≠ i then
        neutralProj (P.hyp.w n k) (P.hyp.A n k i t (P.zeta n i t)) else 0 := rfl
    rw [this]
    by_cases h : k ∈ S ∧ k ≠ i
    · have h' : k ∈ S.erase i := Finset.mem_erase.2 ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h']
    · have h' : k ∉ S.erase i := fun h' => h ⟨(Finset.mem_erase.1 h').2, (Finset.mem_erase.1 h').1⟩
      rw [if_neg h, if_neg h', norm_zero]
  simp_rw [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ShallowCells.colWeight, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hki, hkS⟩ := Finset.mem_erase.1 hk
  set R := P.hyp.A n k i t - (chargeWeight (P.hyp.μ n) k i *
    besselK0 (Real.exp t * ‖C.x n k - C.x n i‖)) • rankOneOp (P.hyp.w n k) (P.hyp.w n i) with hR
  have e2 : neutralProj (P.hyp.w n k) (P.hyp.A n k i t (P.zeta n i t)) =
      neutralProj (P.hyp.w n k) (R (P.zeta n i t)) := by
    simp only [hR, ContinuousLinearMap.sub_apply, map_sub, ContinuousLinearMap.smul_apply,
      map_smul, neutralProj_rankOneOp (P.hyp.norm_w n k), smul_zero, sub_zero]
  rw [e2]
  have hd : ‖C.x n k - C.x n i‖ = C.dist n i k := by rw [ShallowCells.dist, norm_sub_rev]
  calc ‖neutralProj (P.hyp.w n k) (R (P.zeta n i t))‖ ≤ ‖R (P.zeta n i t)‖ :=
        norm_neutralProj_apply_le (P.hyp.norm_w n k) _
    _ ≤ ‖R‖ * ‖P.zeta n i t‖ := R.le_opNorm _
    _ ≤ (ε * T.γ n * besselK0 (Real.exp t * ‖C.x n k - C.x n i‖)) * 2 := by
        gcongr
        · exact (norm_nonneg _).trans (hM k hkS hki)
        · exact hM k hkS hki
    _ = 2 * ε * T.γ n * besselK0 (Real.exp t * C.dist n i k) := by rw [hd]; ring

theorem compE_col (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S,
      |P.compE n S i k t| ≤ K * T.γ n * C.colWeight n S i t * C.colWeight n S k t := by
  refine ⟨8, ?_⟩
  filter_upwards [P.norm_jointB_le_half S hS, P.hyp.neutral (1 / 2) (by norm_num),
    P.hyp.mixed 1 one_pos, P.mass_ge] with n hB hN hM hμ t ht i hi k hk
  have hγ := T.γ_pos n
  have hi' := hS hi
  have hk' := hS hk
  have hζ : ∀ l ∈ P.sites, ‖P.zeta n l t‖ ≤ 2 := fun l hl =>
    (compVec_spec (P.hyp.norm_w n l) (hN t ht l hl) le_rfl).2.2
  have hcol : ∀ l ∈ S, ‖P.column n S l t‖ ≤ 2 * T.γ n * C.colWeight n S l t := fun l hl => by
    have := P.norm_column_le n S l t (ε := 1) (hζ l (hS hl))
      (fun k' hk' hkl => by simpa using hM t ht k' (hS hk') l (hS hl) hkl)
    simpa using this
  have hBt : ‖P.jointB n S t‖ < 1 := (hB t ht).trans_lt (by norm_num)
  have hNinv : ‖Ring.inverse (P.jointNeutral n S t) (P.column n S k t)‖ ≤
      2 * ‖P.column n S k t‖ := by
    have := norm_inverse_one_sub_apply_le hBt (P.column n S k t)
    rw [← P.jointNeutral_eq] at this
    have h2 : 1 / 2 ≤ 1 - ‖P.jointB n S t‖ := by linarith [hB t ht]
    nlinarith [norm_nonneg (Ring.inverse (P.jointNeutral n S t) (P.column n S k t))]
  have ha : ∀ l ∈ P.sites, (Real.sqrt (chargeWeight (P.hyp.μ n) l l))⁻¹ ≤ (Real.sqrt (T.γ n))⁻¹ :=
    fun l hl => inv_anti₀ (Real.sqrt_pos.2 hγ)
      (Real.sqrt_le_sqrt (chargeWeight_ge hγ (hμ l hl) (hμ l hl)))
  have hW : ∀ l, 0 ≤ C.colWeight n S l t := fun l =>
    Finset.sum_nonneg fun _ _ => besselK0_nonneg _
  have hsq : (Real.sqrt (T.γ n))⁻¹ * (Real.sqrt (T.γ n))⁻¹ = (T.γ n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hγ.le]
  set g := (Real.sqrt (T.γ n))⁻¹
  set αi := (Real.sqrt (chargeWeight (P.hyp.μ n) i i))⁻¹
  set αk := (Real.sqrt (chargeWeight (P.hyp.μ n) k k))⁻¹
  set I := ⟪P.column n S i t, Ring.inverse (P.jointNeutral n S t) (P.column n S k t)⟫_ℝ
  have hαi : 0 ≤ αi := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hαk : 0 ≤ αk := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hI : |I| ≤ (2 * T.γ n * C.colWeight n S i t) * (2 * (2 * T.γ n * C.colWeight n S k t)) :=
    calc |I| ≤ ‖P.column n S i t‖ * ‖Ring.inverse (P.jointNeutral n S t) (P.column n S k t)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * T.γ n * C.colWeight n S i t) * (2 * ‖P.column n S k t‖) :=
          mul_le_mul (hcol i hi) hNinv (norm_nonneg _) (by have := hW i; positivity)
      _ ≤ (2 * T.γ n * C.colWeight n S i t) * (2 * (2 * T.γ n * C.colWeight n S k t)) := by
          have := hW i; gcongr; exact hcol k hk
  have e : P.compE n S i k t = αi * αk * I := rfl
  rw [e, abs_mul, abs_mul, abs_of_nonneg hαi, abs_of_nonneg hαk]
  have hg : αi * αk ≤ g * g :=
    mul_le_mul (ha i hi') (ha k hk') hαk (inv_nonneg.2 (Real.sqrt_nonneg _))
  calc αi * αk * |I| ≤ g * g * ((2 * T.γ n * C.colWeight n S i t) *
        (2 * (2 * T.γ n * C.colWeight n S k t))) :=
        mul_le_mul hg hI (abs_nonneg _) (by positivity)
    _ = 8 * T.γ n * C.colWeight n S i t * C.colWeight n S k t := by
        rw [hsq]; field_simp; ring

end CoreNode

end LTFixedRank
