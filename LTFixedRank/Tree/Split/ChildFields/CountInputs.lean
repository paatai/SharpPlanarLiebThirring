import LTFixedRank.Tree.Split.ChildFields.Geometry
import LTFixedRank.Tree.Split.ChildFields.FastInputs
import LTFixedRank.Tree.Split.ChildFields.D0
import LTFixedRank.Tree.Completions.Columns
import LTFixedRank.Tree.Completions.Inertia

/-!
# Analytic inputs of the count transfer

Paper, Section 6.3, "Inertia at each assigned parent root" and "Eliminating the slower sites".
The count transfer (`child_count_transfer`, `ChildFields/Counting.lean`) applies
`haynsworth_count` twice: to the fast sites, then to the slow sites. The analytic inputs, all on
the child window `[lo, hi]`, are:

* (a) `fast_neutral_neg`: the parent form `⟪(A - I)x, x⟫` is negative on nonzero fast-supported
  vectors orthogonal to the fast charges (the boost does not see them). So the boosted fast block
  has at most `|F|` nonnegative directions.
* (b) invertibility of `1 - boostOp`: `ChildData.fast_unit_child` (`FastInputs.lean`).
* (c1) `slow_gap`: the slow block of the fast-eliminated form is `≤ -cγL` below `1`.
* (c2) `slow_cross`: the child–slow cross block of the fast-eliminated form is
  `O(γ √(L d⁰))`.
* (c3) `d0_tendsto_zero`: `d⁰ → 0` (`d⁰ ≤ e^{-e^{cL}}`), so `δ = C_δ γ d⁰ → 0`.

Proof ingredients (namespace `CountInputsAux`):

* `form_le_of_entries`: a block form with diagonal entries `≤ a` and off-diagonal entries `≤ e`
  is `≤ a + e |G|`;
* `site_form_le`: on one site, with `‖Q A‖ ≤ 1/2` and completed charge `ζ`,
  `⟪A x, x⟫ ≤ (1 - κ/8) ‖x‖²` for `κ ≤ ⟪ζ, (1 - A) ζ⟫`, `κ ≤ 1` (split `x = ⟪w, x⟫ ζ + v`, the
  stationary `ζ` is orthogonal to the neutral `v`);
* `slow_compF_ge`: `f_s ≥ (g/4) L` on the child window for slow sites (`log p_s ≈ log H - l_s L`,
  `t ≥ log w - 1 ≈ log H - y L`, slope `≥ 1/2`);
* `inner_elim_sub_le`: the fast-elimination correction is
  `≤ ‖R_F‖ (Σ_f ‖A_if‖) (Σ_f ‖A_fk‖)`;
* `norm_A_le`: `‖A_ik‖ ≤ 5 γ K(e^t D_ik)` (`mixed`, masses `≤ 8πγ`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ChildData

/-- The slow sites `{l > y}`. -/
def slowSites (P : TreeNode C) (E : WideEq P) (y : ℝ) : Finset (Fin F.q) :=
  P.sitesWhere (y < E.l ·)

end ChildData

open ChildData

namespace CountInputsAux

/-! ### Block forms from entry bounds -/

theorem norm_sq_eq_sum_of_support {q : ℕ} {G : Finset (Fin q)} {x : SiteSpace q}
    (hx : ∀ i ∉ G, x i = 0) : ‖x‖ ^ 2 = ∑ i ∈ G, ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_subset (Finset.subset_univ G) fun i _ hi => by rw [hx i hi, norm_zero,
    sq, zero_mul]).symm

/-- A block form with diagonal entries `≤ a ‖x_i‖²` and off-diagonal entries
`≤ e ‖x_i‖ ‖x_k‖` is `≤ (a + e |G|) ‖x‖²`. -/
theorem form_le_of_entries {q : ℕ} (B : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q))
    {x : SiteSpace q} (hx : ∀ i ∉ G, x i = 0) {a e : ℝ} (he : 0 ≤ e)
    (hd : ∀ i ∈ G, ⟪B i i (x i), x i⟫_ℝ ≤ a * ‖x i‖ ^ 2)
    (ho : ∀ i ∈ G, ∀ k ∈ G, i ≠ k → ⟪B i k (x k), x i⟫_ℝ ≤ e * (‖x i‖ * ‖x k‖)) :
    ⟪blockOp B G x, x⟫_ℝ ≤ (a + e * G.card) * ‖x‖ ^ 2 := by
  rw [inner_blockOp, norm_sq_eq_sum_of_support hx]
  have hrow : ∀ i ∈ G, ∑ k ∈ G, ⟪B i k (x k), x i⟫_ℝ ≤
      a * ‖x i‖ ^ 2 + ∑ k ∈ G, e * ((‖x i‖ ^ 2 + ‖x k‖ ^ 2) / 2) := by
    intro i hi
    rw [← Finset.add_sum_erase G _ hi]
    have h2 : ∑ k ∈ G.erase i, ⟪B i k (x k), x i⟫_ℝ ≤
        ∑ k ∈ G.erase i, e * ((‖x i‖ ^ 2 + ‖x k‖ ^ 2) / 2) :=
      Finset.sum_le_sum fun k hk => (ho i hi k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk).symm).trans (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (‖x i‖ - ‖x k‖)]) he)
    have h3 : ∑ k ∈ G.erase i, e * ((‖x i‖ ^ 2 + ‖x k‖ ^ 2) / 2) ≤
        ∑ k ∈ G, e * ((‖x i‖ ^ 2 + ‖x k‖ ^ 2) / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i G) fun k _ _ => by positivity
    linarith [hd i hi]
  refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, Finset.sum_div,
    Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_div]
  ring

/-! ### One site -/

/-- On one site with `‖Q A‖ ≤ 1/2`: `⟪A x, x⟫ ≤ (1 - κ/8) ‖x‖²` for
`0 ≤ κ ≤ ⟪ζ, (1 - A) ζ⟫`, `κ ≤ 1`. -/
theorem site_form_le {w : L2} (hw : ‖w‖ = 1) {A : L2 →L[ℝ] L2}
    (hsym : ∀ x z : L2, ⟪A x, z⟫_ℝ = ⟪x, A z⟫_ℝ) (hQ : ‖neutralProj w ∘L A‖ ≤ 1 / 2) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : κ ≤ ⟪compVec w A, compVec w A - A (compVec w A)⟫_ℝ) (x : L2) :
    ⟪A x, x⟫_ℝ ≤ (1 - κ / 8) * ‖x‖ ^ 2 := by
  obtain ⟨hwζ, -, hζ⟩ := compVec_spec hw hQ le_rfl
  have hQAQ : ‖neutralProj w ∘L A ∘L neutralProj w‖ < 1 :=
    (norm_QBQ_le hw A).trans_lt (by linarith)
  have hunit : IsUnit (neutralOp w A) := by
    rw [neutralOp_eq hw]; exact isUnit_one_sub hQAQ
  set ζ := compVec w A
  set u := ζ - A ζ
  have hQu : neutralProj w u = 0 := neutralProj_one_sub_compVec hw hunit
  set α := ⟪w, x⟫_ℝ
  set v := x - α • ζ
  have hwv : ⟪w, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, hwζ, mul_one, sub_self, α]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    have hu : u = ⟪w, u⟫_ℝ • w := by
      have := hQu; rw [neutralProj_apply] at this; exact (sub_eq_zero.1 this)
    rw [hu, real_inner_smul_left, real_inner_comm, hwv, mul_zero]
  have hcoer := FastInputsAux.coer_of_neutral hQ v hwv
  have hxe : x = α • ζ + v := by simp [v]
  have hform : ⟪x - A x, x⟫_ℝ = α ^ 2 * ⟪ζ, u⟫_ℝ + ⟪v - A v, v⟫_ℝ := by
    have h1 : x - A x = α • u + (v - A v) := by
      rw [hxe, map_add, map_smul]; simp only [u]; module
    rw [h1]
    conv_lhs => rw [hxe]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have h2 : ⟪v - A v, ζ⟫_ℝ = ⟪v, u⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, u, hsym]
    have huv' : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
    simp only [h2, huv, huv', mul_zero, add_zero, zero_add]
    rw [real_inner_comm u ζ]
    ring
  have hnorm : ‖x‖ ^ 2 ≤ 8 * α ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 : ‖x‖ ≤ |α| * 2 + ‖v‖ := by
      rw [hxe]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    have h0 : 0 ≤ ‖x‖ := norm_nonneg _
    have : ‖x‖ ^ 2 ≤ (|α| * 2 + ‖v‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith [sq_abs α, sq_nonneg (|α| * 2 - ‖v‖)]
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hform
  have hv0 := sq_nonneg ‖v‖
  have hα0 := sq_nonneg α
  nlinarith [mul_le_mul_of_nonneg_left hκ hα0, mul_le_mul_of_nonneg_left hnorm hκ0]

/-! ### Norms of the fast row and column -/

section Ops

variable {q : ℕ}

theorem norm_rowOp_le (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (i : Fin q) (Fs : Finset (Fin q))
    (t : ℝ) : ‖rowOp A i Fs t‖ ≤ ∑ f ∈ Fs, ‖A i f t‖ := by
  unfold rowOp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have : ‖(PiLp.proj 2 (fun _ : Fin q => L2) f : SiteSpace q →L[ℝ] L2)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact PiLp.norm_apply_le x f
  calc ‖A i f t‖ * ‖(PiLp.proj 2 (fun _ : Fin q => L2) f : SiteSpace q →L[ℝ] L2)‖
      ≤ ‖A i f t‖ * 1 := by gcongr
    _ = ‖A i f t‖ := mul_one _

theorem norm_colOp_le (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q)) (k : Fin q)
    (t : ℝ) : ‖colOp A Fs k t‖ ≤ ∑ f ∈ Fs, ‖A f k t‖ := by
  unfold colOp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  have hs : ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      have : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) f) x = PiLp.single 2 f x := rfl
      rw [this, PiLp.norm_single]
  rw [← ContinuousLinearMap.comp_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ 1 * ‖A f k t‖ := by gcongr
    _ = ‖A f k t‖ := one_mul _

/-- The fast-elimination correction of one entry. -/
theorem inner_elim_sub_le (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2)
    (β : Fin q → ℝ) (Fs : Finset (Fin q)) (i k : Fin q) (t : ℝ) (u v : L2) :
    |⟪fastElim A w β Fs i k t u, v⟫_ℝ - ⟪A i k t u, v⟫_ℝ| ≤
      ‖Ring.inverse (1 - boostOp A w β Fs t)‖ * (∑ f ∈ Fs, ‖A i f t‖) *
        (∑ f ∈ Fs, ‖A f k t‖) * (‖u‖ * ‖v‖) := by
  rw [fastElim, ContinuousLinearMap.add_apply, inner_add_left, add_sub_cancel_left]
  set Op := rowOp A i Fs t ∘L Ring.inverse (1 - boostOp A w β Fs t) ∘L colOp A Fs k t
  have hOp : ‖Op‖ ≤ ‖Ring.inverse (1 - boostOp A w β Fs t)‖ * (∑ f ∈ Fs, ‖A i f t‖) *
      (∑ f ∈ Fs, ‖A f k t‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (norm_rowOp_le A i Fs t) (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
    have := norm_colOp_le A Fs k t
    have h0 : 0 ≤ ∑ f ∈ Fs, ‖A i f t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc (∑ f ∈ Fs, ‖A i f t‖) * (‖Ring.inverse (1 - boostOp A w β Fs t)‖ * ‖colOp A Fs k t‖)
        ≤ (∑ f ∈ Fs, ‖A i f t‖) * (‖Ring.inverse (1 - boostOp A w β Fs t)‖ *
            ∑ f ∈ Fs, ‖A f k t‖) := by gcongr
      _ = _ := by ring
  calc |⟪Op u, v⟫_ℝ| ≤ ‖Op u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Op‖ * ‖u‖ * ‖v‖ := by gcongr; exact Op.le_opNorm u
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hOp (mul_nonneg (norm_nonneg u) (norm_nonneg v))
        linarith [show ‖Op‖ * ‖u‖ * ‖v‖ = ‖Op‖ * (‖u‖ * ‖v‖) by ring]

end Ops

/-! ### Node estimates -/

theorem norm_rankOne_le (v u : L2) : ‖rankOneOp v u‖ ≤ ‖v‖ * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [rankOneOp_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪u, x⟫_ℝ| * ‖v‖ ≤ ‖u‖ * ‖x‖ * ‖v‖ := by gcongr; exact abs_real_inner_le_norm _ _
    _ = ‖v‖ * ‖u‖ * ‖x‖ := by ring

/-- Masses `≤ 8πγ`, eventually. -/
theorem mass_le (P : TreeNode C) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ P.sites,
    0 ≤ P.hyp.μ n i ∧ P.hyp.μ n i ≤ 8 * Real.pi * T.γ n := by
  rw [Filter.eventually_all_finset]
  intro i hi
  filter_upwards [isO1_iff.1 (P.hyp.mass i hi) (1 / 2) (by norm_num)] with n hn
  have hg : 0 < 4 * Real.pi * T.γ n := by have := T.γ_pos n; positivity
  rw [abs_lt] at hn
  have h1 : 1 / 2 < P.hyp.μ n i / (4 * Real.pi * T.γ n) := by linarith
  have h2 : P.hyp.μ n i / (4 * Real.pi * T.γ n) < 3 / 2 := by linarith
  rw [lt_div_iff₀ hg] at h1
  rw [div_lt_iff₀ hg] at h2
  constructor <;> linarith

/-- `‖A_ik(t)‖ ≤ 5 γ K(e^t D_ik)` on the window. -/
theorem norm_A_le (P : TreeNode C) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ P.sites, ∀ k ∈ P.sites, i ≠ k →
      ‖P.hyp.A n i k t‖ ≤ 5 * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) := by
  filter_upwards [P.hyp.mixed 1 one_pos, mass_le P] with n hM hμ t ht i hi k hk hik
  set K := besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
  set m := chargeWeight (P.hyp.μ n) i k
  have hK : 0 ≤ K := besselK0_nonneg _
  have hγ := T.γ_pos n
  have hm0 : 0 ≤ m := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hm : m ≤ 4 * T.γ n := by
    unfold m chargeWeight
    rw [div_le_iff₀ (by positivity)]
    have h8 : 0 ≤ 8 * Real.pi * T.γ n := by positivity
    calc Real.sqrt (P.hyp.μ n i * P.hyp.μ n k) ≤
          Real.sqrt ((8 * Real.pi * T.γ n) * (8 * Real.pi * T.γ n)) :=
          Real.sqrt_le_sqrt (mul_le_mul (hμ i hi).2 (hμ k hk).2 (hμ k hk).1 h8)
      _ = 4 * T.γ n * (2 * Real.pi) := by rw [Real.sqrt_mul_self h8]; ring
  have h1 : ‖P.hyp.A n i k t - (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k)‖ ≤
      1 * T.γ n * K := hM t ht i hi k hk hik
  have h2 : ‖(m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k)‖ ≤ m * K := by
    have hR : ‖rankOneOp (P.hyp.w n i) (P.hyp.w n k)‖ ≤ 1 := by
      have := norm_rankOne_le (P.hyp.w n i) (P.hyp.w n k)
      rwa [P.hyp.norm_w, P.hyp.norm_w, one_mul] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hK)]
    calc m * K * ‖rankOneOp (P.hyp.w n i) (P.hyp.w n k)‖ ≤ m * K * 1 :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg hm0 hK)
      _ = m * K := mul_one _
  have h3 : m * K ≤ 4 * T.γ n * K := mul_le_mul_of_nonneg_right hm hK
  calc ‖P.hyp.A n i k t‖ = ‖(P.hyp.A n i k t - (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k)) +
        (m * K) • rankOneOp (P.hyp.w n i) (P.hyp.w n k)‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 1 * T.γ n * K + m * K := add_le_add h1 h2
    _ ≤ 5 * T.γ n * K := by linarith

/-! ### The slow gap of the separate scalars -/

variable {P : TreeNode C} (E : WideEq P) (y : ℝ)

omit E y in
theorem mem_slowSites {E : WideEq P} {y : ℝ} {i : Fin F.q} :
    i ∈ slowSites P E y ↔ ∃ a, y < E.l a ∧ P.site a = i := by
  unfold slowSites TreeNode.sitesWhere
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem resolvent_bound_le {R0 γ b₀ L q c : ℝ} (hc : c ≤ q) (hc0 : 0 ≤ c) (hb1 : 1 ≤ b₀)
    (hγ : 0 < γ) (hL : 0 < L) (h : R0 ≤ (42 * c + 1) / (γ * b₀ * L / 2)) :
    R0 ≤ 2 * (42 * q + 1) / (γ * L) := by
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (42 * c + 1) * (γ * L) ≤ (42 * q + 1) * (γ * L) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (42 * q + 1) * (γ * L) ≤ (42 * q + 1) * (γ * L) * b₀ :=
    le_mul_of_one_le_right (by nlinarith [mul_pos hγ hL]) hb1
  nlinarith [mul_pos hγ hL]

omit E y in
theorem card_le_q (s : Finset (Fin F.q)) : (s.card : ℝ) ≤ F.q := by
  exact_mod_cast (Finset.card_le_univ s).trans (Fintype.card_fin F.q).le

theorem exists_slow_gap : ∃ g > (0 : ℝ), ∀ s, y < E.l s → g ≤ E.l s - y := by
  classical
  by_cases h : (Finset.univ.filter fun s => y < E.l s).Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := (Finset.univ.filter fun s => y < E.l s).exists_min_image
      (fun s => E.l s - y) h
    refine ⟨E.l s₀ - y, by simp at hs₀; linarith, fun s hs => hmin s (by simp [hs])⟩
  · refine ⟨1, one_pos, fun s hs => absurd ⟨s, by simp [hs]⟩ h⟩

omit E y in
theorem site_ne_of_l_ne {E : WideEq P} {a b : Fin P.sites.card} (h : E.l a ≠ E.l b) :
    P.site a ≠ P.site b := fun hab =>
  h (by rw [(Finset.orderEmbOfFin P.sites rfl).injective hab])

omit E y in
theorem mem_sitesWhere_le {E : WideEq P} {y : ℝ} {a : Fin P.sites.card} (ha : E.l a ≤ y) :
    P.site a ∈ P.sitesWhere (E.l · ≤ y) :=
  Finset.mem_map_of_mem P.siteEmb (by simp [ha])

/-- Slow-incident Bessel factors are controlled by `d⁰`: `K(e^t D_{is})² ≤ L d⁰` for `t ≥ lo`,
`l_i ≤ y < l_s`. -/
theorem besselK0_le_sqrt_d0 {n : ℕ} (hL0 : 0 < P.width n) (hw : 0 < wLow P E y n) {t : ℝ}
    (ht : lo P E y n ≤ t) {a b : Fin P.sites.card} (ha : E.l a ≤ y) (hb : y < E.l b) :
    besselK0 (Real.exp t * ‖C.x n (P.site b) - C.x n (P.site a)‖) ≤
      Real.sqrt (P.width n * d0 P E y n) := by
  have hab : P.site a ≠ P.site b := site_ne_of_l_ne (by intro h; rw [h] at ha; linarith)
  have hD : 0 < ‖C.x n (P.site b) - C.x n (P.site a)‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    exact hab (P.hyp.pos_ne n _ (ChildGeom.site_mem b) _ (ChildGeom.site_mem a)
      (Ne.symm hab) h).elim
  have hlo : wLow P E y n / Real.exp 1 ≤ Real.exp t := by
    have : Real.exp (lo P E y n) = wLow P E y n / Real.exp 1 := by
      rw [lo, Real.exp_sub, Real.exp_log hw]
    rw [← this]; exact Real.exp_le_exp.2 ht
  have hK : besselK0 (Real.exp t * ‖C.x n (P.site b) - C.x n (P.site a)‖) ≤
      besselK0 (wLow P E y n * ‖C.x n (P.site a) - C.x n (P.site b)‖ / Real.exp 1) := by
    rw [norm_sub_rev (C.x n (P.site a))]
    refine besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hlo hD.le
  have hterm : besselK0 (wLow P E y n * ‖C.x n (P.site a) - C.x n (P.site b)‖ / Real.exp 1) ^ 2 ≤
      P.width n * d0 P E y n := by
    rw [d0, ← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul]
    have hb' : P.site b ∈ P.sitesWhere (y < E.l ·) := Finset.mem_map_of_mem P.siteEmb (by simp [hb])
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun s _ =>
      sq_nonneg _) (mem_sitesWhere_le ha))
    exact Finset.single_le_sum (f := fun s => besselK0 (wLow P E y n *
      ‖C.x n (P.site a) - C.x n s‖ / Real.exp 1) ^ 2) (fun _ _ => sq_nonneg _) hb'
  exact hK.trans ((le_abs_self _).trans (Real.abs_le_sqrt hterm))

variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

/-- Slow separate scalars on the child window: `f_s ≥ (g/4) L`. -/
theorem slow_compF_ge {g : ℝ} (hg : 0 < g) (hgap : ∀ s, y < E.l s → g ≤ E.l s - y) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ a, y < E.l a →
      g / 4 * P.width n ≤ P.compF n (P.site a) t := by
  filter_upwards [ChildGeom.eventually_compF_slope (P := P) (show (0 : ℝ) < 1 / 2 by norm_num),
    ChildGeom.child_window_le E y hL hy, P.hyp.sep_window, P.compF_sep,
    ChildGeom.abs_log_sep_sub_le E hL, ChildGeom.abs_log_w_sub_le E y hL hy,
    ChildGeom.eventually_eL_le E hL (show (0 : ℝ) < g / 8 by positivity),
    hL.eventually_ge_atTop (8 / g), P.hyp.root_pos, P.hyp.sep_pos,
    ChildGeom.eventually_width_pos hL] with
    n hsl hwin hsw hzero hsep hw heL hL8 hpos hsp hL0 t ht a ha
  have hmem := ChildGeom.site_mem a
  have hlt := ChildGeom.off_lt_card_le E y hy
  have hN := ChildGeom.card_le_le_card E y
  have hH := hpos 1 le_rfl (by omega)
  have hwl : 0 < wLow P E y n := hpos _ (by omega) hN
  have hps : 0 < P.sep n (P.site a) := hsp (P.site a) hmem
  have hp := hsw (P.site a) hmem
  have h1 := abs_le.1 (hsep a)
  have h3 := abs_le.1 hw.2
  rw [Real.log_div hH.ne' hps.ne'] at h1
  rw [Real.log_div hH.ne' hwl.ne'] at h3
  set s₀ := Real.log (P.sep n (P.site a))
  have htlo := ht.1
  unfold lo at htlo
  have hga := hgap a ha
  have h1L : 1 ≤ g / 8 * P.width n := by
    rw [div_le_iff₀ hg] at hL8; nlinarith
  have hgL : g * P.width n ≤ (E.l a - y) * P.width n := mul_le_mul_of_nonneg_right hga hL0.le
  have hgap' : g / 2 * P.width n ≤ t - s₀ := by nlinarith
  have hst : s₀ ≤ t := by nlinarith
  have hseg : ∀ x ∈ Set.Icc s₀ t, x ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := fun x hx =>
    ⟨hp.1.trans hx.1, hx.2.trans (ht.2.trans hwin.2)⟩
  have hmv := ChildGeom.mvt_bounds (f := P.compF n (P.site a)) hst
    fun x hx => hsl (P.site a) hmem x (hseg x hx)
  rw [hzero (P.site a) hmem, sub_zero] at hmv
  nlinarith [hmv.1]

end CountInputsAux

open CountInputsAux

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

/-- (a) Neutral negativity of the fast block: for nonzero fast-supported `x` with
`⟪w_f, x_f⟫ = 0` for all fast `f`, `⟪A x, x⟫ < ‖x‖²`. Route: `‖Q_f A_ff‖ ≤ ε` (`P.hyp.neutral`),
`‖A_ff'‖ ≤ C γ L` for `f ≠ f'` (`P.hyp.mixed`, fast logs `O(L)`), and `γ L → 0`. -/
theorem fast_neutral_neg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ x : SiteSpace F.q, x ≠ 0 → (∀ i ∉ fastSites P E y, x i = 0) →
      (∀ f ∈ fastSites P E y, ⟪P.hyp.w n f, x f⟫_ℝ = 0) →
        ⟪blockOp (fun i k => P.hyp.A n i k t) (fastSites P E y) x, x⟫_ℝ < ‖x‖ ^ 2 := by
  filter_upwards [fast_inputs_child E y hL hy (b₀ := 768 * F.q + 10) le_rfl one_pos le_rfl]
    with n h t ht x hx0 hxF hxw
  have hI := h t ht
  set η := 12 * (T.γ n * P.width n)
  have hη0 : 0 ≤ η := hI.η_nonneg
  have hηF : 8 * (fastSites P E y).card * η ≤ 1 := hI.η_le
  have hform := form_le_of_entries (fun i k => P.hyp.A n i k t) (fastSites P E y) hxF hη0
    (a := 1 / 2) (fun f hf => by
      have := hI.coer f hf (x f) (hxw f hf)
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at this
      linarith)
    (fun f hf g hg hfg => by
      calc ⟪P.hyp.A n f g t (x g), x f⟫_ℝ ≤ ‖P.hyp.A n f g t (x g)‖ * ‖x f‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖P.hyp.A n f g t‖ * ‖x g‖ * ‖x f‖ := by
            gcongr; exact (P.hyp.A n f g t).le_opNorm _
        _ ≤ η * ‖x g‖ * ‖x f‖ := by gcongr; exact hI.off f hf g hg hfg
        _ = η * (‖x f‖ * ‖x g‖) := by ring)
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have : (1 / 2 + η * (fastSites P E y).card) * ‖x‖ ^ 2 ≤ 5 / 8 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hpos.le
  linarith

/-- (c1) The slow gap: on slow-supported `x`,
`⟪A⁰_SS x, x⟫ ≤ (1 - c γ L) ‖x‖²` (separate slow scalars `f_s ≥ c L` on the child window,
slow–slow couplings `≤ C γ e^{-e^{cL}}`, neutral parts `o(1)`, fast corrections `o(γ L)`). -/
theorem slow_gap : ∃ B, ∀ b₀ ≥ B, ∃ c > (0 : ℝ), ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ x : SiteSpace F.q,
      (∀ i ∉ slowSites P E y, x i = 0) →
        ⟪blockOp (fun i k => elimBlock P E y b₀ n i k t) (slowSites P E y) x, x⟫_ℝ ≤
          (1 - c * T.γ n * P.width n) * ‖x‖ ^ 2 := by
  obtain ⟨g, hg, hgap⟩ := exists_slow_gap E y
  refine ⟨768 * F.q + 10, fun b₀ hb₀ => ⟨g / 64, by positivity, ?_⟩⟩
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hb1 : 1 ≤ b₀ := by linarith
  set q : ℝ := (F.q : ℝ) with hqdef
  set K1 := besselK0 1
  have hK1 : 0 ≤ K1 := besselK0_nonneg 1
  set Cr : ℝ := 2 * (42 * q + 1) * (5 * q * K1) ^ 2 with hCrdef
  have hCr : 0 ≤ Cr := by positivity
  set Lbig : ℝ := 64 * ((Cr + 5 * K1) * (q + 1) + 1) / g
  filter_upwards [slow_compF_ge E y hL hy (g := g) hg hgap,
    ChildGeom.slow_dist_window_ge E y hL hy (c := g / 4) (by positivity)
      (fun s hs => by linarith [hgap s hs]),
    fast_unit_child E y hL hy hb₀, child_window_fast_range E y hL hy,
    norm_A_le P, P.hyp.neutral (1 / 2) (by norm_num), P.mass_ge,
    isO1_iff.1 (ChildGeom.isO1_gamma_width hL) (1 / (g + 1)) (by positivity),
    hL.eventually_ge_atTop (max Lbig 1), ChildGeom.eventually_width_pos hL] with
    n hf hdist hR hwin hA hneu hμ hΓ hLb hL0 t ht x hx
  have hγ := T.γ_pos n
  set L := P.width n
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLb
  have hLB : Lbig ≤ L := (le_max_left _ _).trans hLb
  have hγL : T.γ n * L ≤ 1 / (g + 1) := (le_abs_self _).trans hΓ.le
  have htw := (hwin t ht).1
  have hlo : lo P E y n ≤ t := ht.1
  set R0 := ‖Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n)
    (fastSites P E y) t)‖
  have hR0 : R0 ≤ 2 * (42 * q + 1) / (T.γ n * L) :=
    resolvent_bound_le (by rw [hqdef]; exact card_le_q _) (Nat.cast_nonneg _) hb1 hγ
      (by positivity) (hR t ht).2
  have hR00 : 0 ≤ R0 := norm_nonneg _
  -- slow-incident Bessel factors are `≤ K(1)`
  have hK : ∀ i ∈ slowSites P E y, ∀ k ∈ P.sites, i ≠ k →
      besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) ≤ K1 ∧
        besselK0 (Real.exp t * ‖C.x n k - C.x n i‖) ≤ K1 := by
    intro i hi k hk hik
    obtain ⟨a, ha, rfl⟩ := mem_slowSites.1 hi
    obtain ⟨b, rfl⟩ : ∃ b, P.site b = k := by
      have := (Finset.orderIsoOfFin P.sites rfl).surjective ⟨k, hk⟩
      obtain ⟨b, hb⟩ := this
      exact ⟨b, congrArg Subtype.val hb⟩
    have hab : a ≠ b := fun h => hik (by rw [h])
    have h1 := hdist t hlo a b hab (Or.inl ha)
    have h1' : 1 ≤ Real.exp t * ‖C.x n (P.site a) - C.x n (P.site b)‖ :=
      (Real.one_le_exp (by positivity)).trans h1
    have hK' := besselK0_antitoneOn (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos h1')) h1'
    refine ⟨hK', ?_⟩
    rw [norm_sub_rev]; exact hK'
  have hrow : ∀ i ∈ slowSites P E y, ∑ f ∈ fastSites P E y, ‖P.hyp.A n i f t‖ ≤ 5 * T.γ n * q * K1 ∧
      ∑ f ∈ fastSites P E y, ‖P.hyp.A n f i t‖ ≤ 5 * T.γ n * q * K1 := by
    intro i hi
    have hiP : i ∈ P.sites := sitesWhere_subset P _ hi
    have hfi : ∀ f ∈ fastSites P E y, f ≠ i := fun f hf hfi => by
      obtain ⟨a, ha, rfl⟩ := mem_slowSites.1 hi
      obtain ⟨b, hb, hb'⟩ := (ChildGeom.mem_fastSites E y).1 hf
      have := (Finset.orderEmbOfFin P.sites rfl).injective (hb'.trans hfi)
      subst this; linarith
    have hF : ((fastSites P E y).card : ℝ) ≤ q := by rw [hqdef]; exact card_le_q _
    have h0 : 0 ≤ 5 * T.γ n * K1 := by positivity
    constructor
    · calc _ ≤ ∑ _f ∈ fastSites P E y, 5 * T.γ n * K1 := Finset.sum_le_sum fun f hf => by
            have hfP : f ∈ P.sites := sitesWhere_subset P _ hf
            refine (hA t htw i hiP f hfP (hfi f hf).symm).trans ?_
            gcongr; exact (hK i hi f hfP (hfi f hf).symm).1
        _ = (fastSites P E y).card * (5 * T.γ n * K1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ q * (5 * T.γ n * K1) := by gcongr
        _ = 5 * T.γ n * q * K1 := by ring
    · calc _ ≤ ∑ _f ∈ fastSites P E y, 5 * T.γ n * K1 := Finset.sum_le_sum fun f hf => by
            have hfP : f ∈ P.sites := sitesWhere_subset P _ hf
            refine (hA t htw f hfP i hiP (hfi f hf)).trans ?_
            gcongr; exact (hK i hi f hfP (hfi f hf).symm).2
        _ = (fastSites P E y).card * (5 * T.γ n * K1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ q * (5 * T.γ n * K1) := by gcongr
        _ = 5 * T.γ n * q * K1 := by ring
  set ρ := R0 * (5 * T.γ n * q * K1) * (5 * T.γ n * q * K1)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ ≤ Cr * T.γ n := by
    have h1 : ρ ≤ 2 * (42 * q + 1) / (T.γ n * L) * (5 * T.γ n * q * K1) ^ 2 := by
      simp only [ρ, sq, ← mul_assoc]; gcongr
    refine h1.trans (le_of_eq_of_le (b := Cr * T.γ n / L) ?_ ?_)
    · rw [hCrdef]; field_simp
    · rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hCr hγ.le]
  have hcorr : ∀ i ∈ slowSites P E y, ∀ k ∈ slowSites P E y,
      ⟪elimBlock P E y b₀ n i k t (x k), x i⟫_ℝ ≤
        ⟪P.hyp.A n i k t (x k), x i⟫_ℝ + ρ * (‖x i‖ * ‖x k‖) := by
    intro i hi k hk
    have h := abs_le.1 (inner_elim_sub_le (P.hyp.A n) (P.hyp.w n) (boost P b₀ n)
      (fastSites P E y) i k t (x k) (x i))
    have h2 : R0 * (∑ f ∈ fastSites P E y, ‖P.hyp.A n i f t‖) *
        (∑ f ∈ fastSites P E y, ‖P.hyp.A n f k t‖) * (‖x k‖ * ‖x i‖) ≤ ρ * (‖x i‖ * ‖x k‖) := by
      rw [mul_comm (‖x k‖)]
      have hs1 := (hrow i hi).1
      have hs2 := (hrow k hk).2
      have h0a : 0 ≤ ∑ f ∈ fastSites P E y, ‖P.hyp.A n i f t‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h0b : 0 ≤ ∑ f ∈ fastSites P E y, ‖P.hyp.A n f k t‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 hR00) hs2 h0b (by positivity)
    have : elimBlock P E y b₀ n i k t = fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n)
        (fastSites P E y) i k t := rfl
    rw [this]
    linarith [h.2]
  set κ := T.γ n * (g / 4 * L)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have : κ = g / 4 * (T.γ n * L) := by ring
    rw [this]
    calc g / 4 * (T.γ n * L) ≤ g / 4 * (1 / (g + 1)) := by gcongr
      _ ≤ 1 := by rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith
  have hform := form_le_of_entries (fun i k => elimBlock P E y b₀ n i k t) (slowSites P E y) hx
    (a := 1 - κ / 8 + ρ) (e := 5 * T.γ n * K1 + ρ) (by positivity)
    (fun i hi => by
      have hiP : i ∈ P.sites := sitesWhere_subset P _ hi
      refine (hcorr i hi i hi).trans ?_
      have hsite : ⟪P.hyp.A n i i t (x i), x i⟫_ℝ ≤ (1 - κ / 8) * ‖x i‖ ^ 2 := by
        refine site_form_le (P.hyp.norm_w n i) (P.hyp.symm n i i t) (hneu t htw i hiP) hκ0 hκ1
          ?_ (x i)
        obtain ⟨a, ha, rfl⟩ := mem_slowSites.1 hi
        have hfa := hf t ht a ha
        set m := chargeWeight (P.hyp.μ n) (P.site a) (P.site a)
        have hm : T.γ n ≤ m := chargeWeight_ge hγ (hμ _ hiP) (hμ _ hiP)
        have hm0 : 0 < m := hγ.trans_le hm
        have e : ⟪compVec (P.hyp.w n (P.site a)) (P.hyp.A n (P.site a) (P.site a) t),
            compVec (P.hyp.w n (P.site a)) (P.hyp.A n (P.site a) (P.site a) t) -
              P.hyp.A n (P.site a) (P.site a) t
                (compVec (P.hyp.w n (P.site a)) (P.hyp.A n (P.site a) (P.site a) t))⟫_ℝ =
            m * P.compF n (P.site a) t := by
          simp only [TreeNode.compF, TreeNode.zeta]
          rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
        rw [e]
        have hfa0 : 0 ≤ g / 4 * L := by positivity
        calc κ = T.γ n * (g / 4 * L) := rfl
          _ ≤ m * (g / 4 * L) := mul_le_mul_of_nonneg_right hm hfa0
          _ ≤ m * P.compF n (P.site a) t := mul_le_mul_of_nonneg_left hfa hm0.le
      have hsq : ‖x i‖ * ‖x i‖ = ‖x i‖ ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg ‖x i‖])
    (fun i hi k hk hik => by
      have hiP : i ∈ P.sites := sitesWhere_subset P _ hi
      have hkP : k ∈ P.sites := sitesWhere_subset P _ hk
      refine (hcorr i hi k hk).trans ?_
      have h1 : ⟪P.hyp.A n i k t (x k), x i⟫_ℝ ≤ 5 * T.γ n * K1 * (‖x i‖ * ‖x k‖) := by
        calc ⟪P.hyp.A n i k t (x k), x i⟫_ℝ ≤ ‖P.hyp.A n i k t (x k)‖ * ‖x i‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖P.hyp.A n i k t‖ * ‖x k‖ * ‖x i‖ := by
              gcongr; exact (P.hyp.A n i k t).le_opNorm _
          _ ≤ (5 * T.γ n * K1) * ‖x k‖ * ‖x i‖ := by
              gcongr
              exact (hA t htw i hiP k hkP hik).trans (by gcongr; exact (hK i hi k hkP hik).1)
          _ = 5 * T.γ n * K1 * (‖x i‖ * ‖x k‖) := by ring
      nlinarith)
  have hS : ((slowSites P E y).card : ℝ) ≤ q := by rw [hqdef]; exact card_le_q _
  have hcoef : 1 - κ / 8 + ρ + (5 * T.γ n * K1 + ρ) * (slowSites P E y).card ≤
      1 - g / 64 * T.γ n * L := by
    have h1 : (5 * T.γ n * K1 + ρ) * (slowSites P E y).card ≤ (5 * T.γ n * K1 + ρ) * q := by
      gcongr
    have h2a : ρ * (q + 1) ≤ Cr * T.γ n * (q + 1) :=
      mul_le_mul_of_nonneg_right hρ (by linarith)
    have h2b : 5 * T.γ n * K1 * q ≤ 5 * T.γ n * K1 * (q + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hX : (Cr + 5 * K1) * (q + 1) ≤ g / 64 * L := by
      have h := hLB
      simp only [Lbig] at h
      rw [div_le_iff₀ hg] at h
      have : 0 ≤ (Cr + 5 * K1) * (q + 1) := by positivity
      linarith
    have h3 : (Cr + 5 * K1) * (q + 1) * T.γ n ≤ g / 64 * L * T.γ n :=
      mul_le_mul_of_nonneg_right hX hγ.le
    have e1 : (Cr + 5 * K1) * (q + 1) * T.γ n =
        Cr * T.γ n * (q + 1) + 5 * T.γ n * K1 * (q + 1) := by ring
    have e2 : (5 * T.γ n * K1 + ρ) * q = 5 * T.γ n * K1 * q + ρ * q := by ring
    have e3 : κ / 8 = 2 * (g / 64 * L * T.γ n) := by simp only [κ]; ring
    have e4 : g / 64 * T.γ n * L = g / 64 * L * T.γ n := by ring
    rw [e4]
    have e5 : ρ * (q + 1) = ρ * q + ρ := by ring
    linarith
  calc _ ≤ _ := hform
    _ ≤ (1 - g / 64 * T.γ n * L) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- (c2) The child–slow cross block of the fast-eliminated form:
`⟪A⁰ z, v⟫² ≤ K γ² L d⁰ ‖z‖² ‖v‖²` for child-supported `z` and slow-supported `v`
(paper: "the new `G, S` cross block has norm at most `C γ √(L d⁰_G)`"). -/
theorem slow_cross : ∃ B, ∀ b₀ ≥ B, ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n), ∀ z v : SiteSpace F.q,
      (∀ i ∉ childSites P E y, z i = 0) → (∀ i ∉ slowSites P E y, v i = 0) →
        ⟪blockOp (fun i k => elimBlock P E y b₀ n i k t)
            (childSites P E y ∪ slowSites P E y) z, v⟫_ℝ ^ 2 ≤
          K * T.γ n ^ 2 * P.width n * d0 P E y n * ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨l, hl, Cb, hbes⟩ := ChildGeom.child_bessel_bounds E y hL hy
  refine ⟨768 * F.q + 10, fun b₀ hb₀ => ?_⟩
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hb1 : 1 ≤ b₀ := by linarith
  set q : ℝ := (F.q : ℝ) with hqdef
  set Cβ : ℝ := 5 + 50 * (42 * q + 1) * q ^ 2
  refine ⟨Cβ ^ 2 * q ^ 2, ?_⟩
  filter_upwards [hbes, isO1_iff.1 hl 1 one_pos, fast_unit_child E y hL hy hb₀,
    child_window_fast_range E y hL hy, norm_A_le P, ChildGeom.eventually_d0_le E y hL hy,
    ChildGeom.eventually_width_pos hL, P.hyp.root_pos] with
    n hbn hln hR hwin hA hd0 hL0 hpos t ht z v hz hv
  have hγ := T.γ_pos n
  set L := P.width n
  have hlL : l n ≤ L := by
    have := (le_abs_self _).trans hln.le
    rwa [div_le_one hL0] at this
  have htw := (hwin t ht).1
  have hlt := ChildGeom.off_lt_card_le E y hy
  have hN := ChildGeom.card_le_le_card E y
  have hwl : 0 < wLow P E y n := hpos _ (by omega) hN
  set s := Real.sqrt (L * d0 P E y n)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = L * d0 P E y n := Real.sq_sqrt (mul_nonneg hL0.le hd0.1)
  set R0 := ‖Ring.inverse (1 - boostOp (P.hyp.A n) (P.hyp.w n) (boost P b₀ n)
    (fastSites P E y) t)‖
  have hR00 : 0 ≤ R0 := norm_nonneg _
  have hγL0 : 0 < T.γ n * L := mul_pos hγ hL0
  have hR0 : R0 ≤ 2 * (42 * q + 1) / (T.γ n * L) :=
    resolvent_bound_le (by rw [hqdef]; exact card_le_q _) (Nat.cast_nonneg _) hb1 hγ
      (by positivity) (hR t ht).2
  have hF : ((fastSites P E y).card : ℝ) ≤ q := by rw [hqdef]; exact card_le_q _
  -- entry bounds for slow `i` and child `k`
  have hentry : ∀ i ∈ slowSites P E y, ∀ k ∈ childSites P E y,
      |⟪elimBlock P E y b₀ n i k t (z k), v i⟫_ℝ| ≤ Cβ * T.γ n * s * (‖z k‖ * ‖v i‖) := by
    intro i hi k hk
    obtain ⟨b, hb, rfl⟩ := mem_slowSites.1 hi
    obtain ⟨a, ha, rfl⟩ := (ChildGeom.mem_childSites E y).1 hk
    have hiP := ChildGeom.site_mem b
    have hkP := ChildGeom.site_mem a
    have hik : P.site b ≠ P.site a := site_ne_of_l_ne (by rw [ha]; exact (ne_of_lt hb).symm)
    -- the parent entry
    have hAik : ‖P.hyp.A n (P.site b) (P.site a) t‖ ≤ 5 * T.γ n * s :=
      (hA t htw _ hiP _ hkP hik).trans (by
        gcongr; exact besselK0_le_sqrt_d0 E y hL0 hwl ht.1 ha.le hb)
    -- the fast row of `i` and the fast column of `k`
    have hrow : ∑ f ∈ fastSites P E y, ‖P.hyp.A n (P.site b) f t‖ ≤ 5 * T.γ n * q * s := by
      calc _ ≤ ∑ _f ∈ fastSites P E y, 5 * T.γ n * s := Finset.sum_le_sum fun f hf => by
            obtain ⟨c, hc, rfl⟩ := (ChildGeom.mem_fastSites E y).1 hf
            have hbc : P.site b ≠ P.site c := site_ne_of_l_ne (by intro h; linarith)
            refine (hA t htw _ hiP _ (ChildGeom.site_mem c) hbc).trans ?_
            gcongr; exact besselK0_le_sqrt_d0 E y hL0 hwl ht.1 hc.le hb
        _ = (fastSites P E y).card * (5 * T.γ n * s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ q * (5 * T.γ n * s) := by gcongr
        _ = 5 * T.γ n * q * s := by ring
    have hcol : ∑ f ∈ fastSites P E y, ‖P.hyp.A n f (P.site a) t‖ ≤ 5 * T.γ n * q * L := by
      calc _ ≤ ∑ _f ∈ fastSites P E y, 5 * T.γ n * L := Finset.sum_le_sum fun f hf => by
            obtain ⟨c, hc, rfl⟩ := (ChildGeom.mem_fastSites E y).1 hf
            have hca : P.site c ≠ P.site a := site_ne_of_l_ne (by rw [ha]; exact ne_of_lt hc)
            refine (hA t htw _ (ChildGeom.site_mem c) _ hkP hca).trans ?_
            gcongr
            rw [norm_sub_rev]
            exact ((hbn t ht).1 _ hk _ hf).trans hlL
        _ = (fastSites P E y).card * (5 * T.γ n * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ q * (5 * T.γ n * L) := by gcongr
        _ = 5 * T.γ n * q * L := by ring
    have hcorr := inner_elim_sub_le (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y)
      (P.site b) (P.site a) t (z (P.site a)) (v (P.site b))
    have hρ : R0 * (∑ f ∈ fastSites P E y, ‖P.hyp.A n (P.site b) f t‖) *
        (∑ f ∈ fastSites P E y, ‖P.hyp.A n f (P.site a) t‖) ≤
          50 * (42 * q + 1) * q ^ 2 * T.γ n * s := by
      have h0a : 0 ≤ ∑ f ∈ fastSites P E y, ‖P.hyp.A n (P.site b) f t‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h0b : 0 ≤ ∑ f ∈ fastSites P E y, ‖P.hyp.A n f (P.site a) t‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc _ ≤ 2 * (42 * q + 1) / (T.γ n * L) * (5 * T.γ n * q * s) * (5 * T.γ n * q * L) :=
            mul_le_mul (mul_le_mul hR0 hrow h0a (by positivity)) hcol h0b (by positivity)
        _ = 50 * (42 * q + 1) * q ^ 2 * T.γ n * s := by field_simp; ring
    have hpar : |⟪P.hyp.A n (P.site b) (P.site a) t (z (P.site a)), v (P.site b)⟫_ℝ| ≤
        5 * T.γ n * s * (‖z (P.site a)‖ * ‖v (P.site b)‖) := by
      calc _ ≤ ‖P.hyp.A n (P.site b) (P.site a) t (z (P.site a))‖ * ‖v (P.site b)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖P.hyp.A n (P.site b) (P.site a) t‖ * ‖z (P.site a)‖ * ‖v (P.site b)‖ := by
            gcongr; exact (P.hyp.A n _ _ t).le_opNorm _
        _ ≤ 5 * T.γ n * s * ‖z (P.site a)‖ * ‖v (P.site b)‖ := by gcongr
        _ = _ := by ring
    have e : elimBlock P E y b₀ n (P.site b) (P.site a) t = fastElim (P.hyp.A n) (P.hyp.w n)
        (boost P b₀ n) (fastSites P E y) (P.site b) (P.site a) t := rfl
    rw [e]
    have hzv : 0 ≤ ‖z (P.site a)‖ * ‖v (P.site b)‖ := by positivity
    have h3 := mul_le_mul_of_nonneg_right hρ hzv
    have h4 := abs_sub_abs_le_abs_sub
      (⟪fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) (P.site b) (P.site a) t
        (z (P.site a)), v (P.site b)⟫_ℝ)
      ⟪P.hyp.A n (P.site b) (P.site a) t (z (P.site a)), v (P.site b)⟫_ℝ
    have e2 : Cβ * T.γ n * s * (‖z (P.site a)‖ * ‖v (P.site b)‖) =
        5 * T.γ n * s * (‖z (P.site a)‖ * ‖v (P.site b)‖) +
          50 * (42 * q + 1) * q ^ 2 * T.γ n * s * (‖z (P.site a)‖ * ‖v (P.site b)‖) := by
      simp only [Cβ]; ring
    rw [e2]
    have h5 : |⟪fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) (P.site b)
        (P.site a) t (z (P.site a)), v (P.site b)⟫_ℝ -
        ⟪P.hyp.A n (P.site b) (P.site a) t (z (P.site a)), v (P.site b)⟫_ℝ| ≤
          R0 * (∑ f ∈ fastSites P E y, ‖P.hyp.A n (P.site b) f t‖) *
            (∑ f ∈ fastSites P E y, ‖P.hyp.A n f (P.site a) t‖) *
              (‖z (P.site a)‖ * ‖v (P.site b)‖) := hcorr
    linarith
  -- all entries
  set β := Cβ * T.γ n * s
  have hβ0 : 0 ≤ β := by positivity
  set G := childSites P E y ∪ slowSites P E y
  have hall : ∀ i ∈ G, ∀ k ∈ G,
      ⟪elimBlock P E y b₀ n i k t (z k), v i⟫_ℝ ≤ β * (‖z k‖ * ‖v i‖) := by
    intro i _ k _
    by_cases hi : i ∈ slowSites P E y
    · by_cases hk : k ∈ childSites P E y
      · exact (le_abs_self _).trans (hentry i hi k hk)
      · rw [hz k hk]; simp
    · rw [hv i hi]; simp
  have hall' : ∀ i ∈ G, ∀ k ∈ G,
      -⟪elimBlock P E y b₀ n i k t (z k), v i⟫_ℝ ≤ β * (‖z k‖ * ‖v i‖) := by
    intro i _ k _
    by_cases hi : i ∈ slowSites P E y
    · by_cases hk : k ∈ childSites P E y
      · exact (neg_le_abs _).trans (hentry i hi k hk)
      · rw [hz k hk]; simp
    · rw [hv i hi]; simp
  rw [inner_blockOp]
  set Sz := ∑ k ∈ G, ‖z k‖
  set Sv := ∑ i ∈ G, ‖v i‖
  have hprod : ∑ i ∈ G, ∑ k ∈ G, β * (‖z k‖ * ‖v i‖) = β * (Sz * Sv) := by
    simp only [Sz, Sv, Finset.sum_mul, Finset.mul_sum]
  have hup := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => hall i hi k hk
  have hlow := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => hall' i hi k hk
  simp only [Finset.sum_neg_distrib] at hlow
  rw [hprod] at hup hlow
  have hzG : ∀ i ∉ G, z i = 0 := fun i hi => hz i fun h => hi (Finset.mem_union_left _ h)
  have hvG : ∀ i ∉ G, v i = 0 := fun i hi => hv i fun h => hi (Finset.mem_union_right _ h)
  have hSz : Sz ^ 2 ≤ q * ‖z‖ ^ 2 := by
    rw [norm_sq_eq_sum_of_support hzG]
    have := sq_sum_le_card_mul_sum_sq (s := G) (f := fun k => ‖z k‖)
    have hG : (G.card : ℝ) ≤ q := by rw [hqdef]; exact card_le_q _
    have h0 : 0 ≤ ∑ k ∈ G, ‖z k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc Sz ^ 2 ≤ G.card * ∑ k ∈ G, ‖z k‖ ^ 2 := by exact_mod_cast this
      _ ≤ q * ∑ k ∈ G, ‖z k‖ ^ 2 := by gcongr
  have hSv : Sv ^ 2 ≤ q * ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_of_support hvG]
    have := sq_sum_le_card_mul_sum_sq (s := G) (f := fun k => ‖v k‖)
    have hG : (G.card : ℝ) ≤ q := by rw [hqdef]; exact card_le_q _
    have h0 : 0 ≤ ∑ k ∈ G, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc Sv ^ 2 ≤ G.card * ∑ k ∈ G, ‖v k‖ ^ 2 := by exact_mod_cast this
      _ ≤ q * ∑ k ∈ G, ‖v k‖ ^ 2 := by gcongr
  set X := ∑ i ∈ G, ∑ k ∈ G, ⟪elimBlock P E y b₀ n i k t (z k), v i⟫_ℝ
  have hSz0 : 0 ≤ Sz := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSv0 : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hX : |X| ≤ β * (Sz * Sv) := abs_le.2 ⟨by linarith, hup⟩
  have hX2 : X ^ 2 ≤ (β * (Sz * Sv)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have e : (β * (Sz * Sv)) ^ 2 = Cβ ^ 2 * T.γ n ^ 2 * s ^ 2 * (Sz ^ 2 * Sv ^ 2) := by
    simp only [β]; ring
  rw [e, hss] at hX2
  have hm : Sz ^ 2 * Sv ^ 2 ≤ (q * ‖z‖ ^ 2) * (q * ‖v‖ ^ 2) :=
    mul_le_mul hSz hSv (sq_nonneg _) (by positivity)
  have hc0 : 0 ≤ Cβ ^ 2 * T.γ n ^ 2 * (L * d0 P E y n) :=
    mul_nonneg (by positivity) (mul_nonneg hL0.le hd0.1)
  calc X ^ 2 ≤ Cβ ^ 2 * T.γ n ^ 2 * (L * d0 P E y n) * (Sz ^ 2 * Sv ^ 2) := hX2
    _ ≤ Cβ ^ 2 * T.γ n ^ 2 * (L * d0 P E y n) * ((q * ‖z‖ ^ 2) * (q * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ = Cβ ^ 2 * q ^ 2 * T.γ n ^ 2 * L * d0 P E y n * ‖z‖ ^ 2 * ‖v‖ ^ 2 := by ring

/-- (c3) `d⁰ → 0`: every term has `w D_{is}/e ≥ e^{cL}` (`log_dist_ge`, `d ≥ max l`), so
`d⁰ ≤ C L⁻¹ e^{-e^{cL}}`. -/
theorem d0_tendsto_zero : Tendsto (d0 P E y) (𝔘 : Filter ℕ) (𝓝 0) :=
  ChildD0.d0_tendsto P E y hL

end LTFixedRank
