import LTFixedRank.Final.PayErrors.FarKernel
import LTFixedRank.Spectral.RootCrossing

/-!
# The background levels persist under the cell additions

Paper, Section 7. Adding to `W = W₀ + Z` a measurable `0 ≤ S ≤ δ` with `M + δ < p²` (`Z ≤ M` a.e.)
keeps the first `m` levels at least `4p²` and pushes the `(m+1)`-st below `p²`
(`levels_add_small`). By the background inertia identity, the crossing of `W' + Y` at index
`m + 1` is then the Birman–Schwinger condition `1 ≤ eig (bsBg W' Y p) 1`
(`one_le_eig_of_levels`). With the core in its cell, `Ŷ_i = T_i + Y_i`, so `p_i` and the
intermediate root are the `(m+1)`-st roots of `(W + T_i) + Y_i` and `(W + T_i + T') + Y_i`, and
`T_i, T' ≤ e^{-b/γ} ≪ h²` (`crossings_of_far`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace FarCrossings

theorem levels_add_small {δ M p : ℝ} {m : ℕ} {W₀ Zb S : Plane → ℝ}
    (hZbm : Measurable Zb) (hZb0 : ∀ x, 0 ≤ Zb x) (hZM : ∀ᵐ x ∂volume, Zb x ≤ M) (hM0 : 0 ≤ M)
    (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x) (hδ0 : 0 ≤ δ) (hSδ : ∀ᵐ x ∂volume, S x ≤ δ)
    (hbg0 : kSq W₀ (m + 1) = 0) (hbgm : 1 ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq W₀ m)
    (hMp : M + δ < p ^ 2) :
    kSq (W₀ + Zb + S) (m + 1) < ENNReal.ofReal (p ^ 2) ∧
      ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (4 * p ^ 2) ≤ kSq (W₀ + Zb + S) j := by
  set Zc : Plane → ℝ := fun x => min (Zb x) M + min (S x) δ
  have hZcm : Measurable Zc := (hZbm.min measurable_const).add (hSm.min measurable_const)
  have hZc0 : ∀ x, 0 ≤ Zc x := fun x => add_nonneg (le_min (hZb0 x) hM0) (le_min (hS0 x) hδ0)
  have hZcM : ∀ x, Zc x ≤ M + δ := fun x => add_le_add (min_le_right _ _) (min_le_right _ _)
  have hae : W₀ + Zb + S =ᵐ[volume] W₀ + Zc := by
    filter_upwards [hZM, hSδ] with x hx hx'
    simp only [Zc, Pi.add_apply, min_eq_left hx, min_eq_left hx']; ring
  have hk : ∀ j, kSq (W₀ + Zb + S) j = kSq (W₀ + Zc) j := fun j => kSq_congr_ae hae j
  refine ⟨?_, fun j hj hjm => ?_⟩
  · rw [hk]
    calc kSq (W₀ + Zc) (m + 1) ≤ kSq W₀ (m + 1) + ENNReal.ofReal (M + δ) :=
          kSq_add_bdd_le hZcm hZc0 hZcM _
      _ = ENNReal.ofReal (M + δ) := by rw [hbg0, zero_add]
      _ < ENNReal.ofReal (p ^ 2) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hMp
  · rw [hk]
    calc ENNReal.ofReal (4 * p ^ 2) ≤ kSq W₀ m := hbgm (hj.trans hjm)
      _ ≤ kSq (W₀ + Zc) m := kSq_le_kSq_add_bdd hZcm hZc0 hZcM _
      _ ≤ kSq (W₀ + Zc) j := kSq_antitone _ hjm

/-- The inertia step of `oneCell_root`: at the `(m+1)`-st root `p` of `W + Y`, with exactly `m`
levels of `W` strictly above `p²`, the top Birman–Schwinger value is at least one. -/
theorem one_le_eig_of_levels {γ p : ℝ} {m : ℕ} {W Y : Plane → ℝ} (hγ : 0 < γ)
    (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hWi : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hY : Admissible γ Y) (hp : 0 < p)
    (hroot : momentum (W + Y) (m + 1) = p)
    (hhigh : kSq W (m + 1) < ENNReal.ofReal (p ^ 2))
    (hlow : ∀ j, 1 ≤ j → j ≤ m → ENNReal.ofReal (p ^ 2) < kSq W j) :
    1 ≤ eig (bsBg W Y p) 1 := by
  have hWY := admissible_add_of_admissible hWm hW0 hWp hY
  have kfin : kSq (W + Y) (m + 1) ≠ ⊤ := kSq_ne_top hγ hWY (by omega)
  have hp2 : p ^ 2 = (kSq (W + Y) (m + 1)).toReal := by rw [← hroot]; exact momentum_sq
  have hhigh' : ∀ j, m + 1 ≤ j → kSq W j < ENNReal.ofReal (p ^ 2) := fun j hj =>
    (kSq_antitone W hj).trans_lt hhigh
  have hgap : NoEigenAt W p := by
    intro j hj
    rcases le_or_gt j m with hjm | hjm
    · exact (hlow j hj hjm).ne'
    · exact (hhigh' j hjm).ne
  have hin := bs_inertia_of_integrable hγ hWp hWi hWm hW0 hY hp hgap
  have hS1 : ((m + 1 : ℕ) : ℕ∞) ≤
      {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j}.encard := by
    have hsub : ((Finset.Icc 1 (m + 1) : Finset ℕ) : Set ℕ) ⊆
        {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) ≤ kSq (W + Y) j} := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      refine ⟨hj.1, ?_⟩
      rw [hp2, ENNReal.ofReal_toReal kfin]
      exact kSq_antitone _ hj.2
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hS2 : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j}.encard ≤ (m : ℕ∞) := by
    have hsub : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (p ^ 2) < kSq W j} ⊆
        ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
      rintro j ⟨hj1, hj⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hj1, ?_⟩
      by_contra hjm
      exact absurd hj (not_lt.2 (hhigh' j (by omega)).le)
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  have hcount : count (bsBg W Y p) 1 ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hin
    have := hS1.trans (hin.le.trans hS2)
    norm_cast at this
    omega
  obtain ⟨j, hj1, hj⟩ := Set.nonempty_of_encard_ne_zero hcount
  have := eig_le_max_eig_one (bsBg W Y p) hj1
  rcases le_total (eig (bsBg W Y p) 1) 0 with h' | h'
  · rw [max_eq_right h'] at this; linarith
  · rw [max_eq_left h'] at this; linarith

theorem integrable_of_le_indicator {f : Plane → ℝ} {s : Set Plane} {E : ℝ} (hf : Measurable f)
    (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (hf0 : ∀ x, 0 ≤ f x)
    (hfE : ∀ᵐ x ∂volume, f x ≤ E) (hoff : ∀ x, x ∉ s → f x = 0) : Integrable f := by
  refine ((integrableOn_const hfin : IntegrableOn (fun _ => E) s volume).integrable_indicator
    hs).mono'
    hf.aestronglyMeasurable (hfE.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (hf0 x)]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]; exact hx
  · rw [Set.indicator_of_notMem hxs, hoff x hxs]

end FarCrossings

open FarCrossings

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

theorem Tk_le_U (n : ℕ) (i : Fin F.q) (z : Plane) : A.Tk n i z ≤ F.U n z := by
  unfold Tk
  by_cases hz : z ∈ A.cell n i
  · rw [Set.indicator_of_mem hz]; linarith [C.Y_nonneg n i z]
  · rw [Set.indicator_of_notMem hz]; exact F.U_nonneg n z

theorem hatY_eq_Tk_add (n : ℕ) (i : Fin F.q)
    (hsub : closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n i) :
    A.hatY n i = A.Tk n i + C.Y n i := by
  funext z
  simp only [Pi.add_apply, hatY, Tk]
  by_cases hz : z ∈ A.cell n i
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; ring
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
      A.Y_eq_zero_of_notMem n i hsub hz, add_zero]

theorem cell_measure_ne_top (n : ℕ) (i : Fin F.q) : volume (A.cell n i) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)

theorem farSet_measure_ne_top (n : ℕ) (i : Fin F.q) : volume (A.farSet n i) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ => A.cell_measure_ne_top n k)
    (measure_biUnion_finset_le _ _)

theorem farT_le_U (n : ℕ) (i : Fin F.q)
    (hsub : ∀ k, closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n ⊆ A.cell n k) (x : Plane) :
    A.farT n i x ≤ F.U n x := by
  unfold farT
  by_cases hx : x ∈ A.farSet n i
  · rw [Set.indicator_of_mem hx]
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hx
    have hxi : x ∉ A.cell n i :=
      Set.disjoint_left.1 (A.cell_disjoint n (Finset.ne_of_mem_erase hl)) hxl
    refine (min_le_left _ _).trans ?_
    rw [A.restRaw_eq_of_notMem n i hsub hxi]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => C.Y_nonneg n k x]
  · rw [Set.indicator_of_notMem hx]; exact F.U_nonneg n x

set_option maxHeartbeats 1000000 in
/-- The crossings at the physical and the intermediate root: the top Birman–Schwinger value of
`Y_i` against `W + T_i` is `1` at `p_i`, at least `1` against `W + T_i + T'` at the intermediate
root `q_i`, and `p_i ≤ q_i ≤ e p_i`. -/
theorem crossings_of_far (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i)) 1 = 1 ∧
      1 ≤ eig (bsBg (F.W n + A.Tk n i + A.farT n i) (C.Y n i) (A.midRoot n i)) 1 ∧
      A.root n i ≤ A.midRoot n i ∧ A.midRoot n i ≤ Real.exp 1 * A.root n i := by
  obtain ⟨b₀, hb₀, hprops⟩ := A.root_props hq
  obtain ⟨_, _, hrest⟩ := A.rest_bounds hq
  obtain ⟨b', hb, -, hres⟩ := C.residual_ae.choose_spec
  set b := C.residual_ae.choose
  obtain ⟨c, hc, hsmall⟩ := absorbed_Z_small F
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 := T.γ_lim.eventually (Iio_mem_nhds one_pos)
  have hγb : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < b / 4 :=
    T.γ_lim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hprops, hrest, hres, hsmall, hγ1, hγb, A.core_subset hq,
    C.eventually_Y_admissible, sepRoot_mem C, F.background, A.bg_add_Y_ae hq,
    F.eventually_two_exp_le_h_sq (half_pos hb)]
    with n hprops hrest hres hsmall hγ1 hγb hsub hadm hmem hbg hbgY ⟨hh0, hhb⟩ i
  obtain ⟨hwin, -, hp0, hps, hsq, hEh, hhs⟩ := hprops i
  have hγ := T.γ_pos n
  set E := Real.exp (-(b / T.γ n)) with hE
  set e := Real.exp (-(b / 2 / T.γ n)) with he
  have hE0 : 0 < E := Real.exp_pos _
  have hEe : E = e * e := by rw [hE, he, ← Real.exp_add]; congr 1; ring
  have he4 : e ≤ 1 / 4 := by
    have h2 : 2 ≤ b / 2 / T.γ n := by rw [le_div_iff₀ hγ]; linarith
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    calc e ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) he2
  have hE8 : 8 * E ≤ F.h n ^ 2 := by
    have he0 : 0 < e := Real.exp_pos _
    have : e * e ≤ e * (1 / 4) := mul_le_mul_of_nonneg_left he4 he0.le
    rw [hEe]; linarith only [this, hhb]
  set p := A.root n i
  set q := A.midRoot n i
  set W := F.W n
  have hWp : MemLp W (ENNReal.ofReal (1 + T.γ n)) :=
    F.memLp_of_le_V' n ((F.W₀_measurable n).add (F.Z_measurable n))
      (fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) (fun x => F.W_le_V' n x)
  have hWi : Integrable W := (F.W₀_integrable n).add (F.Z_integrable n hγ1.le)
  have hWm : Measurable W := (F.W₀_measurable n).add (F.Z_measurable n)
  have hW0 : ∀ x, 0 ≤ W x := fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)
  -- the additions
  have hTm := A.Tk_measurable n i
  have hT0 := A.Tk_nonneg n i
  have hfm : Measurable (A.farT n i) := (A.rest_measurable n i).indicator (A.farSet_meas n i)
  have hf0 : ∀ x, 0 ≤ A.farT n i x := fun x =>
    Set.indicator_nonneg (fun x _ => (hrest i x).1) x
  have hfE : ∀ x, A.farT n i x ≤ E := fun x => by
    unfold farT
    by_cases hx : x ∈ A.farSet n i
    · rw [Set.indicator_of_mem hx]; exact min_le_right _ _
    · rw [Set.indicator_of_notMem hx]; exact hE0.le
  have hTE : ∀ᵐ x ∂volume, A.Tk n i x ≤ E := by
    filter_upwards [hres.1] with x hx
    unfold Tk
    by_cases hxc : x ∈ A.cell n i
    · rw [Set.indicator_of_mem hxc]
      have hsum : ∑ k, C.Y n k x = C.Y n i x := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_eq_zero fun k hk =>
          A.Y_eq_zero_of_notMem n k (hsub k) (Set.disjoint_left.1
            (A.cell_disjoint n (Finset.ne_of_mem_erase hk).symm) hxc), zero_add]
      rw [← hsum]; exact hx
    · rw [Set.indicator_of_notMem hxc]; exact hE0.le
  have hTi : Integrable (A.Tk n i) :=
    integrable_of_le_indicator hTm (A.cell_meas n i) (A.cell_measure_ne_top n i) hT0 hTE
      fun x hx => by unfold Tk; rw [Set.indicator_of_notMem hx]
  have hfi : Integrable (A.farT n i) :=
    integrable_of_le_indicator hfm (A.farSet_meas n i) (A.farSet_measure_ne_top n i) hf0
      (Eventually.of_forall hfE) fun x hx => by unfold farT; rw [Set.indicator_of_notMem hx]
  have hTp : MemLp (A.Tk n i) (ENNReal.ofReal (1 + T.γ n)) :=
    F.memLp_of_le_V' n hTm hT0 fun x => (A.Tk_le_U n i x).trans (F.U_le_V' n x)
  have hfp : MemLp (A.farT n i) (ENNReal.ofReal (1 + T.γ n)) :=
    F.memLp_of_le_V' n hfm hf0 fun x => (A.farT_le_U n i hsub x).trans (F.U_le_V' n x)
  -- the bound on `Z` and the size of the roots
  obtain ⟨M₀, hZM₀, hMs⟩ := hsmall p hwin
  set M := max M₀ 0
  set t := Real.exp (-Real.exp (c / T.γ n))
  have ht2 : t < 1 / 2 := by
    have h1 : 1 ≤ Real.exp (c / T.γ n) := Real.one_le_exp (by positivity)
    have h2 : t ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    linarith
  have hpp : 0 < p ^ 2 := by positivity
  have hM₀ : M₀ ≤ t * p ^ 2 := by
    have h1 : ENNReal.ofReal ((p ^ 2)⁻¹ * M₀) ≤ ENNReal.ofReal t := le_trans le_add_self hMs
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
    rwa [inv_mul_le_iff₀ hpp, mul_comm] at h2
  have hM : M ≤ t * p ^ 2 := max_le hM₀ (by positivity)
  have hp2 : F.h n ^ 2 / 2 ≤ p ^ 2 := by
    have := pow_le_pow_left₀ hh0.le hhs 2
    linarith
  have hMp : M + 2 * E < p ^ 2 := by
    have : t * p ^ 2 < 1 / 2 * p ^ 2 := mul_lt_mul_of_pos_right ht2 hpp
    linarith
  have hZM : ∀ᵐ x ∂volume, F.Z n x ≤ M := hZM₀.mono fun x hx => hx.trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  -- the crossing at `p`
  have hroot1 : momentum (W + A.Tk n i + C.Y n i) (F.m + 1) = p := by
    show _ = momentum (F.W n + A.hatY n i) (F.m + 1)
    rw [A.hatY_eq_Tk_add n i (hsub i), add_assoc]
  obtain ⟨hhi1, hlo1⟩ := levels_add_small (W₀ := F.W₀ n) (F.Z_measurable n) (F.Z_nonneg n) hZM
    hM0 hTm hT0 hE0.le hTE hbg.1 (hbg.2 p hwin) (by linarith)
  have hTWp := hWp.add hTp
  have hTWi := hWi.add hTi
  have hTWm := hWm.add hTm
  have hTW0 : ∀ x, 0 ≤ (W + A.Tk n i) x := fun x => add_nonneg (hW0 x) (hT0 x)
  have heig1 : eig (bsBg (W + A.Tk n i) (C.Y n i) p) 1 = 1 := by
    refine le_antisymm (eig_bsBg_le_one_of_root hγ hTWp hTWi hTWm hTW0 (hadm i) hp0 hroot1
      hhi1 hlo1) (one_le_eig_of_levels hγ hTWp hTWi hTWm hTW0 (hadm i) hp0 hroot1 hhi1
      fun l hl1 hl2 => lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (by linarith only [hpp])) (hlo1 l hl1 hl2))
  -- the intermediate root
  have hmid : F.W n + A.hatY n i + A.farT n i = W + A.Tk n i + A.farT n i + C.Y n i := by
    rw [A.hatY_eq_Tk_add n i (hsub i)]; abel
  set W' := W + A.Tk n i + A.farT n i
  have hW'p : MemLp W' (ENNReal.ofReal (1 + T.γ n)) := hTWp.add hfp
  have hW'i : Integrable W' := hTWi.add hfi
  have hW'm : Measurable W' := hTWm.add hfm
  have hW'0 : ∀ x, 0 ≤ W' x := fun x => add_nonneg (hTW0 x) (hf0 x)
  have hroot2 : momentum (W' + C.Y n i) (F.m + 1) = q := by
    show _ = momentum (F.W n + A.hatY n i + A.farT n i) (F.m + 1)
    rw [hmid]
  have hadm' := admissible_add_of_admissible hW'm hW'0 hW'p (hadm i)
  have hfinq : kSq (F.W n + A.hatY n i + A.farT n i) (F.m + 1) ≠ ⊤ := by
    rw [hmid]; exact kSq_ne_top hγ hadm' (by omega)
  have hpq : p ≤ q := Real.sqrt_le_sqrt (ENNReal.toReal_mono hfinq
    (kSq_le_kSq_add_bdd hfm hf0 hfE _))
  set near := (A.farSet n i)ᶜ.indicator (A.rest n i) with hnear
  have hnm : Measurable near := (A.rest_measurable n i).indicator (A.farSet_meas n i).compl
  have hn0 : ∀ x, 0 ≤ near x := fun x => Set.indicator_nonneg (fun x _ => (hrest i x).1) x
  have hnE : ∀ x, near x ≤ E := fun x => by
    rw [hnear]
    by_cases hx : x ∈ (A.farSet n i)ᶜ
    · rw [Set.indicator_of_mem hx]; exact min_le_right _ _
    · rw [Set.indicator_of_notMem hx]; exact hE0.le
  have hsplit : A.rest n i = A.farT n i + near := by
    rw [farT, hnear, Set.indicator_self_add_compl]
  have hbgY' : C.bg n + C.Y n i =ᵐ[volume] F.W n + A.hatY n i + A.farT n i + near := by
    filter_upwards [hbgY i] with x hx
    rw [hx]
    have := congrFun hsplit x
    simp only [Pi.add_apply] at this ⊢
    rw [this]; simp only [FinalStage.W, Pi.add_apply]; ring
  have hfins : kSq (F.W n + A.hatY n i + A.farT n i + near) (F.m + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfinq, ENNReal.ofReal_ne_top⟩)
      (kSq_add_bdd_le hnm hn0 hnE _)
  have hqs : q ≤ C.sepRoot n i := by
    show momentum _ _ ≤ momentum (C.bg n + C.Y n i) (F.m + 1)
    rw [momentum, momentum, kSq_congr_ae hbgY']
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hfins (kSq_le_kSq_add_bdd hnm hn0 hnE _))
  have hqwin : q ∈ shallowWindow (T.γ n) (F.h n) := by
    refine ⟨hwin.1.trans hpq, ?_⟩
    have hh1 : F.h n ≤ 1 := hhs.trans (hmem i).2
    have h1 : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hh0, hh1⟩
    have h2 : 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (Real.rpow_nonneg hγ.le _)
    have : 1 ≤ (F.h n)⁻¹ * Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := by nlinarith
    linarith [hqs, (hmem i).2]
  have hq0 : 0 < q := hp0.trans_le hpq
  have hMq : M + 2 * E < q ^ 2 := hMp.trans_le (pow_le_pow_left₀ hp0.le hpq 2)
  have hS : ∀ᵐ x ∂volume, (A.Tk n i + A.farT n i) x ≤ 2 * E := by
    filter_upwards [hTE] with x hx
    simp only [Pi.add_apply]; linarith [hfE x]
  obtain ⟨hhi2, hlo2⟩ := levels_add_small (W₀ := F.W₀ n) (F.Z_measurable n) (F.Z_nonneg n) hZM
    hM0 (hTm.add hfm) (fun x => add_nonneg (hT0 x) (hf0 x)) (by positivity) hS hbg.1
    (hbg.2 q hqwin) hMq
  have e3 : W' = F.W₀ n + F.Z n + (A.Tk n i + A.farT n i) := by
    show F.W₀ n + F.Z n + A.Tk n i + A.farT n i = _
    rw [add_assoc]
  have heig2 : 1 ≤ eig (bsBg W' (C.Y n i) q) 1 :=
    one_le_eig_of_levels hγ hW'p hW'i hW'm hW'0 (hadm i) hq0 hroot2 (by rw [e3]; exact hhi2)
      fun l hl1 hl2 => by
        rw [e3]
        have hq2 := pow_pos hq0 2
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (by linarith only [hq2])) (hlo2 l hl1 hl2)
  -- `q ≤ b_i ≤ √2 p ≤ e p`
  have hq2 : q ^ 2 ≤ (Real.exp 1 * p) ^ 2 := by
    have h1 : q ^ 2 ≤ C.sepRoot n i ^ 2 := pow_le_pow_left₀ hq0.le hqs 2
    have h2 : 2 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h3 : C.sepRoot n i ^ 2 ≤ 2 * p ^ 2 := by linarith only [hsq, hEh, hp2]
    have h4 : 4 * p ^ 2 ≤ (Real.exp 1 * p) ^ 2 := by
      rw [mul_pow]
      have : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith only [h2]
      exact mul_le_mul_of_nonneg_right this hpp.le
    linarith only [h1, h3, h4, hpp]
  exact ⟨heig1, heig2, hpq, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hq2⟩

end TreeAccount

end LTFixedRank
