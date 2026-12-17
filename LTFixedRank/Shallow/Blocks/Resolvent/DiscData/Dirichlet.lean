import LTFixedRank.Shallow.Blocks.Resolvent.DeepSubspace
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Shallow.Blocks.Defs
import LTFixedRank.Shallow.TinyCores
import LTFixedRank.Spectral.Resolvent.AEInvariance
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# The Dirichlet data of the component discs along a final stage

Proof of `ShallowCells.eventually_dirichlet_data` (`Shallow/Blocks/Resolvent/DiscData.lean`):
eventually, uniformly on the window and over the components `c`,

* `W_c = compPot` is in `Lᵖ` and `W_c ≤ 𝒲` pointwise (`𝒲 = W₀ + Z + Z₀` with `Z, Z₀ ≥ 0`, since the
  tiny cores sit in disjoint discs);
* `s_C A ≥ 4` (`sA_large`) and `u A ≤ e^{-κ log s_C} ≤ 1/4` (`window_small`, `depth`);
* the deep subspace (`eventually_deep_subspace`) and the Dirichlet gap on `B(X_c, 4A_c)`
  (`dirichlet_gap_of_eig_le` with `eig_compPot_le`, or Poincaré if `W_c = 0` a.e.);
* on `B(X_c, 4A_c)`, `W₀ = W_c` (the other discs are far: `sep`), so `𝒲 ≤ W_c + δ` with
  `δ = max M 0 + e^{-b/γ}` from `absorbed_Z_small` and `residual_ae`; `δ A² ≤ 1/1024` since
  `A² ≤ 1/(16u²)` and `M/u²`, `e^{-b/γ}/u² → 0` on the window (`γ log(1/h) → 0`).
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

private theorem kSq_one_ne_top_dd (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_dd (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_dd (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem k_top_pos_dd (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (kSq_one_ne_top_dd n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

private theorem eventually_gamma_le_dd (T : OptSeq j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ ε :=
  T.γ_lim (Iic_mem_nhds hε)

namespace FinalStage

variable (F : FinalStage T)

private theorem one_le_j_dd (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

variable (F : FinalStage T)

private theorem unit_pos_dd (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (k_top_pos_dd n F.one_le_j_dd).trans_le
    (k_anti_dd n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

private theorem h_pos_dd (n : ℕ) : 0 < F.h n :=
  div_pos (k_top_pos_dd n F.one_le_j_dd) (F.unit_pos_dd n)

private theorem gamma_log_inv_h_dd : IsO1 fun n => T.γ n * Real.log (1 / F.h n) := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (1 / F.h n) =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos_dd n), one_div, Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this

private theorem exp_neg_le_of_gamma_dd {b γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (h : γ ≤ ε * b) : Real.exp (-(b / γ)) ≤ ε := by
  have h1 : b / γ < Real.exp (b / γ) := by linarith [Real.add_one_le_exp (b / γ)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε]
  refine le_trans ?_ h1.le
  rw [le_div_iff₀ hγ, inv_mul_eq_div, div_le_iff₀ hε]; linarith

/-- `e^{-b/γ} / u² → 0` uniformly on the window. -/

private theorem eventually_exp_div_sq_le_dd {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      Real.exp (-(b / T.γ n)) / u ^ 2 ≤ ε := by
  have hlog := (isO1_iff.1 F.gamma_log_inv_h_dd) (b / 16) (by positivity)
  filter_upwards [hlog, eventually_gamma_le_dd T (show 0 < (b / 8) ^ 2 by positivity),
    eventually_gamma_le_dd T (show 0 < ε / 4 * (b / 2) by positivity)] with n hl hg1 hg2 u hu
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  set h := F.h n
  have hh : 0 < h := F.h_pos_dd n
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
  have hfin := exp_neg_le_of_gamma_dd (b := b / 2) hγ (by positivity : 0 < ε / 4) hg2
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

private theorem window_pos_dd {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

end FinalStage

variable {F : FinalStage T}

open FinalStage in
set_option maxHeartbeats 1600000 in
theorem ShallowCells.eventually_dirichlet_data_proof (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ c : Fin F.components.nc,
      BSData (T.γ n) (F.components.compPot n c) ∧
      (∀ x, F.components.compPot n c x ≤ C.bg n x) ∧
      16 ≤ F.components.sC n c ^ 2 * F.components.A n c ^ 2 ∧
      u * F.components.A n c ≤ 1 / 4 ∧
      (∃ N : Submodule ℝ H1, N ≤ H10 (F.components.centre n c) (4 * F.components.A n c) ∧
        Module.finrank ℝ N = F.components.npc c ∧
        ∀ f ∈ N, ‖grad f‖ ^ 2 - formV (F.components.compPot n c) f f ≤
          -(F.components.sC n c ^ 2 / 8) * ‖toL2 f‖ ^ 2) ∧
      (∀ G : Submodule ℝ H1, G ≤ H10 (F.components.centre n c) (4 * F.components.A n c) →
        Module.finrank ℝ G = F.components.npc c + 1 →
        ∃ f ∈ G, f ≠ 0 ∧ 1 / (16 * (4 * F.components.A n c) ^ 2) * ‖toL2 f‖ ^ 2 ≤
          ‖grad f‖ ^ 2 - formV (F.components.compPot n c) f f) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ * F.components.A n c ^ 2 ≤ 1 / 1024 ∧
        ∀ᵐ x ∂volume, x ∈ ball (F.components.centre n c) (4 * F.components.A n c) →
          C.bg n x ≤ F.components.compPot n c x + δ := by
  obtain ⟨cZ, hcZ, hZ⟩ := absorbed_Z_small F
  obtain ⟨b, b', hb, -, hres⟩ := C.residual_ae
  obtain ⟨κ, hκ, hwin⟩ := F.components.window_small
  obtain ⟨c', hc', hdepth⟩ := F.components.depth
  have hfar : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c c' : Fin F.components.nc, c ≠ c' →
      5 * max (F.components.A n c) (F.components.A n c') <
        ‖F.components.centre n c - F.components.centre n c'‖ := by
    have h : ∀ c c' : Fin F.components.nc, ∀ᶠ n in (𝔘 : Filter ℕ), c ≠ c' →
        5 * max (F.components.A n c) (F.components.A n c') <
          ‖F.components.centre n c - F.components.centre n c'‖ := by
      intro c c'
      by_cases hcc : c = c'
      · exact Eventually.of_forall fun _ h => absurd hcc h
      filter_upwards [(F.components.sep c c' hcc).eventually_gt_atTop 5] with n hn _
      have hmax : 0 < max (F.components.A n c) (F.components.A n c') :=
        lt_max_of_lt_left (F.components.A_pos n c)
      rwa [lt_div_iff₀ hmax] at hn
    filter_upwards [eventually_all.2 fun c => eventually_all.2 fun c' => h c c'] with n hn c c' hcc
    exact hn c c' hcc
  filter_upwards [hZ, hres, hwin, hdepth, hfar,
    eventually_all.2 fun c => (F.components.sA_large c).eventually_ge_atTop 4,
    eventually_all.2 fun c => F.components.eventually_deep_subspace c,
    eventually_all.2 fun c => F.components.eig_compPot_le c,
    F.eventually_exp_div_sq_le_dd hb (show (0 : ℝ) < 1 / 128 by norm_num),
    eventually_gamma_le_dd T (show 0 < 1 / 4 * (κ * c') by positivity),
    eventually_gamma_le_dd T (show 0 < 1 / 128 * cZ by positivity)]
    with n hZn hresn hwinn hdepn hfarn hsAn hdeepn heign hexpn hγ1 hγ2 u hu c
  set W := F.components.compPot n c with hWdef
  set A := F.components.A n c
  set sC := F.components.sC n c
  set Xc := F.components.centre n c
  have hγ := T.γ_pos n
  have hA : 0 < A := F.components.A_pos n c
  have hs : 0 < sC := F.components.sC_pos n c
  obtain ⟨hWm, hWp, hW0⟩ := F.components.compPot_measurable_memLp n c
  have hu0 : 0 < u := window_pos_dd (F.h_pos_dd n) hu
  -- `u A ≤ 1/4`
  have huA : u * A ≤ 1 / 4 := by
    have hlog : c' / T.γ n ≤ Real.log sC := by
      rw [div_le_iff₀ hγ, mul_comm]; exact hdepn c
    have h1 : Real.exp (-(κ * Real.log sC)) ≤ Real.exp (-(κ * c' / T.γ n)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc κ * c' / T.γ n = κ * (c' / T.γ n) := by ring
        _ ≤ κ * Real.log sC := mul_le_mul_of_nonneg_left hlog hκ.le
    exact (hwinn c u hu).trans (h1.trans (exp_neg_le_of_gamma_dd hγ (by norm_num) hγ1))
  have h16 : 16 ≤ sC ^ 2 * A ^ 2 := by
    have h4 : 4 ≤ sC * A := hsAn c
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ (sC * A) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
      _ = sC ^ 2 * A ^ 2 := mul_pow _ _ _
  -- the background
  have hbg : ∀ x, C.bg n x = F.W₀ n x + F.Z n x + (F.U n x - ∑ i, C.Y n i x) := fun x => by
    simp only [ShallowCells.bg, FinalStage.W, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  have hW₀0 : ∀ x, 0 ≤ F.W₀ n x := fun x =>
    Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x
  have hsumY : ∀ x, ∑ i, C.Y n i x ≤ F.U n x := by
    intro x
    by_cases hex : ∃ i, x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i (fun k _ hki => by
          rw [C.Y_eq]
          exact Set.indicator_of_notMem
            (fun (hk : x ∈ closedBall (C.x n k) (2 * C.rad n) ∩ F.Ω n) => Set.disjoint_left.1 (C.disjoint n hki) hk.1 hi.1) _) (by simp),
        C.Y_eq, Set.indicator_of_mem hi]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => by rw [C.Y_eq]; exact Set.indicator_of_notMem (hex i) _]
      exact F.U_nonneg n x
  have hWle : ∀ x, W x ≤ F.W₀ n x := fun x =>
    Set.indicator_le_self' (fun y _ => hW₀0 y) x
  -- the remainder
  obtain ⟨M, hMZ, hMint⟩ := hZn u hu
  obtain ⟨hres_ae, -⟩ := hresn
  set e := Real.exp (-(b / T.γ n))
  have he0 : 0 < e := Real.exp_pos _
  set δ := max M 0 + e
  have hδ0 : 0 ≤ δ := add_nonneg (le_max_right _ _) he0.le
  have hA2 : A ^ 2 ≤ 1 / (16 * u ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul huA huA (by positivity) (by norm_num)
    nlinarith [h]
  have hMu : max M 0 * (u ^ 2)⁻¹ ≤ 1 / 128 := by
    rcases le_or_gt M 0 with hM | hM
    · rw [max_eq_right hM, zero_mul]; norm_num
    rw [max_eq_left hM.le, mul_comm]
    have h1 : ENNReal.ofReal ((u ^ 2)⁻¹ * M) ≤ ENNReal.ofReal (Real.exp (-Real.exp (cZ / T.γ n))) :=
      le_trans le_add_self hMint
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h1
    have h3 : Real.exp (-Real.exp (cZ / T.γ n)) ≤ Real.exp (-(cZ / T.γ n)) :=
      Real.exp_le_exp.2 (neg_le_neg (by linarith [Real.add_one_le_exp (cZ / T.γ n)]))
    exact h2.trans (h3.trans (exp_neg_le_of_gamma_dd hγ (by norm_num) hγ2))
  have heu : e / u ^ 2 ≤ 1 / 128 := hexpn u hu
  refine ⟨⟨hWm, hW0, hWp⟩, fun x => ?_, h16, huA, hdeepn c, fun G hG hdim => ?_, δ, hδ0, ?_, ?_⟩
  · -- `W_c ≤ 𝒲`
    rw [hbg x]
    linarith [hWle x, F.Z_nonneg n x, hsumY x]
  · -- the Dirichlet gap
    by_cases h0 : W =ᵐ[volume] 0
    · obtain ⟨f, hf, hf0⟩ := exists_ne_zero_of_finrank hdim (by omega)
      refine ⟨f, hf, hf0, ?_⟩
      rw [formV_congr_ae h0, Repulsive.formV_zero, sub_zero]
      have hP := poincare_H10 (hG hf)
      have hg : 0 ≤ ‖grad f‖ ^ 2 := sq_nonneg _
      have hR : 0 < (4 * A) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      calc ‖toL2 f‖ ^ 2 ≤ 4 * (4 * A) ^ 2 * ‖grad f‖ ^ 2 := hP
        _ ≤ 16 * (4 * A) ^ 2 * ‖grad f‖ ^ 2 := by gcongr; norm_num
        _ = ‖grad f‖ ^ 2 * (16 * (4 * A) ^ 2) := by ring
    · have hadm : Admissible (T.γ n) W := ⟨hWm, hW0, hWp, h0⟩
      exact DirichletGap.dirichlet_gap_of_eig_le hγ hadm (by positivity) (heign c) G hG hdim
  · -- `δ A² ≤ 1/1024`
    calc δ * A ^ 2 ≤ δ * (1 / (16 * u ^ 2)) := mul_le_mul_of_nonneg_left hA2 hδ0
      _ = (max M 0 * (u ^ 2)⁻¹ + e / u ^ 2) / 16 := by simp only [δ]; ring
      _ ≤ (1 / 128 + 1 / 128) / 16 := by gcongr
      _ ≤ 1 / 1024 := by norm_num
  · -- `𝒲 ≤ W_c + δ` on `B(X_c, 4A_c)`
    filter_upwards [hMZ, hres_ae] with x hZx hRx hxB
    have hW₀x : F.W₀ n x ≤ W x := by
      by_cases hxc : x ∈ closedBall Xc A
      · refine le_of_eq ?_
        rw [hWdef, FinalComponents.compPot, Set.indicator_of_mem hxc]; rfl
      · have h0 : F.W₀ n x = 0 := by
          by_contra hne
          have hxΩ : x ∈ (F.Ω n)ᶜ := by
            by_contra h
            exact hne (by unfold FinalStage.W₀; exact Set.indicator_of_notMem h _)
          obtain ⟨c'', hc''⟩ := Set.mem_iUnion.1 (F.components.cut_sub n hxΩ)
          have hcc : c ≠ c'' := by rintro rfl; exact hxc hc''
          have h5 := hfarn c c'' hcc
          rw [mem_closedBall, dist_eq_norm] at hc''
          rw [mem_ball, dist_eq_norm] at hxB
          have htri : ‖Xc - F.components.centre n c''‖ ≤
              ‖x - Xc‖ + ‖x - F.components.centre n c''‖ := by
            calc ‖Xc - F.components.centre n c''‖
                = ‖(x - F.components.centre n c'') - (x - Xc)‖ := by congr 1; abel
              _ ≤ ‖x - F.components.centre n c''‖ + ‖x - Xc‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          linarith [le_max_left A (F.components.A n c''), le_max_right A (F.components.A n c''),
            F.components.A_pos n c'']
        rw [h0]; exact hW0 x
    rw [hbg x]
    simp only [δ]
    linarith [le_max_left M 0]

end LTFixedRank
