import LTFixedRank.Shallow.Blocks.Strip
import LTFixedRank.Shallow.Blocks.FreeGram
import LTFixedRank.Shallow.Blocks

/-!
# The strip hypotheses of the top blocks on the shallow window

`ShallowCells.eventually_baseHyp`: eventually, at every base point `t` with `e^t` in the shallow
window and for all cells `i, k`, the background `𝒲 = C.bg n` satisfies `BaseHyp` with
`u² ‖R_u^𝒲‖ ≤ 6` and `u ‖R_u^𝒲 √Y_i‖ ≤ K √γ`. Ingredients:

* `bg_kernel_bounds`: `-u²` is not an eigenvalue of `-Δ - 𝒲`; `bg_isBoundedKernel`;
* `ShallowCells.eventually_norm_resolvent_bg_le`: `u² ‖R_u^𝒲‖ ≤ 6`, from `u² ‖R_u^{W₀}‖ ≤ 2`, the
  small bounded addition `Z` (`norm_resolvent_add_sub_le` with `Y = 1`, `Z` truncated to its
  a.e. bound and transferred by the a.e.-invariance of the resolvent) and `(bathgram)`;
* `ShallowCells.eventually_norm_resSqrt_le`: `‖u R_u^𝒲 √Y_i‖ ≤ K √γ`, from `(diagder)` and the
  free Gram bounds (`‖2K*K‖ = 2‖K‖²`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

private theorem noEigenAt_of_gap_bh {W : Plane → ℝ} {u : ℝ} (hu : 0 < u)
    (h : ∀ i, 1 ≤ i → kSq W i = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W i) : NoEigenAt W u := by
  intro i hi heq
  rcases h i hi with h0 | h4
  · rw [h0] at heq
    have := ENNReal.ofReal_eq_zero.1 heq.symm
    nlinarith
  · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    nlinarith

private theorem window_pos_bh {γ h u : ℝ} (hh : 0 < h) (hu : u ∈ shallowWindow γ h) : 0 < u :=
  lt_of_lt_of_le (by positivity) hu.1

private theorem h_pos_bh (n : ℕ) : 0 < F.h n := by
  have hm : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  exact div_pos (T.k_pos n (by omega) le_rfl) (T.k_pos n (by omega) hm)

private theorem ofReal_one_add_one_bh : ENNReal.ofReal (1 + 1) = 2 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat]

private theorem memLp_two_of_V' (n : ℕ) {f : Plane → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ F.V' n x) : MemLp f (ENNReal.ofReal (1 + 1)) := by
  rw [ofReal_one_add_one_bh]; exact (F.dominated_V' n hf h0 hle).2.2.1

/-- An operator with `‖u • (R' - R) g‖ ≤ a ‖g‖` and `u² ‖R‖ ≤ 2`, `a ≤ u⁻¹`, has `u² ‖R'‖ ≤ 3`. -/
private theorem sq_norm_le_of_sub {R R' : L2 →L[ℝ] L2} {u a : ℝ} (hu : 0 < u)
    (hR : u ^ 2 * ‖R‖ ≤ 2) (ha : a ≤ u⁻¹) (h : ∀ g : L2, ‖u • (R' - R) g‖ ≤ a * ‖g‖) :
    u ^ 2 * ‖R'‖ ≤ 3 := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hb : ‖R'‖ ≤ 3 / u ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have h1 := h g
    rw [norm_smul, Real.norm_of_nonneg hu.le] at h1
    have h2 : ‖(R' - R) g‖ ≤ 1 / u ^ 2 * ‖g‖ := by
      have h1' : u * ‖(R' - R) g‖ ≤ u⁻¹ * ‖g‖ :=
        h1.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hu2]
      have e : u * (u⁻¹ * ‖g‖) = ‖g‖ := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1' hu.le]
    have h3 : ‖R g‖ ≤ 2 / u ^ 2 * ‖g‖ :=
      (R.le_opNorm g).trans (mul_le_mul_of_nonneg_right
        (by rw [le_div_iff₀ hu2]; linarith [mul_comm (u ^ 2) ‖R‖]) (norm_nonneg g))
    have h4 : R' g = R g + (R' - R) g := by simp
    rw [h4]
    calc ‖R g + (R' - R) g‖ ≤ ‖R g‖ + ‖(R' - R) g‖ := norm_add_le _ _
      _ ≤ 2 / u ^ 2 * ‖g‖ + 1 / u ^ 2 * ‖g‖ := add_le_add h3 h2
      _ = 3 / u ^ 2 * ‖g‖ := by ring
  calc u ^ 2 * ‖R'‖ ≤ u ^ 2 * (3 / u ^ 2) := mul_le_mul_of_nonneg_left hb hu2.le
    _ = 3 := by field_simp

/-- `u² ‖R_u^W‖ ≤ 3` for the absorbed background `W = W₀ + Z` on the window. -/
theorem FinalStage.eventually_norm_resolvent_W_le (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      NoEigenAt (F.W n) u ∧ u ^ 2 * ‖resolvent (F.W n) u‖ ≤ 3 := by
  obtain ⟨δ, hδ, C', hC', hadd⟩ := norm_resolvent_add_sub_le (γ := 1) one_pos (C := 2) two_pos
  obtain ⟨⟨cz, hcz, hZ⟩, -⟩ := ShallowCells.absorbed_screen_ae F
  set ε := min δ (1 / (2 * C'))
  have hε : 0 < ε := lt_min hδ (by positivity)
  have e1 : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(cz / T.γ n)) ≤ ε := by
    filter_upwards [(tendsto_order.1 T.γ_lim).2 (ε * cz) (by positivity)] with n hn
    have hγ := T.γ_pos n
    have h1 : cz / T.γ n < Real.exp (cz / T.γ n) := by
      linarith [Real.add_one_le_exp (cz / T.γ n)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hε]
    refine le_trans ?_ h1.le
    rw [le_div_iff₀ hγ, inv_mul_eq_div, div_le_iff₀ hε]; linarith
  filter_upwards [F.W₀_gap, F.norm_resolvent_W₀_le, hZ, e1] with n hgap hnorm hZn h1 u hu
  have hu0 : 0 < u := window_pos_bh (h_pos_bh n) hu
  have hW₀0 : ∀ x, 0 ≤ F.W₀ n x := fun x => Set.indicator_nonneg (fun x _ => F.V'_nonneg n x) x
  have hW₀le : ∀ x, F.W₀ n x ≤ F.V' n x :=
    fun x => Set.indicator_le_self' (fun x _ => F.V'_nonneg n x) x
  obtain ⟨MZ0, hMZ0, hZint⟩ := hZn u hu
  set MZ := max MZ0 0
  set Zc : Plane → ℝ := fun x => min (F.Z n x) MZ
  have hZc : Zc =ᵐ[volume] F.Z n := by
    filter_upwards [hMZ0] with x hx using min_eq_left (hx.trans (le_max_left _ _))
  have hZc0 : ∀ x, 0 ≤ Zc x := fun x => le_min (F.Z_nonneg n x) (le_max_right _ _)
  have hZcm : Measurable Zc := (F.Z_measurable n).min measurable_const
  have hZcle : ∀ x, Zc x ≤ F.V' n x := fun x =>
    (min_le_left _ _).trans ((F.Z_le_U₀ n x).trans (by
      simp only [FinalStage.U₀]
      by_cases hx : x ∈ F.Ω n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x))
  have hWc : F.W₀ n + Zc =ᵐ[volume] F.W n := by
    filter_upwards [hZc] with x hx
    simp only [FinalStage.W, Pi.add_apply, hx]
  have hMu : MZ / u ^ 2 ≤ ε := by
    have hE := (le_add_self.trans hZint : ENNReal.ofReal ((u ^ 2)⁻¹ * MZ0) ≤ _)
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hE
    have hzz : Real.exp (-Real.exp (cz / T.γ n)) ≤ Real.exp (-(cz / T.γ n)) :=
      Real.exp_le_exp.2 (neg_le_neg (by linarith [Real.add_one_le_exp (cz / T.γ n)]))
    have hu2 : 0 < (u ^ 2)⁻¹ := by positivity
    have : MZ / u ^ 2 = max ((u ^ 2)⁻¹ * MZ0) 0 := by
      simp only [MZ]
      rcases le_total MZ0 0 with hm | hm
      · rw [max_eq_right hm, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hu2.le hm), zero_div]
      · rw [max_eq_left hm, max_eq_left (mul_nonneg hu2.le hm), div_eq_inv_mul]
    rw [this]
    exact max_le (hE.trans (hzz.trans h1)) hε.le
  have hK : ∀ (g : L2) (hg : MemLp (fun x => Real.sqrt ((fun _ : Plane => (1 : ℝ)) x) * g x) 2),
      ‖u • resolvent (F.W₀ n) u (hg.toLp _)‖ ≤ (2 / u) * ‖g‖ := by
    intro g hg
    have hgg : hg.toLp (fun x => Real.sqrt ((fun _ : Plane => (1 : ℝ)) x) * g x) = g := by
      refine Lp.ext ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]; simp
    rw [hgg, norm_smul, Real.norm_of_nonneg hu0.le]
    have hR : ‖resolvent (F.W₀ n) u‖ ≤ 2 / u ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [hnorm u hu, mul_comm (u ^ 2) ‖resolvent (F.W₀ n) u‖]
    calc u * ‖resolvent (F.W₀ n) u g‖ ≤ u * (2 / u ^ 2 * ‖g‖) :=
          mul_le_mul_of_nonneg_left ((resolvent (F.W₀ n) u).le_opNorm g |>.trans
            (mul_le_mul_of_nonneg_right hR (norm_nonneg g))) hu0.le
      _ = 2 / u * ‖g‖ := by field_simp
  obtain ⟨hne, hsub⟩ := hadd (F.W₀ n) Zc (fun _ => 1) u MZ (2 / u)
    (memLp_two_of_V' n (F.W₀_measurable n) hW₀0 hW₀le) (F.W₀_measurable n) hW₀0
    (memLp_two_of_V' n hZcm hZc0 hZcle) hZcm hZc0 (fun x => min_le_right _ _) hu0
    (noEigenAt_of_gap_bh hu0 (hgap u hu)) (hnorm u hu) (hMu.trans (min_le_left _ _)) hK
  rw [← resolvent_congr_ae hWc, ← noEigenAt_congr_ae hWc]
  refine ⟨hne, sq_norm_le_of_sub hu0 (hnorm u hu) (a := C' * (MZ / u ^ 2) * (2 / u)) ?_ ?_⟩
  · have h2 : C' * (MZ / u ^ 2) ≤ 1 / 2 := by
      calc C' * (MZ / u ^ 2) ≤ C' * (1 / (2 * C')) :=
            mul_le_mul_of_nonneg_left (hMu.trans (min_le_right _ _)) hC'.le
        _ = 1 / 2 := by field_simp
    calc C' * (MZ / u ^ 2) * (2 / u) ≤ 1 / 2 * (2 / u) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u⁻¹ := by field_simp
  · intro g
    have hg : MemLp (fun x => Real.sqrt ((fun _ : Plane => (1 : ℝ)) x) * g x) 2 := by
      have : (fun x => Real.sqrt ((fun _ : Plane => (1 : ℝ)) x) * g x) = ⇑g := by
        funext x; simp
      rw [this]; exact Lp.memLp g
    have hgg : hg.toLp (fun x => Real.sqrt ((fun _ : Plane => (1 : ℝ)) x) * g x) = g := by
      refine Lp.ext ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]; simp
    have := hsub g hg
    rw [hgg] at this
    exact this

namespace ShallowCells

variable (C : ShallowCells F)

/-- `u² ‖R_u^𝒲‖ ≤ 6` on the window (with `NoEigenAt`). -/
theorem eventually_norm_resolvent_bg_le : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), u ^ 2 * ‖resolvent (C.bg n) u‖ ≤ 6 := by
  filter_upwards [F.eventually_norm_resolvent_W_le, C.bathgram 1 one_pos,
    (tendsto_order.1 T.γ_lim).2 1 one_pos] with n hW hbath hγ1 u hu
  have hu0 : 0 < u := window_pos_bh (h_pos_bh n) hu
  have hγ := T.γ_pos n
  have hu2 : 0 < u ^ 2 := by positivity
  obtain ⟨-, hR⟩ := hW u hu
  have hRW : ‖resolvent (F.W n) u‖ ≤ 3 / u ^ 2 := by
    rw [le_div_iff₀ hu2]; linarith [mul_comm (u ^ 2) ‖resolvent (F.W n) u‖]
  have hb : ‖resolvent (C.bg n) u‖ ≤ 6 / u ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have h1 := hbath u hu g
    have h2 : ‖resolvent (F.W n) u g‖ ≤ 3 / u ^ 2 * ‖g‖ :=
      ((resolvent (F.W n) u).le_opNorm g).trans (mul_le_mul_of_nonneg_right hRW (norm_nonneg g))
    have e : resolvent (C.bg n) u g =
        resolvent (F.W n) u g + (resolvent (F.W n + (F.U n - ∑ i, C.Y n i)) u -
          resolvent (F.W n) u) g := by
      show resolvent (F.W n + (F.U n - ∑ i, C.Y n i)) u g = _
      simp
    rw [e]
    calc _ ≤ ‖resolvent (F.W n) u g‖ + ‖(resolvent (F.W n + (F.U n - ∑ i, C.Y n i)) u -
          resolvent (F.W n) u) g‖ := norm_add_le _ _
      _ ≤ 3 / u ^ 2 * ‖g‖ + 1 * T.γ n * (3 / u ^ 2 * ‖g‖) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ 6 / u ^ 2 * ‖g‖ := by
          have : 0 ≤ 3 / u ^ 2 * ‖g‖ := by positivity
          have e6 : 6 / u ^ 2 * ‖g‖ = 2 * (3 / u ^ 2 * ‖g‖) := by ring
          rw [e6]
          nlinarith [mul_le_mul_of_nonneg_right hγ1.le this]
  calc u ^ 2 * ‖resolvent (C.bg n) u‖ ≤ u ^ 2 * (6 / u ^ 2) := mul_le_mul_of_nonneg_left hb hu2.le
    _ = 6 := by field_simp

/-- `‖u R_u^𝒲 √Y_i‖ ≤ K √γ` on the window, from `(diagder)` and the free Gram bounds. -/
theorem eventually_norm_resSqrt_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖resSqrt (C.bg n) (C.Y n i) u‖ ≤ K * Real.sqrt (T.γ n) := by
  obtain ⟨M, hM⟩ := freeResSqrt_cells_bound C C.Y_meas C.Y_int
  refine ⟨Real.sqrt (M ^ 2 + 1), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hM, diagder C 1 one_pos, free_diagder_cells C C.Y_meas C.Y_int 1 one_pos]
    with n hMn hd hfd u hu i
  have hγ := T.γ_pos n
  set K := resSqrt (C.bg n) (C.Y n i) u
  set K₀ := freeResSqrt (C.Y n i) u
  have hK0 : ‖K₀‖ ≤ M * Real.sqrt (T.γ n) := hMn u hu i
  have hcR : ‖chargeRankOne (C.Y n i)‖ ≤ 2 * (M * Real.sqrt (T.γ n)) ^ 2 + T.γ n := by
    have h1 := hfd u hu i
    have h2 : ‖(2 : ℝ) • (ContinuousLinearMap.adjoint K₀ ∘L K₀)‖ = 2 * ‖K₀‖ ^ 2 := by
      rw [norm_smul, ContinuousLinearMap.norm_adjoint_comp_self]; norm_num; ring
    have h4 : ‖K₀‖ ^ 2 ≤ (M * Real.sqrt (T.γ n)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hK0 2
    rw [norm_sub_rev] at h1
    have h5 := norm_le_insert' (chargeRankOne (C.Y n i))
      ((2 : ℝ) • (ContinuousLinearMap.adjoint K₀ ∘L K₀))
    rw [h2] at h5
    linarith [h5, h1, h4]
  have hKK : 2 * ‖K‖ ^ 2 ≤ ‖chargeRankOne (C.Y n i)‖ + T.γ n := by
    have h1 := hd u hu i
    have h2 : ‖(2 : ℝ) • (ContinuousLinearMap.adjoint K ∘L K)‖ = 2 * ‖K‖ ^ 2 := by
      rw [norm_smul, ContinuousLinearMap.norm_adjoint_comp_self]; norm_num; ring
    have h3 := norm_le_insert' ((2 : ℝ) • (ContinuousLinearMap.adjoint K ∘L K))
      (chargeRankOne (C.Y n i))
    linarith
  have hsq : ‖K‖ ^ 2 ≤ (Real.sqrt (M ^ 2 + 1) * Real.sqrt (T.γ n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ.le]
    have : (M * Real.sqrt (T.γ n)) ^ 2 = M ^ 2 * T.γ n := by
      rw [mul_pow, Real.sq_sqrt hγ.le]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The strip hypotheses on the shallow window**: eventually, at every `t` with `e^t` in the
window and for all cells `i, k`, `BaseHyp` holds with `C₀ = 6` and `K √γ`. -/
theorem eventually_baseHyp : ∃ C₀ K : ℝ, 0 < C₀ ∧ 0 ≤ K ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) → ∀ i k,
      BaseHyp (T.γ n) (C.bg n) (C.Y n i) (C.Y n k) t C₀ (K * Real.sqrt (T.γ n)) := by
  obtain ⟨K, hK0, hK⟩ := C.eventually_norm_resSqrt_le
  refine ⟨6, K, by norm_num, hK0, ?_⟩
  filter_upwards [bg_kernel_bounds C, C.eventually_norm_resolvent_bg_le, hK] with
    n hbk hres hKn t ht i k
  set u := Real.exp t
  have hu0 : 0 < u := Real.exp_pos t
  have hne := (hbk u ht).1
  have hkb := C.bg_isBoundedKernel n hu0 hne
  obtain ⟨M, hM0, hM⟩ := (F.dominated_V' n (F.V'_measurable n) (F.V'_nonneg n) fun _ => le_rfl).2.1
  have hsqY : ∀ i, ∀ᵐ x ∂volume, |Real.sqrt (C.Y n i x)| ≤ Real.sqrt M := fun i => by
    filter_upwards [hM] with x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (((C.Y_le_U n i x).trans (F.U_le_V' n x)).trans hx)
  have hsqm : ∀ i, Measurable fun x => Real.sqrt (C.Y n i x) := fun i => (C.Y_meas n i).sqrt
  have hrs : ∀ i, IsBoundedKernel volume
      fun x y => resolventKernel (C.bg n) u x y * Real.sqrt (C.Y n i y) := fun i => by
    have h := hkb.mul_mul measurable_const (hsqm i)
      (Eventually.of_forall fun _ => le_refl |(1 : ℝ)|) (hsqY i)
    simpa only [one_mul] using h
  exact
    { memLp := C.bg_memLp n
      integrable := C.bg_integrable n
      meas := C.bg_measurable n
      nonneg := C.bg_nonneg n
      gap := hne
      bi := hrs i
      bk := hrs k
      ba := hkb.mul_mul (hsqm i) (hsqm k) (hsqY i) (hsqY k)
      C₀_pos := by norm_num
      res := hres u ht
      ki := norm_rs_le_of_resSqrt hu0 (hrs i) (hKn u ht i)
      kk := norm_rs_le_of_resSqrt hu0 (hrs k) (hKn u ht k) }

end ShallowCells

end LTFixedRank
