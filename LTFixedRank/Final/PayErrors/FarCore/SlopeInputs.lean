import LTFixedRank.Final.PayErrors.FarCore.SlopeNode
import LTFixedRank.Final.PayErrors.FarCore.Transfer
import LTFixedRank.Tree.Completions.Node

/-!
# The diagonal and neutral inputs of `far_slope_of`

`𝒲 = W' + R_i` a.e. with `W' = W + T_i` and the remainder `0 ≤ R_i ≤ e^{-b/γ}`, so by the
operator form of the second resolvent identity (`FarSlope.norm_bOp_add_sub_le`,
`FarSlope.norm_bsBg_add_sub_le'`) the diagonal derivative `(diagder)` and the neutral part of
`(blocks)` transfer from `𝒲` to `W'` on `[p_i, e p_i]`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace FarSlope

theorem neg_slopeOp_eq (W Y : Plane → ℝ) (u : ℝ) :
    -slopeOp W Y u = (2 : ℝ) • (ContinuousLinearMap.adjoint (u • bOp W Y u) ∘L (u • bOp W Y u)) := by
  rw [slopeOp, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    smul_smul]
  ext1 f
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply]
  rw [neg_smul, neg_neg]
  congr 1; ring

/-- The pointwise transfer: with `𝒲 = W + R` a.e., `0 ≤ R ≤ M`, `M / u² ≤ δ ≤ 1/12`,
`u² ‖R^𝒲‖ ≤ 6` and `‖u R^𝒲 √Y‖ ≤ K₀ √γ`, the diagonal derivative and the block of `W` are within
`72 δ K₀² γ` and `2 δ K₀² γ` of those of `𝒲`. -/
theorem transfer_point {γ : ℝ} (hγ : 0 < γ) {W R Y bg : Plane → ℝ} {u M MY δ K₀ : ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hRm : Measurable R) (hR0 : ∀ x, 0 ≤ R x) (hR1 : Integrable R)
    (hRM : ∀ x, R x ≤ M) (hYm : Measurable Y) (hYM : ∀ᵐ x ∂volume, |Real.sqrt (Y x)| ≤ MY)
    (hu : 0 < u) (hgap : NoEigenAt W u) (hgapR : NoEigenAt (W + R) u)
    (hbg : bg =ᵐ[volume] W + R) (hres : u ^ 2 * ‖resolvent bg u‖ ≤ 6)
    (hK : ‖u • bOp bg Y u‖ ≤ K₀ * Real.sqrt γ) (hδ : M / u ^ 2 ≤ δ) (hδ1 : δ ≤ 1 / 12) :
    ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (u • bOp W Y u) ∘L (u • bOp W Y u)) -
        (2 : ℝ) • (ContinuousLinearMap.adjoint (u • bOp bg Y u) ∘L (u • bOp bg Y u))‖ ≤
        72 * δ * K₀ ^ 2 * γ ∧
      ‖bsBg W Y u - bsBg bg Y u‖ ≤ 2 * δ * K₀ ^ 2 * γ := by
  have hM0 : 0 ≤ M := (hR0 0).trans (hRM 0)
  have hu2 : 0 < u ^ 2 := by positivity
  have hδ0 : 0 ≤ δ := (div_nonneg hM0 hu2.le).trans hδ
  have hk : resolventKernel bg u = resolventKernel (W + R) u := resolventKernel_congr_ae hbg u
  have hbO : bOp bg Y u = bOp (W + R) Y u := by unfold bOp; rw [hk]
  have hbB : bsBg bg Y u = bsBg (W + R) Y u := by unfold bsBg; rw [hk]
  have hrr : resolvent bg u = resolvent (W + R) u := resolvent_congr_ae hbg u
  set X := u • bOp W Y u
  set Xb := u • bOp bg Y u
  have hXb0 : 0 ≤ ‖Xb‖ := norm_nonneg _
  have hKs : 0 ≤ K₀ * Real.sqrt γ := hXb0.trans hK
  -- `‖Xb - X‖ ≤ 6 δ ‖X‖`
  have hd := norm_bOp_add_sub_le hγ hW hW1 hWm hW0 hRm hR0 hR1 hRM hYm hYM hu hgap hgapR hM0
  have hdiff : ‖Xb - X‖ ≤ 6 * δ * ‖X‖ := by
    have e : Xb - X = u • (bOp (W + R) Y u - bOp W Y u) := by
      simp only [Xb, X, hbO, smul_sub]
    rw [e, norm_smul, Real.norm_of_nonneg hu.le]
    have hX : ‖X‖ = u * ‖bOp W Y u‖ := by
      simp only [X]; rw [norm_smul, Real.norm_of_nonneg hu.le]
    rw [hX]
    have hR' : ‖resolvent bg u‖ ≤ 6 / u ^ 2 := by
      rw [le_div_iff₀ hu2]; linarith [mul_comm (u ^ 2) ‖resolvent bg u‖]
    have hMu : M ≤ δ * u ^ 2 := by rwa [div_le_iff₀ hu2] at hδ
    have hd' := hd
    rw [← hrr] at hd'
    calc u * ‖bOp (W + R) Y u - bOp W Y u‖ ≤ u * (‖resolvent bg u‖ * M * ‖bOp W Y u‖) :=
          mul_le_mul_of_nonneg_left hd' hu.le
      _ ≤ u * ((6 / u ^ 2) * (δ * u ^ 2) * ‖bOp W Y u‖) := by
          gcongr
      _ = 6 * δ * (u * ‖bOp W Y u‖) := by field_simp
  have hX : ‖X‖ ≤ 2 * ‖Xb‖ := by
    have := norm_le_insert' X Xb
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg X]
  have hXK : ‖X‖ ≤ 2 * (K₀ * Real.sqrt γ) := hX.trans (by linarith)
  have hsq : (K₀ * Real.sqrt γ) ^ 2 = K₀ ^ 2 * γ := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
  constructor
  · refine (norm_two_adjoint_comp_sub_le X Xb).trans ?_
    rw [norm_sub_rev]
    calc 2 * ‖Xb - X‖ * (‖X‖ + ‖Xb‖) ≤ 2 * (6 * δ * (2 * (K₀ * Real.sqrt γ))) *
          (2 * (K₀ * Real.sqrt γ) + K₀ * Real.sqrt γ) := by
          gcongr
          · exact hdiff.trans (by gcongr)
      _ = 72 * δ * (K₀ * Real.sqrt γ) ^ 2 := by ring
      _ = 72 * δ * K₀ ^ 2 * γ := by rw [hsq]; ring
  · have hn := norm_bsBg_add_sub_le' hγ hW hW1 hWm hW0 hRm hR0 hR1 hRM hYm hYM hu hgap hgapR hM0
    rw [norm_sub_rev, hbB]
    refine hn.trans ?_
    have hXb : ‖bOp (W + R) Y u‖ = ‖Xb‖ / u := by
      simp only [Xb, hbO]; rw [norm_smul, Real.norm_of_nonneg hu.le]; field_simp
    have hXw : ‖bOp W Y u‖ = ‖X‖ / u := by
      simp only [X]; rw [norm_smul, Real.norm_of_nonneg hu.le]; field_simp
    rw [hXb, hXw]
    calc ‖Xb‖ / u * M * (‖X‖ / u) = (M / u ^ 2) * ‖Xb‖ * ‖X‖ := by field_simp
      _ ≤ δ * (K₀ * Real.sqrt γ) * (2 * (K₀ * Real.sqrt γ)) := by gcongr
      _ = 2 * δ * K₀ ^ 2 * γ := by rw [show δ * (K₀ * Real.sqrt γ) * (2 * (K₀ * Real.sqrt γ)) =
            2 * δ * (K₀ * Real.sqrt γ) ^ 2 by ring, hsq]; ring

end FarSlope

namespace TreeAccount

open FarSlope

variable (A : TreeAccount C)

/-- `𝒲 = W + T_i + R_i` a.e. -/
theorem bg_ae (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    C.bg n =ᵐ[volume] F.W n + A.Tk n i + A.rest n i := by
  filter_upwards [A.bg_add_Y_ae hq, A.core_subset hq] with n hae hsub i
  filter_upwards [hae i] with x hx
  have hY := A.Y_le_hatY n i (hsub i) x
  have hY0 := C.Y_nonneg n i x
  have hsplit : A.hatY n i x = A.Tk n i x + C.Y n i x := by
    unfold hatY Tk
    by_cases hc : x ∈ A.cell n i
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc]; ring
    · have h0 : A.hatY n i x = 0 := by unfold hatY; rw [Set.indicator_of_notMem hc]
      rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
      linarith
  simp only [Pi.add_apply] at hx ⊢
  rw [hsplit] at hx
  have hW : F.W n x = F.W₀ n x + F.Z n x := rfl
  linarith

theorem rest_integrable (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    Integrable (A.rest n i) := by
  filter_upwards [A.bg_ae hq] with n hae i
  have h : (fun x => C.bg n x - (F.W n + A.Tk n i) x) =ᵐ[volume] A.rest n i := by
    filter_upwards [hae i] with x hx
    rw [hx]; simp
  exact ((C.bg_integrable n).sub (A.W_Tk_integrable n i)).congr h

/-- `e^{-b/γ} / u² → 0` uniformly on `[p_i, e p_i]`. -/
theorem exp_div_sq_small (hq : 2 ≤ F.q) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-(b / T.γ n)) / (A.root n i * Real.exp t) ^ 2 ≤ η := by
  obtain ⟨b₀, -, hroot⟩ := A.root_props hq
  have hlog := (isO1_iff.1 F.isO1_gamma_log_h) (b / 4) (by positivity)
  have hγ : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < η * b / 4 :=
    T.γ_lim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hroot, sepRoot_mem C, hlog, hγ] with n hr hs hl hγn i t ht
  obtain ⟨-, -, hp, -, hsep, h2e, hhs⟩ := hr i
  have hγ0 := T.γ_pos n
  have hh := F.h_pos n
  -- `p² ≥ h²/2`
  have hp2 : F.h n ^ 2 / 2 ≤ A.root n i ^ 2 := by
    have : F.h n ^ 2 ≤ C.sepRoot n i ^ 2 := pow_le_pow_left₀ hh.le hhs 2
    linarith
  have hu2 : F.h n ^ 2 / 2 ≤ (A.root n i * Real.exp t) ^ 2 := by
    rw [mul_pow]
    have : 1 ≤ Real.exp t ^ 2 := one_le_pow₀ (Real.one_le_exp ht.1)
    nlinarith
  -- `h² ≥ e^{-b/(2γ)}`
  have hlh : -(b / (4 * T.γ n)) ≤ Real.log (F.h n) := by
    have h1 : T.γ n * |Real.log (F.h n)| < b / 4 := by
      have := (abs_lt.1 hl).2; simpa using this
    have h2 : |Real.log (F.h n)| < b / (4 * T.γ n) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith [neg_abs_le (Real.log (F.h n))]
  have hh2 : Real.exp (-(b / (2 * T.γ n))) ≤ F.h n ^ 2 := by
    have : Real.exp (2 * Real.log (F.h n)) = F.h n ^ 2 := by
      rw [show 2 * Real.log (F.h n) = Real.log (F.h n) + Real.log (F.h n) by ring, Real.exp_add,
        Real.exp_log hh]; ring
    rw [← this]
    refine Real.exp_le_exp.2 ?_
    have : b / (2 * T.γ n) = 2 * (b / (4 * T.γ n)) := by field_simp; ring
    linarith
  -- `e^{-x} ≤ 1/x`
  set x := b / (2 * T.γ n) with hx
  have hx0 : 0 < x := by positivity
  have hex : Real.exp (-x) ≤ 1 / x := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hx0 (by linarith [Real.add_one_le_exp x])
  have hsplit : Real.exp (-(b / T.γ n)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; rw [hx]; field_simp; ring
  have hpos : 0 < F.h n ^ 2 / 2 := by positivity
  calc Real.exp (-(b / T.γ n)) / (A.root n i * Real.exp t) ^ 2
      ≤ Real.exp (-(b / T.γ n)) / (F.h n ^ 2 / 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hpos hu2
    _ = 2 * Real.exp (-x) * (Real.exp (-x) / F.h n ^ 2) := by
        rw [hsplit]; field_simp
    _ ≤ 2 * (1 / x) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        exact hh2
    _ ≤ η := by
        rw [hx, mul_one, one_div, inv_div, show 2 * (2 * T.γ n / b) = 4 * T.γ n / b by ring,
          div_le_iff₀ hb]
        linarith

/-- **The diagonal and neutral inputs** for `W' = W + T_i` on `[p_i, e p_i]`. -/
theorem diag_neut (hq : 2 ≤ F.q) : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-slopeOp (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t) -
          (C.topMass n i / (2 * Real.pi)) • projW (C.topW n i)‖ ≤ ε * T.γ n ∧
        ∃ a : ℝ, ‖bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t) -
          a • projW (C.topW n i)‖ ≤ ε := by
  intro ε hε
  obtain ⟨K₀, hK0, hKev⟩ := C.eventually_norm_resSqrt_le
  obtain ⟨b, hb, hrest⟩ := A.rest_bounds hq
  set δ := min (1 / 12) (ε / (2 * (72 * K₀ ^ 2 + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 12 := min_le_left _ _
  have hδε : δ * (72 * K₀ ^ 2 + 1) ≤ ε / 2 := by
    have h := min_le_right (1 / 12 : ℝ) (ε / (2 * (72 * K₀ ^ 2 + 1)))
    have hp : 0 < 72 * K₀ ^ 2 + 1 := by positivity
    calc δ * (72 * K₀ ^ 2 + 1) ≤ ε / (2 * (72 * K₀ ^ 2 + 1)) * (72 * K₀ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right h hp.le
      _ = ε / 2 := by field_simp
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    (T.γ_lim.eventually (gt_mem_nhds one_pos)).mono fun n h => h.le
  filter_upwards [A.bg_ae hq, hrest, A.rest_integrable hq, A.gap_W_Tk hq, A.window_mem hq,
    bg_kernel_bounds C, C.eventually_norm_resolvent_bg_le, hKev,
    A.exp_div_sq_small hq hb hδ0, diagder C (ε / 2) (by positivity),
    blocks_neutral C ((ε / 2) ^ 2) (by positivity), hγ1] with n hae hR hR1 hgW hwin hbk hres
    hKn hsm hdg hnt hγ1 i t ht
  have hγ := T.γ_pos n
  set u := A.root n i * Real.exp t
  have hu := hwin i t ht
  have hu0 : 0 < u := by
    have := hu.1
    have : 0 < F.h n ^ 2 * Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) / 2 := by
      have := F.h_pos n; positivity
    linarith
  set W' := F.W n + A.Tk n i
  set Y := C.Y n i
  have hne : NoEigenAt (C.bg n) u := (hbk u hu).1
  have hgapR : NoEigenAt (W' + A.rest n i) u := (noEigenAt_congr_ae (hae i) u).1 hne
  obtain ⟨MY, hMY⟩ := Y_bdd (C := C) n i
  have hYM : ∀ᵐ x ∂volume, |Real.sqrt (Y x)| ≤ Real.sqrt MY := by
    filter_upwards [hMY] with x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hx
  have hkb := C.bg_isBoundedKernel n hu0 hne
  have hB : IsBoundedKernel volume fun x y => resolventKernel (C.bg n) u x y * Real.sqrt (Y y) := by
    have h := hkb.mul_mul measurable_const (C.Y_meas n i).sqrt
      (Eventually.of_forall fun _ => le_refl |(1 : ℝ)|) hYM
    simpa only [one_mul] using h
  have hrs : resSqrt (C.bg n) Y u = u • bOp (C.bg n) Y u := resSqrt_eq_smul hB
  have hK : ‖u • bOp (C.bg n) Y u‖ ≤ K₀ * Real.sqrt (T.γ n) := by
    rw [← hrs]; exact hKn u hu i
  obtain ⟨hD, hN⟩ := transfer_point hγ (A.W_Tk_memLp n i) (A.W_Tk_integrable n i)
    (A.W_Tk_measurable n i) (A.W_Tk_nonneg n i) (A.rest_measurable n i) (fun x => (hR i x).1)
    (hR1 i) (fun x => (hR i x).2) (C.Y_meas n i) hYM hu0 (hgW i t ht).1 hgapR (hae i)
    (hres u hu) hK (hsm i t ht) hδ1
  have hK2 : 0 ≤ K₀ ^ 2 * T.γ n := by positivity
  constructor
  · rw [neg_slopeOp_eq]
    have hcr : (C.topMass n i / (2 * Real.pi)) • projW (C.topW n i) = chargeRankOne Y :=
      (C.chargeRankOne_eq n i).symm
    rw [hcr]
    have h2 := hdg u hu i
    rw [hrs] at h2
    calc _ ≤ ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (u • bOp W' Y u) ∘L (u • bOp W' Y u)) -
            (2 : ℝ) • (ContinuousLinearMap.adjoint (u • bOp (C.bg n) Y u) ∘L
              (u • bOp (C.bg n) Y u))‖ +
          ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (u • bOp (C.bg n) Y u) ∘L
              (u • bOp (C.bg n) Y u)) - chargeRankOne Y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 72 * δ * K₀ ^ 2 * T.γ n + ε / 2 * T.γ n := add_le_add hD h2
      _ ≤ ε * T.γ n := by nlinarith
  · obtain ⟨c, hc⟩ := hnt u hu i
    have hlog : Real.exp (Real.log u) = u := Real.exp_log hu0
    have hdec := C.topBlock_decomp n i i (Real.log u) c (ε / 2) (by positivity)
      (by rw [hlog]; exact hkb) (by rw [hlog]; exact hc)
    have htb : C.topBlock n i i (Real.log u) = bsBg (C.bg n) Y u := by
      rw [topBlock_eq_blkA, blkA, hlog]; rfl
    have hro : c • rankOneOp (C.sqrtY n i) (C.sqrtY n i) =
        (c * C.topMass n i) • projW (C.topW n i) := by
      rw [C.sqrtY_eq_smul_topW, ShallowCells.rankOneOp_smul, smul_smul,
        Real.mul_self_sqrt (C.topMass_nonneg n i)]
      rfl
    rw [htb, hro] at hdec
    refine ⟨c * C.topMass n i, ?_⟩
    calc _ ≤ ‖bsBg W' Y u - bsBg (C.bg n) Y u‖ +
          ‖bsBg (C.bg n) Y u - (c * C.topMass n i) • projW (C.topW n i)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ * K₀ ^ 2 * T.γ n + ε / 2 := add_le_add hN hdec
      _ ≤ ε := by
          have : 2 * δ * K₀ ^ 2 * T.γ n ≤ δ * (72 * K₀ ^ 2 + 1) := by
            have : K₀ ^ 2 * T.γ n ≤ K₀ ^ 2 := by nlinarith [sq_nonneg K₀]
            nlinarith
          linarith

end TreeAccount

end LTFixedRank

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

open FarSlope

variable (A : TreeAccount C)

/-- **`far_slope`** from the crossing at the root. -/
theorem far_slope_of_cross (hq : 2 ≤ F.q)
    (hcross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i)) 1 = 1) :
    ∃ c > 0, ∃ η > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    ∃ A' : ℝ → L2 →L[ℝ] L2,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t => bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) (A' t)
        (Set.Icc 0 1) t) ∧
      ContinuousOn A' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : L2, x ≠ 0 →
        eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) 1 - η ≤
          rayleigh (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) x →
        c * T.γ n ≤ -rayleigh (A' t) x :=
  A.far_slope_of hq C.topW C.topMass (Eventually.of_forall fun n i => C.topW_norm n i)
    (fun i => C.top_mass i (Finset.mem_univ i)) hcross
    (fun ε hε => (A.diag_neut hq ε hε).mono fun n h i t ht => (h i t ht).1)
    (fun ε hε => (A.diag_neut hq ε hε).mono fun n h i t ht => (h i t ht).2)

end TreeAccount

end LTFixedRank
