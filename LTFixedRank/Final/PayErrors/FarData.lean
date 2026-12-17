import LTFixedRank.Final.PayErrors.FarCore
import LTFixedRank.Shallow.BackgroundGap
import LTFixedRank.Shallow.BgFacts
import LTFixedRank.Spectral.Resolvent.AEInvariance

/-!
# The analytic data of the far-cell comparison

`TreeAccount.far_data_proof`: eventually, for the backgrounds `W + T_i` and `W + T_i + T'` at the
intermediate root `q`: `Lᵖ` and integrability, `NoEigenAt`, the kernel bounds `|Γ| ≤ C G_q` on
`Ω²`, the Hilbert–Schmidt finiteness of the core `Y_i` against `G_q²`, and `∫ Y_i ≤ 8πγ`.

The additions are below the residual `U - Σ Y_k` (the cells are disjoint and contain the cores),
hence of integral `≤ e^{-b'/γ}`, and below `e^{-b/γ}` after an a.e. truncation. The background
`W` has `0 ≤ Γ^W ≤ G_q` on `Ω²` (`absorbed_screen_ae`) and `q² ‖R^W_q‖ ≤ 2`
(`background_gap_add` with no addition), so `resolventKernel_add_le` applies to both additions.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

private theorem ofReal_one_add_one_fd : ENNReal.ofReal (1 + 1) = 2 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat]

/-- The core `Y_i` is Hilbert–Schmidt against `G_u²`. -/
theorem lintegral_Y_Y_freeKernel_sq_lt_top (n : ℕ) (i : Fin F.q) {u : ℝ} (hu : 0 < u) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y * freeKernel u (x - y) ^ 2) < ⊤ := by
  obtain ⟨K, -, hrow⟩ := lintegral_row_le
  have hγ := T.γ_pos n
  have hp : 0 < Exps.p (T.γ n) := by unfold Exps.p; linarith
  set Y := C.Y n i
  have hYm : Measurable Y := C.Y_measurable n i
  have hY0 : ∀ x, 0 ≤ Y x := C.Y_nonneg n i
  have hYV : ∀ x, Y x ≤ F.V' n x := fun x => (C.Y_le_U n i x).trans (F.U_le_V' n x)
  have hP : ∫⁻ y, ENNReal.ofReal (Y y) ^ Exps.p (T.γ n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (F.lintegral_V'_rpow_ne_top n) (lintegral_mono fun x => ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (hY0 x) hp.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hY0 x) (hYV x) hp.le)
  have hI : ∫⁻ y, ENNReal.ofReal (Y y) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (C.Y_int n i) (Eventually.of_forall hY0)]
    exact ENNReal.ofReal_ne_top
  set R : ℝ≥0∞ := ENNReal.ofReal (4 * ((2 * Real.pi)⁻¹) ^ 2) *
      ((∫⁻ y, ENNReal.ofReal (Y y) ^ Exps.p (T.γ n)) ^ (1 / Exps.p (T.γ n)) *
        ENNReal.ofReal ((2 * K * Exps.Q (T.γ n)) ^ 2)) +
      ENNReal.ofReal (4 * ((2 * Real.pi)⁻¹) ^ 2 * (max 0 (Real.log u⁻¹) + 2) ^ 2 + 2 * 0 ^ 2) *
        ∫⁻ y, ENNReal.ofReal (Y y) with hR
  have hRfin : R ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hP) ENNReal.ofReal_ne_top),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI⟩
  have hrow' : ∀ x, ∫⁻ y, ENNReal.ofReal (Y y * freeKernel u (x - y) ^ 2) ≤ R := fun x => by
    have := hrow (T.γ n) hγ Y hYm hY0 u hu (max 0 (Real.log u⁻¹)) le_rfl 0 le_rfl x
    simpa only [sub_zero] using this
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * freeKernel u (x - y) ^ 2)
      = ∫⁻ x, ENNReal.ofReal (Y x) * ∫⁻ y, ENNReal.ofReal (Y y * freeKernel u (x - y) ^ 2) := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (hY0 x), mul_assoc]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Y x) * R := lintegral_mono fun x => by gcongr; exact hrow' x
    _ = (∫⁻ x, ENNReal.ofReal (Y x)) * R := lintegral_mul_const' _ _ hRfin
    _ < ⊤ := ENNReal.mul_lt_top hI.lt_top hRfin.lt_top

theorem far_data_proof (hq : 2 ≤ F.q) : ∃ Ck > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    MemLp (F.W n + A.Tk n i) (ENNReal.ofReal (1 + T.γ n)) ∧ Integrable (F.W n + A.Tk n i) ∧
    Integrable (A.farT n i) ∧
    NoEigenAt (F.W n + A.Tk n i) (A.midRoot n i) ∧
    NoEigenAt (F.W n + A.Tk n i + A.farT n i) (A.midRoot n i) ∧
    (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W n + A.Tk n i) (A.midRoot n i) p.1 p.2| ≤
        Ck * freeKernel (A.midRoot n i) (p.1 - p.2)) ∧
    (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W n + A.Tk n i + A.farT n i) (A.midRoot n i) p.1 p.2| ≤
        Ck * freeKernel (A.midRoot n i) (p.1 - p.2)) ∧
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y *
      freeKernel (A.midRoot n i) (x - y) ^ 2) < ⊤ ∧
    ∫⁻ x, ENNReal.ofReal (C.Y n i x) ≤ ENNReal.ofReal (8 * Real.pi * T.γ n) := by
  obtain ⟨b, hb, hrest⟩ := A.rest_bounds hq
  obtain ⟨b₀, b₀', hb₀, hb₀', hres⟩ := C.residual_ae
  obtain ⟨-, cs, Cs, hcs, hscr⟩ := ShallowCells.absorbed_screen_ae F
  obtain ⟨bp, -, hprops⟩ := A.root_props hq
  obtain ⟨δ, hδ, C', hC', hadd⟩ := resolventKernel_add_le (γ := 1) one_pos (C := 2) two_pos
  refine ⟨1 + C' * δ, by positivity, ?_⟩
  have hgapW := F.background_gap_add hb (fun _ => (0 : Plane → ℝ)) (fun _ => measurable_const)
    (fun _ _ => le_rfl) (fun _ => MemLp.zero)
    (fun _ => Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 := eventually_gamma_le_bga T one_pos
  have he₂ : ∀ᶠ n in (𝔘 : Filter ℕ), Real.exp (-(b₀' / T.γ n)) ≤ δ / 2 := by
    filter_upwards [eventually_gamma_le_bga T (show 0 < δ / 2 * b₀' by positivity)] with n hn
    exact FinalStage.exp_neg_le_of_gamma_bga (T.γ_pos n) (by positivity) hn
  filter_upwards [hrest, hres, A.core_subset hq, A.far_crossings hq, hprops, sepRoot_mem C,
    hgapW, hscr, F.eventually_exp_div_sq_le_bga hb₀ (show 0 < δ / 4 by positivity),
    F.eventually_exp_div_sq_le_bga hb (show 0 < δ / 4 by positivity), he₂, hγ1,
    C.eventually_mass_le] with n hrest hres hsub hcross hprops hsepR hgapW hscr he₀ he₁ he₂ hγ1
    hmass i
  have hγ := T.γ_pos n
  set q := A.midRoot n i with hq_def
  set e₀ := Real.exp (-(b₀ / T.γ n)) with he₀_def
  set e₁ := Real.exp (-(b / T.γ n)) with he₁_def
  set e₂ := Real.exp (-(b₀' / T.γ n)) with he₂_def
  set R : Plane → ℝ := F.U n - ∑ k, C.Y n k with hR
  have hRm : Measurable R := C.residual_measurable n
  have hRx : ∀ x, R x = F.U n x - ∑ k, C.Y n k x := fun x => by simp [hR]
  have hR0 : ∀ x, 0 ≤ R x := fun x => by
    simpa [hR] using C.residual_nonneg n x
  -- the window
  obtain ⟨-, -, hpq, hqe⟩ := hcross i
  obtain ⟨hpwin, -, hp0, hpb, -⟩ := hprops i
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hqwin : q ∈ shallowWindow (T.γ n) (F.h n) := by
    refine ⟨hpwin.1.trans hpq, ?_⟩
    have hh0 := F.h_pos_bga n
    have hh1 := F.h_le_one n
    have ht : 1 ≤ T.γ n ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by norm_num)
    have h1 : Real.exp 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.exp_le_exp.2 ht
    have h2 : 1 ≤ (F.h n)⁻¹ := one_le_inv_iff₀.2 ⟨hh0, hh1⟩
    have hp1 : A.root n i ≤ 1 := hpb.trans (hsepR i).2
    have he0 := Real.exp_pos 1
    calc q ≤ Real.exp 1 * A.root n i := hqe
      _ ≤ Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hp1 he0.le
      _ ≤ 2 * (F.h n)⁻¹ * Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := by nlinarith
  have hq2 : 0 < q ^ 2 := by positivity
  -- the background `W`
  obtain ⟨hWgap, hWnorm⟩ := hgapW q hqwin
  simp only [add_zero] at hWgap hWnorm
  have hWm : Measurable (F.W n) := (F.W₀_measurable n).add (F.Z_measurable n)
  have hW0 : ∀ x, 0 ≤ F.W n x := fun x => add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)
  have hWV : ∀ x, F.W n x ≤ F.V' n x := fun x => F.W_le_V' n x
  have hW1 : Integrable (F.W n) := (F.W₀_integrable n).add (F.Z_integrable n hγ1)
  have hW2 : MemLp (F.W n) (ENNReal.ofReal (1 + 1)) := by
    rw [ofReal_one_add_one_fd]; exact (F.dominated_V' n hWm hW0 hWV).2.2.1
  have hWK : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      0 ≤ resolventKernel (F.W n) q p.1 p.2 ∧
        resolventKernel (F.W n) q p.1 p.2 ≤ freeKernel q (p.1 - p.2) := by
    filter_upwards [hscr q hqwin] with p hp h1 h2
    obtain ⟨hl, hu, -, -⟩ := hp h1 h2
    have hK0 := besselK0_nonneg (q * ‖p.1 - p.2‖)
    have hpi := Real.pi_pos
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hcs.le hK0]
    · rw [freeKernel, le_inv_mul_iff₀ (by positivity)]; linarith
  have hWK2 : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W n) q p.1 p.2| ≤ 2 * freeKernel q (p.1 - p.2) := by
    filter_upwards [hWK] with p hp h1 h2
    obtain ⟨h0, hle⟩ := hp h1 h2
    rw [abs_of_nonneg h0]
    have : 0 ≤ freeKernel q (p.1 - p.2) := mul_nonneg (by positivity) (besselK0_nonneg _)
    linarith
  -- the additions are below the residual
  have hYcell : ∀ x ∈ A.cell n i, ∑ k, C.Y n k x = C.Y n i x := by
    intro x hx
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      Finset.sum_eq_zero fun k hk => A.Y_eq_zero_of_notMem n k (hsub k)
        (Set.disjoint_left.1 (A.cell_disjoint n (Finset.ne_of_mem_erase hk).symm) hx), zero_add]
  have hTkR : ∀ x, A.Tk n i x ≤ R x := by
    intro x
    by_cases hx : x ∈ A.cell n i
    · simp only [Tk, Set.indicator_of_mem hx, hR, Pi.sub_apply, Finset.sum_apply, hYcell x hx,
        le_refl]
    · simp only [Tk, Set.indicator_of_notMem hx]; exact hR0 x
  have hfar_notcell : ∀ x ∈ A.farSet n i, x ∉ A.cell n i := by
    intro x hx hxi
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx
    exact Set.disjoint_left.1 (A.cell_disjoint n (Finset.ne_of_mem_erase hk)) hxk hxi
  have hfarR : ∀ x, A.farT n i x ≤ R x := by
    intro x
    by_cases hx : x ∈ A.farSet n i
    · simp only [farT, Set.indicator_of_mem hx]
      refine (min_le_left _ _).trans ?_
      rw [A.restRaw_eq_of_notMem n i hsub (hfar_notcell x hx)]
      simp [hR]
    · simp only [farT, Set.indicator_of_notMem hx]; exact hR0 x
  have hfar0 : ∀ x, 0 ≤ A.farT n i x := fun x =>
    Set.indicator_nonneg (fun x _ => (hrest i x).1) x
  have hfarM : ∀ x, A.farT n i x ≤ e₁ := fun x => by
    unfold farT
    by_cases hx : x ∈ A.farSet n i
    · rw [Set.indicator_of_mem hx]; exact (hrest i x).2
    · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
  have hfarm : Measurable (A.farT n i) := (A.rest_measurable n i).indicator (A.farSet_meas n i)
  have hfarΩ : ∀ x, x ∉ F.Ω n → A.farT n i x = 0 := fun x hx => by
    unfold farT
    exact Set.indicator_of_notMem
      (fun h => hx (Set.iUnion₂_subset (fun k _ => A.cell_subset n k) h)) _
  -- the truncated cell addition
  set Tk' : Plane → ℝ := fun x => min (A.Tk n i x) e₀ with hTk'
  have hTk'm : Measurable Tk' := (A.Tk_measurable n i).min measurable_const
  have hTk'0 : ∀ x, 0 ≤ Tk' x := fun x => le_min (A.Tk_nonneg n i x) (Real.exp_pos _).le
  have hTk'M : ∀ x, Tk' x ≤ e₀ := fun x => min_le_right _ _
  have hTk'Tk : ∀ x, Tk' x ≤ A.Tk n i x := fun x => min_le_left _ _
  have hTkae : A.Tk n i =ᵐ[volume] Tk' := by
    filter_upwards [hres.1] with x hx
    exact (min_eq_left ((hTkR x).trans (by rw [hRx]; exact hx))).symm
  have hTk'cell : ∀ x, x ∉ A.cell n i → Tk' x = 0 := fun x hx => by
    simp only [hTk', Tk, Set.indicator_of_notMem hx]; exact min_eq_left (Real.exp_pos _).le
  have hTk'Ω : ∀ x, x ∉ F.Ω n → Tk' x = 0 := fun x hx =>
    hTk'cell x fun h => hx (A.cell_subset n i h)
  set T2 : Plane → ℝ := Tk' + A.farT n i with hT2
  have hT2m : Measurable T2 := hTk'm.add hfarm
  have hT20 : ∀ x, 0 ≤ T2 x := fun x => add_nonneg (hTk'0 x) (hfar0 x)
  have hT2M : ∀ x, T2 x ≤ e₀ + e₁ := fun x => add_le_add (hTk'M x) (hfarM x)
  have hT2Ω : ∀ x, x ∉ F.Ω n → T2 x = 0 := fun x hx => by
    simp only [hT2, Pi.add_apply, hTk'Ω x hx, hfarΩ x hx, add_zero]
  have hT2R : ∀ x, T2 x ≤ R x := by
    intro x
    by_cases hx : x ∈ A.cell n i
    · have : A.farT n i x = 0 := by
        unfold farT
        exact Set.indicator_of_notMem (fun h => hfar_notcell x h hx) _
      simp only [hT2, Pi.add_apply, this, add_zero]
      exact (hTk'Tk x).trans (hTkR x)
    · simp only [hT2, Pi.add_apply, hTk'cell x hx, zero_add]; exact hfarR x
  -- integrals below the residual
  have hsmallInt : ∀ f : Plane → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R x) →
      Integrable f ∧ ∫ x, f x ≤ e₂ := by
    intro f hfm hf0 hfR
    have hl : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal e₂ :=
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfR x)).trans
        ((le_of_eq (lintegral_congr fun x => by rw [hRx])).trans hres.2)
    refine ⟨⟨hfm.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]
      exact hl.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hl
  obtain ⟨hTk'1, hTk'I⟩ := hsmallInt Tk' hTk'm hTk'0 fun x => (hTk'Tk x).trans (hTkR x)
  obtain ⟨hT21, hT2I⟩ := hsmallInt T2 hT2m hT20 hT2R
  obtain ⟨hTk1, -⟩ := hsmallInt (A.Tk n i) (A.Tk_measurable n i) (A.Tk_nonneg n i) hTkR
  obtain ⟨hfar1, -⟩ := hsmallInt (A.farT n i) hfarm hfar0 hfarR
  -- the smallness condition
  have hM0 : e₀ / q ^ 2 ≤ δ / 4 := he₀ q hqwin
  have hM1 : e₁ / q ^ 2 ≤ δ / 4 := he₁ q hqwin
  have hd1 : (∫ x, Tk' x) + e₀ / q ^ 2 ≤ δ := by linarith
  have hd2 : (∫ x, T2 x) + (e₀ + e₁) / q ^ 2 ≤ δ := by rw [add_div]; linarith
  obtain ⟨hgap1, hK1, -⟩ := hadd (F.W n) Tk' (F.Ω n) q e₀ hW2 hW1 hWm hW0 (F.Ω_meas n) hTk'm
    hTk'0 hTk'Ω hTk'M hTk'1 hq0 hWgap hWnorm hWK2 hd1
  obtain ⟨hgap2, hK2, -⟩ := hadd (F.W n) T2 (F.Ω n) q (e₀ + e₁) hW2 hW1 hWm hW0 (F.Ω_meas n)
    hT2m hT20 hT2Ω hT2M hT21 hq0 hWgap hWnorm hWK2 hd2
  -- transfer to the true additions
  have hae1 : F.W n + A.Tk n i =ᵐ[volume] F.W n + Tk' := by
    filter_upwards [hTkae] with x hx
    simp only [Pi.add_apply, hx]
  have hae2 : F.W n + A.Tk n i + A.farT n i =ᵐ[volume] F.W n + T2 := by
    filter_upwards [hTkae] with x hx
    simp only [hT2, Pi.add_apply, hx]; ring
  have hkbound : ∀ (V : Plane → ℝ) (d : ℝ), d ≤ δ →
      (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        |resolventKernel V q p.1 p.2 - resolventKernel (F.W n) q p.1 p.2| ≤
          C' * d * freeKernel q (p.1 - p.2)) →
      ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        |resolventKernel V q p.1 p.2| ≤ (1 + C' * δ) * freeKernel q (p.1 - p.2) := by
    intro V d hd hK
    filter_upwards [hK, hWK] with p hp hpW h1 h2
    have hG : 0 ≤ freeKernel q (p.1 - p.2) := mul_nonneg (by positivity) (besselK0_nonneg _)
    obtain ⟨h0, hle⟩ := hpW h1 h2
    have h3 := hp h1 h2
    have h4 : C' * d * freeKernel q (p.1 - p.2) ≤ C' * δ * freeKernel q (p.1 - p.2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC'.le) hG
    calc |resolventKernel V q p.1 p.2|
        ≤ |resolventKernel V q p.1 p.2 - resolventKernel (F.W n) q p.1 p.2| +
            |resolventKernel (F.W n) q p.1 p.2| := by
          have := abs_sub_abs_le_abs_sub (resolventKernel V q p.1 p.2)
            (resolventKernel (F.W n) q p.1 p.2)
          linarith
      _ ≤ C' * δ * freeKernel q (p.1 - p.2) + freeKernel q (p.1 - p.2) := by
          rw [abs_of_nonneg h0]; linarith
      _ = (1 + C' * δ) * freeKernel q (p.1 - p.2) := by ring
  have hTkV : ∀ x, A.Tk n i x ≤ F.V' n x := fun x => by
    have h1 := hTkR x
    rw [hRx] at h1
    have h2 : 0 ≤ ∑ k, C.Y n k x := Finset.sum_nonneg fun k _ => C.Y_nonneg n k x
    linarith [F.U_le_V' n x]
  refine ⟨(F.memLp_of_le_V' n hWm hW0 hWV).add
      (F.memLp_of_le_V' n (A.Tk_measurable n i) (A.Tk_nonneg n i) hTkV),
    hW1.add hTk1, hfar1, (noEigenAt_congr_ae hae1 q).2 hgap1,
    (noEigenAt_congr_ae hae2 q).2 hgap2, ?_, ?_,
    lintegral_Y_Y_freeKernel_sq_lt_top (C := C) n i hq0, ?_⟩
  · rw [resolventKernel_congr_ae hae1]
    exact hkbound _ _ hd1 hK1
  · rw [resolventKernel_congr_ae hae2]
    exact hkbound _ _ hd2 hK2
  · rw [← ofReal_integral_eq_lintegral_ofReal (C.Y_int n i)
      (Eventually.of_forall (C.Y_nonneg n i))]
    exact ENNReal.ofReal_le_ofReal (hmass i)

end TreeAccount

end LTFixedRank
