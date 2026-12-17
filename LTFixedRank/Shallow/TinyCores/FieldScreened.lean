import LTFixedRank.Shallow.TinyCores
import LTFixedRank.Cut.Fields.Group.FieldSup
import LTFixedRank.Cut.NextExterior.Dilation

/-!
# The shallow fields against the compact background (paper, Section 5.2, l.520)

In the final units of a `FinalStage`, every shallow field `φ = F'_i` (`i ≥ m`) solves
`φ = R^{W₀}_a(U₀ φ)` on `Ω` at its momentum `a = κ_i / k_{m+1}`, and the upper half of
`(screenout)` for `W₀` (`FinalStage.screen`) gives the screened inequality
`|φ(x)| ≤ ∫_Ω G_a(x - y) V'(y) |φ(y)| dy` for a.e. `x ∈ Ω` (`field_screened_W₀`).

Proof: `elField_screened` in the original units, on the exterior `Ω₀ = {y | k y ∈ Ω}` of the
original background `Ω₀ᶜ 𝟙 V = (W₀)` dilated by `k⁻¹`; the gap and the screen transfer by
`noEigenAt_rescale` and `screenOut_rescale`, and the inequality returns to final units by the
change of variables `y = k y₀`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace FinalStage

variable (F : FinalStage T)

private theorem kSq_one_ne_top_fs (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

private theorem k_anti_fs (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have h1 := kSq_one_ne_top_fs (T := T) n
  have hi_top : kSq (T.V n) i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone _ hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone _ hii'))

private theorem one_le_j_fs (F : FinalStage T) : 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

private theorem k_top_pos_fs (F : FinalStage T) (n : ℕ) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ :=
    ne_top_of_le_ne_top (kSq_one_ne_top_fs n) (kSq_antitone _ F.one_le_j_fs)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

private theorem unit_pos_fs (n : ℕ) : 0 < T.k n (F.m + 1) :=
  (F.k_top_pos_fs n).trans_le
    (k_anti_fs n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))

/-- The momentum of every field is at least `h`. -/
theorem h_le_fieldMom_fs (n : ℕ) (i : Fin (T.el n).M) :
    F.h n ≤ (T.el n).κ i / T.k n (F.m + 1) := by
  have hlow : T.k n j ≤ (T.el n).κ i := by
    rcases lt_or_ge (i : ℕ) j with h | h
    · rw [(T.el n).κ_eq i h]; exact k_anti_fs n (by omega) (by omega)
    · rw [(T.el n).κ_top i h]; rfl
  exact div_le_div_of_nonneg_right hlow (F.unit_pos_fs n).le

/-- The momentum of a shallow field is at most `1`. -/
theorem fieldMom_le_one_fs (n : ℕ) (i : Fin (T.el n).M) (hi : F.m ≤ (i : ℕ)) :
    (T.el n).κ i / T.k n (F.m + 1) ≤ 1 := by
  have hup : (T.el n).κ i ≤ T.k n (F.m + 1) := by
    rcases lt_or_ge (i : ℕ) j with h | h
    · rw [(T.el n).κ_eq i h]; exact k_anti_fs n (by omega) (by omega)
    · rw [(T.el n).κ_top i h]
      exact k_anti_fs n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega)
  exact div_le_one_of_le₀ hup (F.unit_pos_fs n).le

/-- The momentum of a shallow field lies in the shallow window. -/
theorem fieldMom_mem_window_fs (n : ℕ) (i : Fin (T.el n).M) (hi : F.m ≤ (i : ℕ)) :
    (T.el n).κ i / T.k n (F.m + 1) ∈ shallowWindow (T.γ n) (F.h n) := by
  have hk := F.unit_pos_fs n
  have hγ := T.γ_pos n
  have hha := F.h_le_fieldMom_fs n i
  have ha1 := F.fieldMom_le_one_fs n i hi
  have hh : 0 < F.h n := div_pos (F.k_top_pos_fs n) hk
  have hh1 : F.h n ≤ 1 := hha.trans ha1
  have e1 : Real.exp (-(T.γ n ^ (-(1 / 2 : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have e2 : 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.one_le_exp (by positivity)
  constructor
  · refine le_trans ?_ hha
    have : F.h n ^ 2 ≤ F.h n := by nlinarith
    nlinarith [Real.exp_pos (-(T.γ n ^ (-(1 / 2 : ℝ))))]
  · refine ha1.trans ?_
    have : 1 ≤ (F.h n)⁻¹ := one_le_inv₀ hh |>.2 hh1
    nlinarith

end FinalStage

private theorem rescale_inv_rescale_fs {k : ℝ} (hk : 0 < k) (W : Plane → ℝ) :
    rescale k⁻¹ 0 (rescale k 0 W) = W := by
  funext x
  simp only [rescale, zero_add, inv_inv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  field_simp

/-- **The screened inequality for the shallow fields against `W₀`**: on `Ω`, every shallow field
satisfies `|φ| ≤ ∫_Ω G_a(x - y) V' |φ|` at its own momentum `a = κ_i / k_{m+1}`. -/
theorem field_screened_W₀ (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ i : Fin (T.el n).M, F.m ≤ (i : ℕ) → ∀ᵐ x ∂volume, x ∈ F.Ω n →
      ENNReal.ofReal |F.field n i x| ≤
        ∫⁻ y in F.Ω n, ENNReal.ofReal (freeKernel ((T.el n).κ i / T.k n (F.m + 1)) (x - y) *
          F.V' n y * |F.field n i y|) := by
  obtain ⟨cs, Cs, hcs, hscr⟩ := F.screen
  filter_upwards [hscr, F.W₀_gap] with n hsc hgapn i hi
  have hγ := T.γ_pos n
  set k := T.k n (F.m + 1) with hkdef
  have hk : 0 < k := F.unit_pos_fs n
  set κ := (T.el n).κ i with hκdef
  have hκ : 0 < κ := (T.el n).κ_pos i
  set a := κ / k with hadef
  have ha : a ∈ shallowWindow (T.γ n) (F.h n) := F.fieldMom_mem_window_fs n i hi
  have ha0 : 0 < a := div_pos hκ hk
  set Ω := F.Ω n
  set Ω₀ : Set Plane := {y | k • y ∈ Ω} with hΩ₀
  have hΩm : MeasurableSet Ω := F.Ω_meas n
  have hΩ₀m : MeasurableSet Ω₀ := measurableSet_preimage (measurable_const_smul k) hΩm
  set V := (T.opt n).V
  have hVm : Measurable V := (T.opt n).admissible.1
  have hV0 : ∀ x, 0 ≤ V x := (T.opt n).admissible.2.1
  set Wo : Plane → ℝ := Ω₀ᶜ.indicator V with hWo
  have hWom : Measurable Wo := hVm.indicator hΩ₀m.compl
  have hWo0 : ∀ x, 0 ≤ Wo x := fun x => Set.indicator_nonneg (fun y _ => hV0 y) x
  have hWop : MemLp Wo (ENNReal.ofReal (1 + T.γ n)) :=
    (T.opt n).admissible.2.2.1.indicator hΩ₀m.compl.nullMeasurableSet
  have hWoi : Integrable Wo :=
    (optimizer_integrable_bdd hγ F.one_le_j_fs (T.opt n)).1.indicator hΩ₀m.compl
  -- `W₀` is the original background dilated by `k`
  have hW₀eq : F.W₀ n = rescale k 0 Wo := by
    funext x
    simp only [FinalStage.W₀, rescale, zero_add, hWo]
    by_cases hx : x ∈ Ω
    · have : k⁻¹ • x ∈ Ω₀ := by
        show k • k⁻¹ • x ∈ Ω
        rwa [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx),
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 this), mul_zero]
    · have : k⁻¹ • x ∉ Ω₀ := by
        show k • k⁻¹ • x ∉ Ω
        rwa [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      rw [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_mem (Set.mem_compl this),
        F.V'_eq n, rescale, zero_add]
      rfl
  have hWkm : Measurable (rescale k 0 Wo) := by
    unfold rescale
    exact measurable_const.mul (hWom.comp (measurable_const.add (measurable_const_smul _)))
  have hWk0 : ∀ x, 0 ≤ rescale k 0 Wo x := fun x => by
    unfold rescale; exact mul_nonneg (sq_nonneg _) (hWo0 _)
  have hgapW₀ : NoEigenAt (rescale k 0 Wo) a := by
    rw [← hW₀eq]
    intro m hm heq
    rcases hgapn a ha m hm with h0 | h4
    · rw [h0] at heq
      have := ENNReal.ofReal_eq_zero.1 heq.symm
      nlinarith
    · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      nlinarith
  have hkinv : 0 < k⁻¹ := inv_pos.2 hk
  have hgap : NoEigenAt Wo κ := by
    have h := Dilation.noEigenAt_rescale hkinv hgapW₀
    rwa [rescale_inv_rescale_fs hk, hadef, div_inv_eq_mul, div_mul_cancel₀ _ hk.ne'] at h
  -- the screen in original units
  have hscW : ScreenOut (resolventKernel (rescale k 0 Wo) a) a Ω (F.X n)
      (fun l => Real.log (F.s n l / a)) cs Cs := by
    rw [← hW₀eq]; exact hsc a ha
  have hsc0 := Dilation.screenOut_rescale hkinv hγ
    (Cells.memLp_rescale hγ hk 0 hWom hWo0 hWop) (Dilation.integrable_rescale hk hWoi) hWkm hWk0
    ha0 hgapW₀ hscW
  rw [rescale_inv_rescale_fs hk, hadef, div_inv_eq_mul, div_mul_cancel₀ _ hk.ne', inv_inv] at hsc0
  have hscr0 : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω₀ → p.2 ∈ Ω₀ →
      0 ≤ resolventKernel (Ω₀ᶜ.indicator V) κ p.1 p.2 ∧
      2 * Real.pi * resolventKernel (Ω₀ᶜ.indicator V) κ p.1 p.2 ≤
        besselK0 (κ * ‖p.1 - p.2‖) := by
    filter_upwards [hsc0] with p hp h1 h2
    obtain ⟨hlo, hhi, -, -⟩ := hp h1 h2
    refine ⟨?_, hhi⟩
    have : 0 ≤ cs * besselK0 (κ * ‖p.1 - p.2‖) := mul_nonneg hcs.le (besselK0_nonneg _)
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 (this.trans hlo)
  have hel := elField_screened hγ F.one_le_j_fs (T.opt n) (T.el n) i hΩ₀m hgap hscr0
  -- back to final units
  have hpull := (Dilation.qmp_inv_smul hk).ae hel
  filter_upwards [hpull] with x hx hxΩ
  have hx0 : k⁻¹ • x ∈ Ω₀ := by
    show k • k⁻¹ • x ∈ Ω
    rwa [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have h1 := hx hx0
  set e := elField (T.el n) i
  have hem : Measurable e := measurable_elField _ _
  have hfield : ∀ y, F.field n i y = k ^ (-T.γ n) * e (k⁻¹ • y) := fun y => rfl
  have hkγ : 0 < k ^ (-T.γ n) := Real.rpow_pos_of_pos hk _
  set g : Plane → ℝ≥0∞ := Ω.indicator fun y =>
    ENNReal.ofReal (freeKernel a (x - y) * F.V' n y * |F.field n i y|) with hg
  have hgm : Measurable g := by
    refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) hΩm
    refine ((measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
      (measurable_const.sub measurable_id).norm))).mul (F.measurable_V' n)).mul ?_
    exact (measurable_const.mul (hem.comp (measurable_const_smul _))).abs
  have hgk : ∀ y₀, g (k • y₀) = ENNReal.ofReal (k ^ (-T.γ n) * k⁻¹ ^ 2) *
      Ω₀.indicator (fun y => ENNReal.ofReal (freeKernel κ (k⁻¹ • x - y) * V y * |e y|)) y₀ := by
    intro y₀
    by_cases hy : y₀ ∈ Ω₀
    · have hy' : k • y₀ ∈ Ω := hy
      rw [hg, Set.indicator_of_mem hy', Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hkk : k⁻¹ • k • y₀ = y₀ := by rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      have hG : freeKernel a (x - k • y₀) = freeKernel κ (k⁻¹ • x - y₀) := by
        rw [hadef, Dilation.freeKernel_div hk, hkk]
      have hV' : F.V' n (k • y₀) = k⁻¹ ^ 2 * V y₀ := by
        rw [F.V'_eq n, rescale, zero_add, hkk]; rfl
      rw [hG, hV', hfield, hkk, abs_mul, abs_of_pos hkγ]
      ring
    · have hy' : k • y₀ ∉ Ω := hy
      rw [hg, Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, mul_zero]
  have hint : ∫⁻ y in Ω, ENNReal.ofReal (freeKernel a (x - y) * F.V' n y * |F.field n i y|) =
      ENNReal.ofReal (k ^ (-T.γ n)) *
        ∫⁻ y in Ω₀, ENNReal.ofReal (freeKernel κ (k⁻¹ • x - y) * V y * |e y|) := by
    rw [← lintegral_indicator hΩm, ← lintegral_indicator hΩ₀m]
    have hc := lintegral_smul_comp_eq hk hgm
    simp_rw [hgk] at hc
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hc
    have hk2 : ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (k ^ 2)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    calc ∫⁻ y, g y = ENNReal.ofReal (k ^ 2) * (ENNReal.ofReal (k ^ 2)⁻¹ * ∫⁻ y, g y) := by
          rw [← mul_assoc, hk2, one_mul]
      _ = ENNReal.ofReal (k ^ 2) * (ENNReal.ofReal (k ^ (-T.γ n) * k⁻¹ ^ 2) *
            ∫⁻ y, Ω₀.indicator (fun y => ENNReal.ofReal
              (freeKernel κ (k⁻¹ • x - y) * V y * |e y|)) y) := by rw [hc]
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  rw [hint, hfield, abs_mul, abs_of_pos hkγ, ENNReal.ofReal_mul hkγ.le]
  gcongr

end LTFixedRank
