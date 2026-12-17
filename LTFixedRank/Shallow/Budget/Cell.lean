import LTFixedRank.Shallow.Budget.Weighted
import LTFixedRank.Screen.Joining
import LTFixedRank.Scalar.RankOne
import LTFixedRank.Shallow.Budget.CellScalar

/-!
# One physical cell of the budget (Section 5.3, first paragraph)

Let `0 ≤ Ŷ` vanish off `E ⊆ Ω`, `P > 0`, and let the background kernel `Γ = Γ^W_P` satisfy
`(screenout)` on `Ω` with poles `X_l` at positive depths `T_l = log(s_l/P)`. If
`√Ŷ R^W_P √Ŷ` has largest eigenvalue at least one, a normalized vector `g` with
`⟨g, √Ŷ Γ √Ŷ g⟩ ≥ 1 - δ` may be taken nonnegative (the kernel is nonnegative on `Ω × Ω`).
With the source `f = √Ŷ g ≥ 0`, `ψ = G_P * f`, `ν = ⟨f, ψ⟩` (the free form energy of `ψ` at `P`)
and `S = Σ_l ψ(X_l)² / T_l`:

* `1 - δ ≤ ν` and `c S ≤ ν - 1 + δ` (the deficit `G - Γ ≥ c Σ` of `(screenout)`);
* `ν² ≤ ∫_E Ŷ ψ²` (Cauchy–Schwarz, `‖g‖ = 1`);
* `∫ ψ^{2Q} ≤ (L₁/P^r)^{1/γ} ν^Q` (`(scalar)`: `∫ Y ψ² ≤ ‖B_Y(P)‖ ν` and the dual of
  `P^r ‖B_Y(P)‖^p ≤ L₁ ∫ Y^p`);
* `P^r ν^p ≤ L₁ ∫ Ŷ^p` (`ν ≤ ‖B_Ŷ(P)‖` and `(scalar)`);
* `ψ(X_l) < ∞` (the poles are at positive distance from `Ω`).
-/

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Budget

theorem isBoundedKernel_resolventKernel (W : Plane → ℝ) (u : ℝ) :
    IsBoundedKernel volume (resolventKernel W u) := by
  unfold resolventKernel
  split_ifs with h
  · exact h.choose_spec.1
  · refine ⟨aestronglyMeasurable_const, 0, fun f g _ _ => ?_⟩
    simp

theorem KernelBound.mono_ae {k k' : Plane → Plane → ℝ} {C : NNReal}
    (hC : KernelBound volume k C)
    (h : ∀ᵐ p ∂((volume : Measure Plane).prod volume), |k' p.1 p.2| ≤ |k p.1 p.2|) :
    KernelBound volume k' C := by
  intro f g hf hg
  refine le_trans (lintegral_mono_ae ?_) (hC f g hf hg)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  gcongr
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hy

theorem exists_top_vector {T : L2 →L[ℝ] L2} (h : 1 ≤ eig T 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : L2, ‖g‖ = 1 ∧ 1 - δ ≤ ⟪T g, g⟫_ℝ := by
  have hlt : 1 - δ < eig T 1 := by linarith
  obtain ⟨V₀, hV₀⟩ := exists_finrank_of_eig_pos (lt_of_lt_of_le one_pos h)
  have : Nonempty {V : Submodule ℝ L2 // Module.finrank ℝ V = 1} := ⟨⟨V₀, hV₀⟩⟩
  obtain ⟨V, hV⟩ := exists_lt_of_lt_ciSup hlt
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_finrank V.2 le_rfl
  have hr : 1 - δ < rayleigh T x := lt_of_lt_of_le hV (minRayleigh_le hx hx0)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], ?_⟩
  have hin := le_inner_of_le_rayleigh hx0 hr.le
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [show ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪T x, x⟫_ℝ) = ⟪T x, x⟫_ℝ / ‖x‖ ^ 2 by field_simp,
    le_div_iff₀ (by positivity)]
  exact hin

end Budget

theorem exists_cell_source {γ P δ c C : ℝ} (hγ : 0 < γ) (hP : 0 < P) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hc : 0 < c)
    {W Ŷ : Plane → ℝ} {Ω E : Set Plane} {npole : ℕ} {X : Fin npole → Plane}
    {s : Fin npole → ℝ} (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) (hŶm : Measurable Ŷ)
    (hŶ0 : ∀ x, 0 ≤ Ŷ x) (hŶE : ∀ x ∉ E, Ŷ x = 0) (hŶp : MemLp Ŷ (ENNReal.ofReal (1 + γ)))
    (_hclear : ∀ l, ∃ ρ > 0, ∀ x ∈ Ω, ρ ≤ ‖x - X l‖) (hT : ∀ l, 0 < Real.log (s l / P))
    (hscr : ScreenOut (resolventKernel W P) P Ω X (fun l => Real.log (s l / P)) c C)
    (heig : 1 ≤ eig (bsBg W Ŷ P) 1) :
    ∃ f : Plane → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∉ E, f x = 0) ∧ ∃ ν : ℝ,
      1 - δ ≤ ν ∧
      ENNReal.ofReal ν = ∫⁻ x, ENNReal.ofReal (f x) * freePot P f x ∧
      ENNReal.ofReal (ν ^ 2) ≤ ∫⁻ x in E, ENNReal.ofReal (Ŷ x) * freePot P f x ^ 2 ∧
      ∫⁻ x, freePot P f x ^ (2 * Exps.Q γ) ≤
        ENNReal.ofReal ((L1 γ / P ^ Exps.r γ) ^ (1 / γ) * ν ^ Exps.Q γ) ∧
      P ^ Exps.r γ * ν ^ Exps.p γ ≤ L1 γ * potInt γ Ŷ Set.univ ∧
      (∀ l, freePot P f (X l) ≠ ⊤) ∧
      c * ∑ l, (freePot P f (X l)).toReal ^ 2 / Real.log (s l / P) ≤ ν - 1 + δ := by
  classical
  set Γ := resolventKernel W P with hΓ
  set sY : Plane → ℝ := fun x => Real.sqrt (Ŷ x) with hsY
  have hsYm : Measurable sY := hŶm.sqrt
  have hsY0 : ∀ x, 0 ≤ sY x := fun x => Real.sqrt_nonneg _
  have hsYE : ∀ x ∉ E, sY x = 0 := fun x hx => by simp [hsY, hŶE x hx]
  set kbg : Plane → Plane → ℝ := fun x y => sY x * Γ x y * sY y with hkbg
  set kb : Plane → Plane → ℝ := fun x y => sY x * freeKernel P (x - y) * sY y with hkb
  have hkb0 : ∀ x y, 0 ≤ kb x y := fun x y =>
    mul_nonneg (mul_nonneg (hsY0 x) (freeKernel_nonneg P _)) (hsY0 y)
  have hkbB : IsBoundedKernel volume kb := isBoundedKernel_bs hγ hŶm hŶ0 hŶp hP
  set Dk : Plane → Plane → ℝ := fun x y =>
    (2 * Real.pi)⁻¹ * c * poleSum P X (fun l => Real.log (s l / P)) x y with hDk
  have hpole0 : ∀ x y, 0 ≤ poleSum P X (fun l => Real.log (s l / P)) x y := fun x y =>
    Finset.sum_nonneg fun l _ => div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _))
      (hT l).le
  have hπ : 0 < 2 * Real.pi := by positivity
  have hDk0 : ∀ x y, 0 ≤ Dk x y := fun x y =>
    mul_nonneg (mul_nonneg (inv_nonneg.2 hπ.le) hc.le) (hpole0 x y)
  have hab : ∀ᵐ p ∂((volume : Measure Plane).prod volume), 0 ≤ kbg p.1 p.2 ∧
      kbg p.1 p.2 + sY p.1 * Dk p.1 p.2 * sY p.2 ≤ kb p.1 p.2 := by
    filter_upwards [hscr] with p hp
    by_cases h1 : p.1 ∈ Ω ∧ p.2 ∈ Ω
    · obtain ⟨hlow, -, hdef, -⟩ := hp h1.1 h1.2
      have hK0 := besselK0_nonneg (P * ‖p.1 - p.2‖)
      have hΓ0 : 0 ≤ Γ p.1 p.2 := by
        have h0 : 0 ≤ 2 * Real.pi * Γ p.1 p.2 := le_trans (mul_nonneg hc.le hK0) hlow
        by_contra hneg
        push Not at hneg
        linarith [mul_neg_of_pos_of_neg hπ hneg]
      have hG : freeKernel P (p.1 - p.2) = (2 * Real.pi)⁻¹ * besselK0 (P * ‖p.1 - p.2‖) := rfl
      have hsum : Γ p.1 p.2 + Dk p.1 p.2 ≤ freeKernel P (p.1 - p.2) := by
        rw [hG]
        simp only [hDk]
        have h2 : (2 * Real.pi)⁻¹ * (c * poleSum P X (fun l => Real.log (s l / P)) p.1 p.2) ≤
            (2 * Real.pi)⁻¹ * (besselK0 (P * ‖p.1 - p.2‖) - 2 * Real.pi * Γ p.1 p.2) :=
          mul_le_mul_of_nonneg_left hdef (by positivity)
        have h3 : (2 * Real.pi)⁻¹ * (2 * Real.pi * Γ p.1 p.2) = Γ p.1 p.2 := by
          field_simp
        nlinarith
      refine ⟨mul_nonneg (mul_nonneg (hsY0 _) hΓ0) (hsY0 _), ?_⟩
      simp only [hkbg, hkb]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (hsY0 p.1)) (hsY0 p.2)
      nlinarith
    · have hz : sY p.1 = 0 ∨ sY p.2 = 0 := by
        by_cases h1' : p.1 ∈ Ω
        · exact Or.inr (hsYE _ fun h => h1 ⟨h1', hEΩ h⟩)
        · exact Or.inl (hsYE _ fun h => h1' (hEΩ h))
      rcases hz with hz | hz <;> simp [hkbg, hkb, hz]
  have hkbgB : IsBoundedKernel volume kbg := by
    have hΓB := Budget.isBoundedKernel_resolventKernel W P
    refine ⟨?_, ?_⟩
    · exact ((hsYm.comp measurable_fst).aestronglyMeasurable.mul hΓB.aestronglyMeasurable).mul
        (hsYm.comp measurable_snd).aestronglyMeasurable
    · obtain ⟨C0, hC0⟩ := hkbB.exists_bound
      refine ⟨C0, Budget.KernelBound.mono_ae hC0 ?_⟩
      filter_upwards [hab] with p hp
      rw [abs_of_nonneg hp.1, abs_of_nonneg (hkb0 _ _)]
      have := mul_nonneg (mul_nonneg (hsY0 p.1) (mul_nonneg (inv_nonneg.2 hπ.le)
        (mul_nonneg hc.le (hpole0 p.1 p.2)))) (hsY0 p.2)
      simp only [hDk] at hp
      linarith [hp.2]
  obtain ⟨g, hg1, hgT⟩ := Budget.exists_top_vector heig hδ
  have hgm : Measurable (g : Plane → ℝ) := (Lp.stronglyMeasurable g).measurable
  set f : Plane → ℝ := fun x => sY x * |g x| with hfdef
  have hfm : Measurable f := hsYm.mul (continuous_abs.measurable.comp hgm)
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (hsY0 x) (abs_nonneg _)
  have hfE : ∀ x ∉ E, f x = 0 := fun x hx => by simp [hfdef, hsYE x hx]
  set F : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (f x) with hFdef
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hfm
  set A := Budget.kerForm P F F with hAdef
  have henorm : ∀ (a b : Plane) (t : ℝ), 0 ≤ t →
      ‖g a‖ₑ * ENNReal.ofReal t * ‖g b‖ₑ = ENNReal.ofReal (|g a| * t * |g b|) := by
    intro a b t ht
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) ht)]
  have hFF : ∀ (a b : Plane) (t : ℝ), 0 ≤ t →
      F a * ENNReal.ofReal t * F b = ENNReal.ofReal (|g a| * (sY a * t * sY b) * |g b|) := by
    intro a b t ht
    simp only [hFdef, hfdef]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hsY0 a) (abs_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hsY0 a) (abs_nonneg _)) ht)]
    congr 1; ring
  -- the quadratic form of the background operator
  set Bq := ∫⁻ x, ∫⁻ y, ‖g x‖ₑ * ‖kbg x y‖ₑ * ‖g y‖ₑ with hBqdef
  have hBqfin : Bq < ⊤ := lintegral_kernel_lt_top hkbgB g g
  have hs1 : ⟪bsBg W Ŷ P g, g⟫_ℝ ≤ Bq.toReal := by
    rw [real_inner_comm, show bsBg W Ŷ P = kernelOp volume kbg from rfl, inner_kernelOp hkbgB]
    have hstep : ∫⁻ x, ‖g x * ∫ y, kbg x y * g y‖ₑ ≤ Bq := by
      refine lintegral_mono fun x => ?_
      rw [eNorm_mul]
      calc ‖g x‖ₑ * ‖∫ y, kbg x y * g y‖ₑ ≤ ‖g x‖ₑ * ∫⁻ y, ‖kbg x y * g y‖ₑ := by
            gcongr; exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y, ‖g x‖ₑ * ‖kbg x y‖ₑ * ‖g y‖ₑ := by
            rw [← lintegral_const_mul' _ _ eNorm_ne_top]
            exact lintegral_congr fun y => by rw [eNorm_mul, mul_assoc]
    calc ∫ x, g x * ∫ y, kbg x y * g y ≤ ‖∫ x, g x * ∫ y, kbg x y * g y‖ := Real.le_norm_self _
      _ = ‖∫ x, g x * ∫ y, kbg x y * g y‖ₑ.toReal := (toReal_eNorm _).symm
      _ ≤ (∫⁻ x, ‖g x * ∫ y, kbg x y * g y‖ₑ).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hBqfin.ne hstep)
            (eNorm_integral_le_lintegral_eNorm _)
      _ ≤ Bq.toReal := ENNReal.toReal_mono hBqfin.ne hstep
  -- the pole form and the comparison `B + D ≤ A`
  have hDkm : ∀ x, Measurable (Dk x) := fun x => by
    have hs : Measurable fun y => poleSum P X (fun l => Real.log (s l / P)) x y := by
      unfold poleSum
      exact Finset.measurable_sum (f := fun l y => besselK0 (P * ‖x - X l‖) *
        besselK0 (P * ‖y - X l‖) / Real.log (s l / P)) _ fun l _ =>
        (measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
          (measurable_id.sub_const _).norm))).div_const _
    exact measurable_const.mul hs
  set Dq := ∫⁻ x, ∫⁻ y, F x * ENNReal.ofReal (Dk x y) * F y with hDqdef
  have hBDA : Bq + Dq ≤ A := by
    have hDm : Measurable fun x => ∫⁻ y, F x * ENNReal.ofReal (Dk x y) * F y := by
      refine Measurable.lintegral_prod_right' (f := fun p : Plane × Plane =>
        F p.1 * ENNReal.ofReal (Dk p.1 p.2) * F p.2) ?_
      refine ((hFm.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp ?_)).mul
        (hFm.comp measurable_snd)
      have hs : Measurable fun p : Plane × Plane =>
          poleSum P X (fun l => Real.log (s l / P)) p.1 p.2 := by
        unfold poleSum
        exact Finset.measurable_sum (f := fun l (p : Plane × Plane) => besselK0 (P * ‖p.1 - X l‖) *
          besselK0 (P * ‖p.2 - X l‖) / Real.log (s l / P)) _ fun l _ =>
          ((measurable_besselK0.comp (measurable_const.mul
          (measurable_fst.sub_const _).norm)).mul (measurable_besselK0.comp (measurable_const.mul
          (measurable_snd.sub_const _).norm))).div_const _
      exact measurable_const.mul hs
    rw [hBqdef, hDqdef, ← lintegral_add_right _ hDm, hAdef]
    unfold Budget.kerForm
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hab] with x hx
    rw [← lintegral_add_right (fun y => ‖g x‖ₑ * ‖kbg x y‖ₑ * ‖g y‖ₑ)
      (g := fun y => F x * ENNReal.ofReal (Dk x y) * F y) ((measurable_const.mul
      (ENNReal.measurable_ofReal.comp (hDkm x))).mul hFm)]
    refine lintegral_mono_ae ?_
    filter_upwards [hx] with y hy
    have hD0 := hDk0 x y
    rw [Real.eNorm_eq_ofReal_abs (kbg x y), abs_of_nonneg hy.1, henorm x y _ hy.1,
      hFF x y _ hD0, hFF x y _ (freeKernel_nonneg P _),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (abs_nonneg _) hy.1) (abs_nonneg _))
        (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (hsY0 x) hD0)
          (hsY0 y))) (abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hy.2
    simp only [hkb] at h2
    have : |g x| * kbg x y * |g y| + |g x| * (sY x * Dk x y * sY y) * |g y| =
        |g x| * |g y| * (kbg x y + sY x * Dk x y * sY y) := by ring
    rw [this]
    have h3 : |g x| * (sY x * freeKernel P (x - y) * sY y) * |g y| =
        |g x| * |g y| * (sY x * freeKernel P (x - y) * sY y) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hAfin : A ≠ ⊤ := by
    have heq : A = ∫⁻ x, ∫⁻ y, ‖g x‖ₑ * ‖kb x y‖ₑ * ‖g y‖ₑ := by
      rw [hAdef]
      unfold Budget.kerForm
      refine lintegral_congr fun x => lintegral_congr fun y => ?_
      rw [Real.eNorm_eq_ofReal_abs (kb x y), abs_of_nonneg (hkb0 x y), henorm x y _ (hkb0 x y),
        hFF x y _ (freeKernel_nonneg P _)]
    rw [heq]
    exact (lintegral_kernel_lt_top hkbB g g).ne
  -- the pole form
  set ψ := freePot P f with hψdef
  set K : Fin npole → Plane → ℝ := fun l x => besselK0 (P * ‖x - X l‖) with hKdef
  have hK0 : ∀ l x, 0 ≤ K l x := fun l x => besselK0_nonneg _
  have hKm : ∀ l, Measurable (K l) := fun l =>
    measurable_besselK0.comp (measurable_const.mul (measurable_id.sub_const _).norm)
  have hψX : ∀ l, ∫⁻ y, ENNReal.ofReal (f y * K l y) = ENNReal.ofReal (2 * Real.pi) * ψ (X l) := by
    intro l
    rw [hψdef, freePot, ← lintegral_const_mul]
    · refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul hπ.le]
      congr 1
      simp only [hKdef, freeKernel, norm_sub_rev (X l) y]
      field_simp
    · exact ENNReal.measurable_ofReal.comp (((measurable_freeKernel P).comp
        (measurable_const.sub measurable_id)).mul hfm)
  have hDq : Dq = ∑ l, ENNReal.ofReal (2 * Real.pi * c / Real.log (s l / P)) * ψ (X l) ^ 2 := by
    have hpt : ∀ x y, F x * ENNReal.ofReal (Dk x y) * F y =
        ∑ l, ENNReal.ofReal ((2 * Real.pi)⁻¹ * c / Real.log (s l / P)) *
          (ENNReal.ofReal (f x * K l x) * ENNReal.ofReal (f y * K l y)) := by
      intro x y
      have hterm : ∀ l, 0 ≤ (2 * Real.pi)⁻¹ * c / Real.log (s l / P) := fun l => by
        have := hT l; positivity
      calc F x * ENNReal.ofReal (Dk x y) * F y = ENNReal.ofReal (f x * Dk x y * f y) := by
            simp only [hFdef]
            rw [← ENNReal.ofReal_mul (hf0 x), ← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (hDk0 x y))]
        _ = ENNReal.ofReal (∑ l, (2 * Real.pi)⁻¹ * c / Real.log (s l / P) *
              ((f x * K l x) * (f y * K l y))) := by
            congr 1
            simp only [hDk, poleSum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [hKdef]; ring
        _ = _ := by
            rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hterm l)
              (mul_nonneg (mul_nonneg (hf0 x) (hK0 l x)) (mul_nonneg (hf0 y) (hK0 l y)))]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [ENNReal.ofReal_mul (hterm l), ENNReal.ofReal_mul (mul_nonneg (hf0 x) (hK0 l x))]
    set cl : Fin npole → ℝ≥0∞ := fun l =>
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * c / Real.log (s l / P)) with hcl
    set al : Fin npole → Plane → ℝ≥0∞ := fun l x => ENNReal.ofReal (f x * K l x) with hal
    have halm : ∀ l, Measurable (al l) := fun l =>
      ENNReal.measurable_ofReal.comp (hfm.mul (hKm l))
    have hinner : ∀ x, ∫⁻ y, ∑ l, cl l * (al l x * al l y) =
        ∑ l, cl l * al l x * ∫⁻ y, al l y := by
      intro x
      rw [lintegral_finsetSum _ fun l _ => ((halm l).const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← lintegral_const_mul _ (halm l)]
      exact lintegral_congr fun y => by ring
    rw [hDqdef, show (∫⁻ x, ∫⁻ y, F x * ENNReal.ofReal (Dk x y) * F y) =
        ∫⁻ x, ∑ l, cl l * al l x * ∫⁻ y, al l y from
      lintegral_congr fun x => (lintegral_congr fun y => hpt x y).trans (hinner x)]
    rw [lintegral_finsetSum _ fun l _ => ((halm l).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lintegral_mul_const _ ((halm l).const_mul _), lintegral_const_mul _ (halm l)]
    rw [show ∫⁻ y, al l y = ENNReal.ofReal (2 * Real.pi) * ψ (X l) from hψX l]
    have hT' := hT l
    rw [show ENNReal.ofReal (2 * Real.pi * c / Real.log (s l / P)) =
        cl l * ENNReal.ofReal (2 * Real.pi) ^ 2 by
      simp only [hcl]
      rw [← ENNReal.ofReal_pow hπ.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp]
    ring
  -- reals
  have hDqfin : Dq ≠ ⊤ := ne_top_of_le_ne_top hAfin (le_trans le_add_self hBDA)
  have hψfin : ∀ l, ψ (X l) ≠ ⊤ := by
    intro l h
    have hterm : ENNReal.ofReal (2 * Real.pi * c / Real.log (s l / P)) * ψ (X l) ^ 2 ≤ Dq := by
      rw [hDq]
      exact Finset.single_le_sum (f := fun l => ENNReal.ofReal (2 * Real.pi * c /
        Real.log (s l / P)) * ψ (X l) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ l)
    have hpos : ENNReal.ofReal (2 * Real.pi * c / Real.log (s l / P)) ≠ 0 := by
      have := hT l; rw [ENNReal.ofReal_ne_zero_iff]; positivity
    rw [h, ENNReal.top_pow two_ne_zero, ENNReal.mul_top hpos, top_le_iff] at hterm
    exact hDqfin hterm
  set ν := A.toReal with hνdef
  have hAν : A = ENNReal.ofReal ν := (ENNReal.ofReal_toReal hAfin).symm
  have hsum : Bq.toReal + Dq.toReal ≤ ν := by
    rw [← ENNReal.toReal_add hBqfin.ne hDqfin]
    exact ENNReal.toReal_mono hAfin hBDA
  have hDqreal : Dq.toReal = ∑ l, 2 * Real.pi * c / Real.log (s l / P) * (ψ (X l)).toReal ^ 2 := by
    rw [hDq, ENNReal.toReal_sum fun l _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (hψfin l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hT l; positivity),
      ENNReal.toReal_pow]
  have hcS : c * ∑ l, (ψ (X l)).toReal ^ 2 / Real.log (s l / P) ≤ Dq.toReal := by
    rw [hDqreal, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hTl := hT l
    have hψ2 : 0 ≤ (ψ (X l)).toReal ^ 2 := sq_nonneg _
    rw [show c * ((ψ (X l)).toReal ^ 2 / Real.log (s l / P)) =
        c / Real.log (s l / P) * (ψ (X l)).toReal ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ hψ2
    rw [mul_div_assoc]
    have : 0 ≤ c / Real.log (s l / P) := by positivity
    nlinarith [Real.pi_gt_three]
  have hDq0 : 0 ≤ Dq.toReal := ENNReal.toReal_nonneg
  have hBq_lb : 1 - δ ≤ Bq.toReal := hgT.trans hs1
  have hν1 : 1 - δ ≤ ν := by linarith
  -- `Ŷ ≠ 0`
  have hŶne : ¬ Ŷ =ᵐ[volume] 0 := by
    intro h0
    have hF0 : F =ᵐ[volume] 0 := by
      filter_upwards [h0] with x hx
      simp [hFdef, hfdef, hsY, hx]
    have : A = 0 := by
      rw [hAdef, Budget.kerForm_congr_ae hF0 hF0]
      simp [Budget.kerForm]
    have hν0 : ν = 0 := by rw [hνdef, this]; rfl
    linarith
  have hŶadm : Admissible γ Ŷ := ⟨hŶm, hŶ0, hŶp, hŶne⟩
  -- `ν ≤ ‖B_Ŷ(P)‖`
  have hgabs : MemLp (fun x => ‖g x‖) 2 := (Lp.memLp g).norm
  set ga : L2 := hgabs.toLp _ with hgadef
  have hga : (ga : Plane → ℝ) =ᵐ[volume] fun x => ‖g x‖ := MemLp.coeFn_toLp hgabs
  have hganorm : ‖ga‖ = 1 := by
    rw [hgadef, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def, hg1]
  have hνB : ν ≤ ‖bsMul Ŷ P‖ := by
    have hga0 : ∀ᵐ x ∂volume, 0 ≤ ga x := by
      filter_upwards [hga] with x hx; rw [hx]; exact norm_nonneg _
    have hk := Budget.kerForm_sqrt_le hγ hŶm hŶ0 hŶp hP ga hga0
    have hcong : (fun x => ENNReal.ofReal (Real.sqrt (Ŷ x) * ga x)) =ᵐ[volume] F := by
      filter_upwards [hga] with x hx
      simp only [hFdef, hfdef, hsY, hx, Real.norm_eq_abs]
    rw [Budget.kerForm_congr_ae hcong hcong, hganorm, one_pow, mul_one, ← hAdef, hAν] at hk
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 hk
  have hprice : P ^ Exps.r γ * ν ^ Exps.p γ ≤ L1 γ * potInt γ Ŷ Set.univ := by
    have hsb := scalar_bound hγ hŶadm hP
    have hν0 : 0 ≤ ν := ENNReal.toReal_nonneg
    calc P ^ Exps.r γ * ν ^ Exps.p γ ≤ P ^ Exps.r γ * ‖bsMul Ŷ P‖ ^ Exps.p γ :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hν0 hνB (Exps.p_pos hγ).le)
            (rpow_nonneg hP.le _)
      _ ≤ _ := hsb
  -- `ν² ≤ ∫_E Ŷ ψ²`
  have hgsq : ∫⁻ x, ENNReal.ofReal |g x| ^ (2 : ℝ) = 1 := by
    have he : eLpNorm g 2 volume = 1 := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), ← Lp.norm_def, hg1, ENNReal.ofReal_one]
    rw [eLpNorm_two_eq (Lp.aestronglyMeasurable g)] at he
    have h2 : ∫⁻ x, ‖g x‖ₑ ^ 2 = 1 := by
      have := congrArg (· ^ (2 : ℝ)) he
      simp only [ENNReal.one_rpow] at this
      rw [← ENNReal.rpow_mul] at this
      norm_num at this
      exact this
    rw [← h2]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two]
  have hCS : A ^ 2 ≤ ∫⁻ x in E, ENNReal.ofReal (Ŷ x) * ψ x ^ 2 := by
    have hAeq : A = ∫⁻ x, ENNReal.ofReal |g x| * (ENNReal.ofReal (sY x) * ψ x) := by
      rw [hAdef, hFdef, Budget.kerForm_eq_freePot P _ f hfm]
      refine lintegral_congr fun x => ?_
      simp only [hfdef]
      rw [ENNReal.ofReal_mul (hsY0 x)]; ring
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun x => ENNReal.ofReal |g x|) (g := fun x => ENNReal.ofReal (sY x) * ψ x)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm)).aemeasurable
      ((ENNReal.measurable_ofReal.comp hsYm).mul (measurable_freePot P hfm)).aemeasurable
    rw [hgsq, ENNReal.one_rpow, one_mul] at hH
    have hJ : ∫⁻ x, (ENNReal.ofReal (sY x) * ψ x) ^ (2 : ℝ) =
        ∫⁻ x in E, ENNReal.ofReal (Ŷ x) * ψ x ^ 2 := by
      rw [← lintegral_indicator hE]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (hsY0 x), hsY]
      simp only
      rw [Real.sq_sqrt (hŶ0 x)]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hŶE x hx]; simp
    rw [hJ] at hH
    simp only [Pi.mul_apply] at hH
    rw [← hAeq] at hH
    calc A ^ 2 ≤ ((∫⁻ x in E, ENNReal.ofReal (Ŷ x) * ψ x ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hH 2
      _ = _ := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  refine ⟨f, hfm, hf0, hfE, ν, hν1, ?_, ?_, ?_, hprice, hψfin, ?_⟩
  · rw [← hAν, hAdef, hFdef, Budget.kerForm_eq_freePot P _ f hfm]
  · rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hAν]; exact hCS
  · exact Budget.lintegral_freePot_rpow_le hγ hP hfm hAfin
  · linarith
