import LTFixedRank.Shallow.Blocks.Mixed

/-!
# The neutral part of the diagonal blocks (paper, Section 5.4, `(blocks)`, `‖Q_i A_ii‖ = o(1)`)

`blocks_neutral_of` proves, in Hilbert–Schmidt (lintegral) form, that the diagonal kernel of
`A_ii = √Y_i R_u^𝒲 √Y_i` is `o(1)`-close to a constant on `Y_i ⊗ Y_i`, from:

* the free diagonal estimate (hypothesis `hfree`, requested from the `ShallowCells` owner as
  `free_diag`; paper l.529);
* the change of kernel from `W` to `𝒲 = W + Z₀` in Hilbert–Schmidt form (hypothesis `hbg`);
* `(screenout)` for `W` (`ShallowCells.absorbed_screen_ae`) and the pole moments `hpole`
  (paper l.611: "the
  deficit costs `O(μ_i Σ M_l²/T_l) = o(1)` in Hilbert–Schmidt norm").

The screened deficit is bounded through `K₀ ≤ 12 ℓ`, so that
`Σ_u(x,y) ≤ 144 Σ_l ℓ(u|x-X_l|) ℓ(u|y-X_l|)/T_l`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

lemma besselK0_le_twelve_ell (z : ℝ) (hz : 0 ≤ z) : besselK0 z ≤ 12 * ell z := by
  rcases hz.lt_or_eq with hz | hz
  · refine (besselK0_le_exp_ell hz).trans ?_
    have h1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 1 ≤ Real.sqrt (1 + z) := Real.one_le_sqrt.2 (by linarith)
    have he := (ell_pos z).le
    have : Real.exp (-z) * ell z / Real.sqrt (1 + z) ≤ ell z := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp (-z) * ell z ≤ 1 * ell z := by gcongr
        _ ≤ ell z * Real.sqrt (1 + z) := by nlinarith
    linarith
  · rw [← hz, besselK0_zero]; have := ell_pos 0; linarith

/-- Additivity of iterated lintegrals when the second summand is jointly measurable. -/
theorem lintegral_lintegral_add_right (f g : Plane → Plane → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x, ∫⁻ y, (f x y + g x y) = (∫⁻ x, ∫⁻ y, f x y) + ∫⁻ x, ∫⁻ y, g x y := by
  have hin : ∀ x, ∫⁻ y, (f x y + g x y) = (∫⁻ y, f x y) + ∫⁻ y, g x y := fun x =>
    have hgx : Measurable fun y => g x y := hg.comp measurable_prodMk_left
    lintegral_add_right' (μ := volume) (f x) hgx.aemeasurable
  simp_rw [hin]
  have hgm : Measurable fun x => ∫⁻ y, g x y := hg.lintegral_prod_right' (ν := volume)
  exact lintegral_add_right' (μ := volume) _ hgm.aemeasurable

set_option maxHeartbeats 1600000 in
/-- **`(blocks)`, neutral part**, from the free diagonal estimate `hfree`, the background change
`hbg` and the pole moments `hpole`. -/
theorem blocks_neutral_of (C : ShallowCells F)
    (hYm : ∀ n i, Measurable (C.Y n i))
    (hfree : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∃ c : ℝ, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y *
        (freeKernel u (x - y) - c) ^ 2) ≤ ENNReal.ofReal ε)
    (hbg : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y *
        (resolventKernel (C.bg n) u x y - resolventKernel (F.W n) u x y) ^ 2) ≤ ENNReal.ofReal ε)
    (hpole : ∀ l, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δ * Real.log (F.s n l / u))) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i, ∃ c : ℝ,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y *
        (resolventKernel (C.bg n) u x y - c) ^ 2) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨cs, Cs, hcs, hscr⟩ := (ShallowCells.absorbed_screen_ae F).2
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  set np := F.npole
  set a := (|Cs| / (2 * Real.pi)) ^ 2 * 144 ^ 2
  have ha : 0 ≤ a := by positivity
  set K := 3 * a * (np : ℝ) ^ 2
  set δp := min 1 (ε / (3 * (K + 1)))
  have hδp : 0 < δp := lt_min one_pos (by positivity)
  have hδp1 : δp ≤ 1 := min_le_left _ _
  have hpole' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δp * Real.log (F.s n l / u)) := by
    rw [eventually_all]; exact fun l => hpole l δp hδp
  filter_upwards [hfree (ε / 9) (by positivity), hbg (ε / 9) (by positivity), hscr, hdeep, hpos,
    hpole'] with n hfreen hbgn hscrn hdeepn hhn hpolen
  intro u hu i
  obtain ⟨c, hc⟩ := hfreen u hu i
  refine ⟨c, ?_⟩
  have hγn := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have hτ0 : ∀ l, 0 < Real.log (F.s n l / u) := fun l =>
    lt_of_lt_of_le (by positivity) (hdeepn l u hu)
  set τ : Fin np → ℝ := fun l => Real.log (F.s n l / u)
  set Y := C.Y n i
  have hY0 := C.cell_nonneg n i
  have hYm' := hYm n i
  set e : Fin np → Plane → ℝ := fun l x => ell (u * ‖x - F.X n l‖)
  have he0 : ∀ l x, 0 ≤ e l x := fun l x => (ell_pos _).le
  have hem : ∀ l, Measurable (e l) := fun l => measurable_ell.comp (by fun_prop)
  set B : Fin np → ℝ := fun l => 3 * a * np / τ l ^ 2
  have hB0 : ∀ l, 0 ≤ B l := fun l => by positivity
  set ΓW := resolventKernel (F.W n) u
  set Γ := resolventKernel (C.bg n) u
  -- pointwise bound
  have hpt : ∀ᵐ x, ∀ᵐ y, ENNReal.ofReal (Y x * Y y * (Γ x y - c) ^ 2) ≤
      3 * ENNReal.ofReal (Y x * Y y * (Γ x y - ΓW x y) ^ 2) +
        (3 * ENNReal.ofReal (Y x * Y y * (freeKernel u (x - y) - c) ^ 2) +
          ∑ l, ENNReal.ofReal (B l * (Y x * e l x ^ 2)) * ENNReal.ofReal (Y y * e l y ^ 2)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hscrn u hu)] with x hx
    filter_upwards [hx] with y hy
    have hYY : 0 ≤ Y x * Y y := mul_nonneg (hY0 x) (hY0 y)
    -- the screened deficit term
    have hdef : Y x * Y y * (ΓW x y - freeKernel u (x - y)) ^ 2 ≤
        ∑ l, a * np / τ l ^ 2 * (Y x * e l x ^ 2) * (Y y * e l y ^ 2) := by
      by_cases hYx : Y x = 0
      · rw [hYx]; simp only [zero_mul]
        exact Finset.sum_nonneg fun l _ => by
          have := hY0 y; have := he0 l y; positivity
      by_cases hYy : Y y = 0
      · rw [hYy]; simp
      obtain ⟨-, hxΩ⟩ := C.mem_of_Y_ne_zero hYx
      obtain ⟨-, hyΩ⟩ := C.mem_of_Y_ne_zero hYy
      obtain ⟨-, -, hlow, hup⟩ := hy hxΩ hyΩ
      have hsum0 : 0 ≤ poleSum u (F.X n) τ x y := by
        rw [poleSum]
        exact Finset.sum_nonneg fun l _ =>
          div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)) (hτ0 l).le
      have hsumle : poleSum u (F.X n) τ x y ≤ ∑ l, 144 * (e l x * e l y) / τ l := by
        rw [poleSum]
        refine Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_right ?_ (hτ0 l).le
        have h1 := besselK0_le_twelve_ell (u * ‖x - F.X n l‖) (by positivity)
        have h2 := besselK0_le_twelve_ell (u * ‖y - F.X n l‖) (by positivity)
        calc besselK0 (u * ‖x - F.X n l‖) * besselK0 (u * ‖y - F.X n l‖)
            ≤ (12 * e l x) * (12 * e l y) :=
              mul_le_mul h1 h2 (besselK0_nonneg _) (by have := he0 l x; positivity)
          _ = 144 * (e l x * e l y) := by ring
      set Kd := besselK0 (u * ‖x - y‖)
      have hGxy : freeKernel u (x - y) = (2 * Real.pi)⁻¹ * Kd := rfl
      have hlow' : 0 ≤ Kd - 2 * Real.pi * ΓW x y := le_trans (mul_nonneg hcs.le hsum0) hlow
      have hab : |ΓW x y - freeKernel u (x - y)| ≤
          |Cs| / (2 * Real.pi) * ∑ l, 144 * (e l x * e l y) / τ l := by
        have : ΓW x y - freeKernel u (x - y) =
            -((2 * Real.pi)⁻¹ * (Kd - 2 * Real.pi * ΓW x y)) := by
          rw [hGxy]; field_simp; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
        have hup' : Kd - 2 * Real.pi * ΓW x y ≤ |Cs| * ∑ l, 144 * (e l x * e l y) / τ l :=
          hup.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cs) hsum0).trans
            (mul_le_mul_of_nonneg_left hsumle (abs_nonneg _)))
        calc (2 * Real.pi)⁻¹ * (Kd - 2 * Real.pi * ΓW x y)
            ≤ (2 * Real.pi)⁻¹ * (|Cs| * ∑ l, 144 * (e l x * e l y) / τ l) := by gcongr
          _ = _ := by ring
      have hsq : (ΓW x y - freeKernel u (x - y)) ^ 2 ≤
          (|Cs| / (2 * Real.pi) * ∑ l, 144 * (e l x * e l y) / τ l) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hCS : (∑ l, 144 * (e l x * e l y) / τ l) ^ 2 ≤
          np * ∑ l, (144 * (e l x * e l y) / τ l) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun l => 144 * (e l x * e l y) / τ l)
        rwa [Finset.card_univ, Fintype.card_fin] at this
      calc Y x * Y y * (ΓW x y - freeKernel u (x - y)) ^ 2
          ≤ Y x * Y y * ((|Cs| / (2 * Real.pi)) ^ 2 *
              (np * ∑ l, (144 * (e l x * e l y) / τ l) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (hsq.trans ?_) hYY
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = ∑ l, a * np / τ l ^ 2 * (Y x * e l x ^ 2) * (Y y * e l y ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            have := (hτ0 l).ne'
            simp only [a]
            field_simp
    have h3 : Y x * Y y * (Γ x y - c) ^ 2 ≤ 3 * (Y x * Y y * (Γ x y - ΓW x y) ^ 2) +
        (3 * (Y x * Y y * (freeKernel u (x - y) - c) ^ 2) +
          3 * (Y x * Y y * (ΓW x y - freeKernel u (x - y)) ^ 2)) := by
      have : (Γ x y - c) ^ 2 ≤ 3 * (Γ x y - ΓW x y) ^ 2 + 3 * (freeKernel u (x - y) - c) ^ 2 +
          3 * (ΓW x y - freeKernel u (x - y)) ^ 2 := by
        nlinarith [sq_nonneg (Γ x y - ΓW x y - (freeKernel u (x - y) - c)),
          sq_nonneg (Γ x y - ΓW x y - (ΓW x y - freeKernel u (x - y))),
          sq_nonneg (freeKernel u (x - y) - c - (ΓW x y - freeKernel u (x - y)))]
      nlinarith [mul_le_mul_of_nonneg_left this hYY]
    have hterm : ∀ l, 0 ≤ B l * (Y x * e l x ^ 2) * (Y y * e l y ^ 2) := fun l => by
      have := hB0 l; have := hY0 x; have := hY0 y; positivity
    calc ENNReal.ofReal (Y x * Y y * (Γ x y - c) ^ 2)
        ≤ ENNReal.ofReal (3 * (Y x * Y y * (Γ x y - ΓW x y) ^ 2) +
            (3 * (Y x * Y y * (freeKernel u (x - y) - c) ^ 2) +
              ∑ l, B l * (Y x * e l x ^ 2) * (Y y * e l y ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
          have hle : 3 * (Y x * Y y * (ΓW x y - freeKernel u (x - y)) ^ 2) ≤
              ∑ l, B l * (Y x * e l x ^ 2) * (Y y * e l y ^ 2) := by
            calc 3 * (Y x * Y y * (ΓW x y - freeKernel u (x - y)) ^ 2)
                ≤ 3 * ∑ l, a * np / τ l ^ 2 * (Y x * e l x ^ 2) * (Y y * e l y ^ 2) := by
                  linarith
              _ = ∑ l, B l * (Y x * e l x ^ 2) * (Y y * e l y ^ 2) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun l _ => by simp only [B]; ring
          linarith
      _ = _ := by
          have hYY3 : 0 ≤ Y x * Y y * (Γ x y - ΓW x y) ^ 2 := by positivity
          have hF3 : 0 ≤ Y x * Y y * (freeKernel u (x - y) - c) ^ 2 := by positivity
          have e3 : ∀ X : ℝ, 0 ≤ X → ENNReal.ofReal (3 * X) = 3 * ENNReal.ofReal X := by
            intro X hX
            rw [ENNReal.ofReal_mul (by norm_num)]; simp
          rw [ENNReal.ofReal_add (by positivity) (add_nonneg (by positivity)
              (Finset.sum_nonneg fun l _ => hterm l)),
            ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun l _ => hterm l),
            ENNReal.ofReal_sum_of_nonneg (fun l _ => hterm l), e3 _ hYY3, e3 _ hF3]
          congr 2
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [ENNReal.ofReal_mul (by have := hB0 l; have := hY0 x; positivity)]
  refine (lintegral_mono_ae (hpt.mono fun x hx => lintegral_mono_ae hx)).trans ?_
  have hfk := measurable_freeKernel u
  have hmeas : Measurable (Function.uncurry fun x y =>
      3 * ENNReal.ofReal (Y x * Y y * (freeKernel u (x - y) - c) ^ 2) +
        ∑ l, ENNReal.ofReal (B l * (Y x * e l x ^ 2)) * ENNReal.ofReal (Y y * e l y ^ 2)) := by
    have hY1 : Measurable fun p : Plane × Plane => Y p.1 := hYm'.comp measurable_fst
    have hY2 : Measurable fun p : Plane × Plane => Y p.2 := hYm'.comp measurable_snd
    have hG : Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
      hfk.comp (measurable_fst.sub measurable_snd)
    refine Measurable.add (Measurable.const_mul (ENNReal.measurable_ofReal.comp
      ((hY1.mul hY2).mul ((hG.sub_const c).pow_const 2))) _) ?_
    refine Finset.measurable_sum _ fun l _ => ?_
    exact (ENNReal.measurable_ofReal.comp ((hY1.mul (((hem l).comp measurable_fst).pow_const
      2)).const_mul _)).mul (ENNReal.measurable_ofReal.comp
        (hY2.mul (((hem l).comp measurable_snd).pow_const 2)))
  have hmeas2 : Measurable (Function.uncurry fun x y =>
      ∑ l, ENNReal.ofReal (B l * (Y x * e l x ^ 2)) * ENNReal.ofReal (Y y * e l y ^ 2)) := by
    have hY1 : Measurable fun p : Plane × Plane => Y p.1 := hYm'.comp measurable_fst
    have hY2 : Measurable fun p : Plane × Plane => Y p.2 := hYm'.comp measurable_snd
    refine Finset.measurable_sum _ fun l _ => ?_
    exact (ENNReal.measurable_ofReal.comp ((hY1.mul (((hem l).comp measurable_fst).pow_const
      2)).const_mul _)).mul (ENNReal.measurable_ofReal.comp
        (hY2.mul (((hem l).comp measurable_snd).pow_const 2)))
  rw [lintegral_lintegral_add_right _ _ hmeas, lintegral_lintegral_add_right _ _ hmeas2,
    lintegral_lintegral_sum_mul (fun l x => ENNReal.ofReal (B l * (Y x * e l x ^ 2)))
      (fun l y => ENNReal.ofReal (Y y * e l y ^ 2))
      (fun l => ENNReal.measurable_ofReal.comp ((hYm'.mul ((hem l).pow_const 2)).const_mul _))
      (fun l => ENNReal.measurable_ofReal.comp (hYm'.mul ((hem l).pow_const 2)))]
  have h3ne : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hdbl : ∀ f : Plane → Plane → ℝ≥0∞, ∫⁻ x, ∫⁻ y, 3 * f x y = 3 * ∫⁻ x, ∫⁻ y, f x y := by
    intro f
    simp_rw [lintegral_const_mul' _ _ h3ne]
  rw [hdbl, hdbl]
  have hP : ∀ l, ∫⁻ x, ENNReal.ofReal (B l * (Y x * e l x ^ 2)) ≤
      ENNReal.ofReal (B l * (δp * τ l)) := by
    intro l
    calc ∫⁻ x, ENNReal.ofReal (B l * (Y x * e l x ^ 2))
        = ∫⁻ x, ENNReal.ofReal (B l) * ENNReal.ofReal (Y x * e l x ^ 2) :=
          lintegral_congr fun x => ENNReal.ofReal_mul (hB0 l)
      _ = ENNReal.ofReal (B l) * ∫⁻ x, ENNReal.ofReal (Y x * e l x ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B l) * ENNReal.ofReal (δp * τ l) := by
          gcongr; exact hpolen l u hu i
      _ = _ := (ENNReal.ofReal_mul (hB0 l)).symm
  have hsum : ∑ l, (∫⁻ x, ENNReal.ofReal (B l * (Y x * e l x ^ 2))) *
      ∫⁻ y, ENNReal.ofReal (Y y * e l y ^ 2) ≤ ENNReal.ofReal (ε / 3) := by
    calc ∑ l, (∫⁻ x, ENNReal.ofReal (B l * (Y x * e l x ^ 2))) *
          ∫⁻ y, ENNReal.ofReal (Y y * e l y ^ 2)
        ≤ ∑ l : Fin np, ENNReal.ofReal (B l * (δp * τ l)) * ENNReal.ofReal (δp * τ l) := by
          gcongr with l
          · exact hP l
          · exact hpolen l u hu i
      _ = ∑ l : Fin np, ENNReal.ofReal (3 * a * np * δp ^ 2) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hτl : τ l ≠ 0 := (hτ0 l).ne'
          rw [← ENNReal.ofReal_mul (mul_nonneg (hB0 l) (mul_nonneg hδp.le (hτ0 l).le))]
          congr 1
          rw [show B l = 3 * a * np / τ l ^ 2 from rfl]
          rw [show τ l = Real.log (F.s n l / u) from rfl] at hτl ⊢
          generalize Real.log (F.s n l / u) = t at hτl ⊢
          field_simp
      _ = ENNReal.ofReal (K * δp ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          simp only [K]; ring
      _ ≤ ENNReal.ofReal (ε / 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hK : 0 ≤ K := by positivity
          have h1 : δp ^ 2 ≤ δp := by nlinarith
          have h2 : δp ≤ ε / (3 * (K + 1)) := min_le_right _ _
          calc K * δp ^ 2 ≤ K * (ε / (3 * (K + 1))) := by
                gcongr; exact h1.trans h2
            _ ≤ ε / 3 := by
                rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
  calc 3 * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * (Γ x y - ΓW x y) ^ 2)) +
        (3 * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * (freeKernel u (x - y) - c) ^ 2)) +
          ∑ l, (∫⁻ x, ENNReal.ofReal (B l * (Y x * e l x ^ 2))) *
            ∫⁻ y, ENNReal.ofReal (Y y * e l y ^ 2))
      ≤ 3 * ENNReal.ofReal (ε / 9) + (3 * ENNReal.ofReal (ε / 9) + ENNReal.ofReal (ε / 3)) := by
        gcongr
        exact hbgn u hu i
    _ = ENNReal.ofReal ε := by
        have e3 : (3 : ℝ≥0∞) * ENNReal.ofReal (ε / 9) = ENNReal.ofReal (ε / 3) := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
        rw [e3, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end LTFixedRank
