import LTFixedRank.Shallow.Blocks.FreeGram

/-!
# Exterior and free interior parts of the whole-plane resolvent estimate (paper, §5.4, l.599–603)

The paper's estimate `‖u (R_u - R_u^0) √Y_i‖ = o(√μ_i)` on the whole plane splits into

* the exterior part, from `(screenout)`: `‖u 𝟙_Ω (R_u^W - R_u^0) √Y_i‖_HS ≤ C √μ_i Σ_l M_l/T_l`
  (`exterior_hs`, in lintegral form: `∬ 𝟙_Ω(x) u² (Γ^W - G_u)(x,y)² Y_i(y) = o(γ)`);
* the free interior part `‖u 𝟙_{Ωᶜ} R_u^0 √Y_i‖_HS = o(√γ)` (`free_interior_hs`), since the cut
  lies in discs of radius `A` with `uA → 0` (`FinalComponents.window_small`);
* the interior part for `R_u^W` from the local Dirichlet gap (not in this file).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

lemma integral_besselK0_sq {u : ℝ} (hu : 0 < u) (X : Plane) :
    Integrable (fun x : Plane => besselK0 (u * ‖x - X‖) ^ 2) ∧
      ∫ x, besselK0 (u * ‖x - X‖) ^ 2 = Real.pi / u ^ 2 := by
  obtain ⟨hint, hval⟩ := integral_freeKernel_sq hu X
  have heq : (fun x : Plane => besselK0 (u * ‖x - X‖) ^ 2) =
      fun x => (2 * Real.pi) ^ 2 * freeKernel u (x - X) ^ 2 := by
    funext x
    simp only [freeKernel]
    field_simp
  rw [heq]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **Exterior part** in Hilbert–Schmidt form: `∬ 𝟙_Ω(x) u² (Γ^W - G_u)² Y_i(y) = o(γ)`. -/
theorem exterior_hs (C : ShallowCells F)
    (hpole : ∀ l, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δ * Real.log (F.s n l / u))) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F.Ω n).indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
        (resolventKernel (F.W n) u x y - freeKernel u (x - y)) ^ 2 * C.Y n i y) ≤
        ENNReal.ofReal (ε * T.γ n) := by
  intro ε hε
  obtain ⟨cs, Cs, hcs, hscr⟩ := (ShallowCells.absorbed_screen_ae F).2
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  set np := F.npole
  set a := (|Cs| / (2 * Real.pi)) ^ 2 * np * Real.pi * 144
  have ha : 0 ≤ a := by positivity
  set δp := ε * cd / (np * a + 1)
  have hδp : 0 < δp := by positivity
  have hpole' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δp * Real.log (F.s n l / u)) := by
    rw [eventually_all]; exact fun l => hpole l δp hδp
  filter_upwards [hscr, hdeep, hpos, hpole'] with n hscrn hdeepn hhn hpolen
  intro u hu i
  have hγn := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have hτ0 : ∀ l, 0 < Real.log (F.s n l / u) := fun l =>
    lt_of_lt_of_le (by positivity) (hdeepn l u hu)
  set τ : Fin np → ℝ := fun l => Real.log (F.s n l / u)
  set Y := C.Y n i
  have hY0 := C.cell_nonneg n i
  have hYm := C.Y_meas n i
  set b : Fin np → Plane → ℝ := fun l x => besselK0 (u * ‖x - F.X n l‖)
  have hb0 : ∀ l x, 0 ≤ b l x := fun l x => besselK0_nonneg _
  have hbm : ∀ l, Measurable (b l) := fun l => measurable_besselK0.comp (by fun_prop)
  set B : Fin np → ℝ := fun l => (|Cs| / (2 * Real.pi)) ^ 2 * np / τ l ^ 2
  have hB0 : ∀ l, 0 ≤ B l := fun l => by positivity
  set oneΩ := (F.Ω n).indicator (fun _ : Plane => (1 : ℝ))
  -- pointwise bound
  have hpt : ∀ᵐ x, ∀ᵐ y, ENNReal.ofReal (oneΩ x * u ^ 2 *
      (resolventKernel (F.W n) u x y - freeKernel u (x - y)) ^ 2 * Y y) ≤
      ∑ l, ENNReal.ofReal (B l * (u ^ 2 * b l x ^ 2)) * ENNReal.ofReal (Y y * b l y ^ 2) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hscrn u hu)] with x hx
    filter_upwards [hx] with y hy
    have hterm : ∀ l, 0 ≤ B l * (u ^ 2 * b l x ^ 2) * (Y y * b l y ^ 2) := fun l => by
      have := hB0 l; have := hY0 y; positivity
    have hR : ∑ l, ENNReal.ofReal (B l * (u ^ 2 * b l x ^ 2)) * ENNReal.ofReal (Y y * b l y ^ 2) =
        ENNReal.ofReal (∑ l, B l * (u ^ 2 * b l x ^ 2) * (Y y * b l y ^ 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun l _ => hterm l]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (ENNReal.ofReal_mul (by have := hB0 l; positivity)).symm
    rw [hR]
    · refine ENNReal.ofReal_le_ofReal ?_
      by_cases hxΩ : x ∈ F.Ω n
      swap
      · simp only [oneΩ, Set.indicator_of_notMem hxΩ, zero_mul]
        exact Finset.sum_nonneg fun l _ => hterm l
      by_cases hYy : Y y = 0
      · rw [hYy]; simp
      obtain ⟨-, hyΩ⟩ := C.mem_of_Y_ne_zero hYy
      obtain ⟨-, -, hlow, hup⟩ := hy hxΩ hyΩ
      have hsum0 : 0 ≤ poleSum u (F.X n) τ x y := by
        rw [poleSum]
        exact Finset.sum_nonneg fun l _ =>
          div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)) (hτ0 l).le
      set Kd := besselK0 (u * ‖x - y‖)
      set ΓW := resolventKernel (F.W n) u x y
      have hGxy : freeKernel u (x - y) = (2 * Real.pi)⁻¹ * Kd := rfl
      have hlow' : 0 ≤ Kd - 2 * Real.pi * ΓW := le_trans (mul_nonneg hcs.le hsum0) hlow
      have hab : |ΓW - freeKernel u (x - y)| ≤ |Cs| / (2 * Real.pi) * ∑ l, b l x * b l y / τ l := by
        have : ΓW - freeKernel u (x - y) = -((2 * Real.pi)⁻¹ * (Kd - 2 * Real.pi * ΓW)) := by
          rw [hGxy]; field_simp; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
        have hup' : Kd - 2 * Real.pi * ΓW ≤ |Cs| * poleSum u (F.X n) τ x y :=
          hup.trans (mul_le_mul_of_nonneg_right (le_abs_self Cs) hsum0)
        calc (2 * Real.pi)⁻¹ * (Kd - 2 * Real.pi * ΓW)
            ≤ (2 * Real.pi)⁻¹ * (|Cs| * poleSum u (F.X n) τ x y) := by gcongr
          _ = _ := by rw [poleSum]; ring
      have hsq : (ΓW - freeKernel u (x - y)) ^ 2 ≤
          (|Cs| / (2 * Real.pi)) ^ 2 * (np * ∑ l, (b l x * b l y / τ l) ^ 2) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => b l x * b l y / τ l)
        rwa [Finset.card_univ, Fintype.card_fin] at this
      simp only [oneΩ, Set.indicator_of_mem hxΩ, one_mul]
      have hu2Y : 0 ≤ u ^ 2 * Y y := by have := hY0 y; positivity
      calc u ^ 2 * (ΓW - freeKernel u (x - y)) ^ 2 * Y y
          = (ΓW - freeKernel u (x - y)) ^ 2 * (u ^ 2 * Y y) := by ring
        _ ≤ (|Cs| / (2 * Real.pi)) ^ 2 * (np * ∑ l, (b l x * b l y / τ l) ^ 2) * (u ^ 2 * Y y) :=
            mul_le_mul_of_nonneg_right hsq hu2Y
        _ = ∑ l, B l * (u ^ 2 * b l x ^ 2) * (Y y * b l y ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [show B l = (|Cs| / (2 * Real.pi)) ^ 2 * np / τ l ^ 2 from rfl]
            have hτl : τ l ≠ 0 := (hτ0 l).ne'
            generalize τ l = t at hτl ⊢
            field_simp
  refine (lintegral_mono_ae (hpt.mono fun x hx => lintegral_mono_ae hx)).trans ?_
  rw [lintegral_lintegral_sum_mul (fun l x => ENNReal.ofReal (B l * (u ^ 2 * b l x ^ 2)))
    (fun l y => ENNReal.ofReal (Y y * b l y ^ 2))
    (fun l => (((hbm l).pow_const 2).const_mul _ |>.const_mul _).ennreal_ofReal)
    (fun l => (hYm.mul ((hbm l).pow_const 2)).ennreal_ofReal)]
  -- the two factors
  have hX : ∀ l, ∫⁻ x, ENNReal.ofReal (B l * (u ^ 2 * b l x ^ 2)) =
      ENNReal.ofReal (B l * Real.pi) := by
    intro l
    obtain ⟨hint, hval⟩ := integral_besselK0_sq hu0 (F.X n l)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint.const_mul _).const_mul _)
      (Eventually.of_forall fun x => by have := hB0 l; positivity),
      integral_const_mul, integral_const_mul, hval]
    congr 1; field_simp
  have hYb : ∀ l, ∫⁻ y, ENNReal.ofReal (Y y * b l y ^ 2) ≤
      ENNReal.ofReal (144 * (δp * τ l)) := by
    intro l
    calc ∫⁻ y, ENNReal.ofReal (Y y * b l y ^ 2)
        ≤ ∫⁻ y, ENNReal.ofReal 144 * ENNReal.ofReal (Y y * ell (u * ‖y - F.X n l‖) ^ 2) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h12 := besselK0_le_twelve_ell (u * ‖y - F.X n l‖) (by positivity)
          have hb := hb0 l y
          have : b l y ^ 2 ≤ 144 * ell (u * ‖y - F.X n l‖) ^ 2 := by
            calc b l y ^ 2 ≤ (12 * ell (u * ‖y - F.X n l‖)) ^ 2 := pow_le_pow_left₀ hb h12 2
              _ = _ := by ring
          nlinarith [hY0 y]
      _ = ENNReal.ofReal 144 * ∫⁻ y, ENNReal.ofReal (Y y * ell (u * ‖y - F.X n l‖) ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 144 * ENNReal.ofReal (δp * τ l) := by
          gcongr; exact hpolen l u hu i
      _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
  calc ∑ l, (∫⁻ x, ENNReal.ofReal (B l * (u ^ 2 * b l x ^ 2))) *
        ∫⁻ y, ENNReal.ofReal (Y y * b l y ^ 2)
      ≤ ∑ l : Fin np, ENNReal.ofReal (B l * Real.pi) * ENNReal.ofReal (144 * (δp * τ l)) := by
        gcongr with l
        · exact (hX l).le
        · exact hYb l
    _ = ∑ l : Fin np, ENNReal.ofReal (a * δp / τ l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← ENNReal.ofReal_mul (by have := hB0 l; positivity)]
        congr 1
        rw [show B l = (|Cs| / (2 * Real.pi)) ^ 2 * np / τ l ^ 2 from rfl,
          show a = (|Cs| / (2 * Real.pi)) ^ 2 * np * Real.pi * 144 from rfl]
        have hτl : τ l ≠ 0 := (hτ0 l).ne'
        generalize τ l = t at hτl ⊢
        field_simp
    _ ≤ ∑ _l : Fin np, ENNReal.ofReal (a * δp * (T.γ n / cd)) := by
        refine Finset.sum_le_sum fun l _ => ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 / τ l ≤ T.γ n / cd := by
          rw [div_le_div_iff₀ (hτ0 l) hcd]
          have := hdeepn l u hu
          rw [div_le_iff₀ hγn] at this
          linarith
        rw [div_eq_mul_one_div (a * δp)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ENNReal.ofReal (np * (a * δp * (T.γ n / cd))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (ε * T.γ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show δp = ε * cd / (np * a + 1) from rfl]
        have h1 : (np : ℝ) * a ≤ np * a + 1 := by linarith
        have : (np : ℝ) * (a * (ε * cd / (np * a + 1)) * (T.γ n / cd)) =
            ε * T.γ n * ((np * a) / (np * a + 1)) := by
          field_simp
        rw [this]
        have : (np : ℝ) * a / (np * a + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have h0 : 0 ≤ ε * T.γ n := by positivity
        nlinarith

lemma sq_one_add_logPlus_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 * (1 + max 0 (Real.log (1 / t))) ^ 2 ≤ 9 * t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hlog : max 0 (Real.log (1 / t)) ≤ 2 / Real.sqrt t := by
    refine max_le (by positivity) ?_
    have h1 : Real.log (1 / Real.sqrt t) ≤ 1 / Real.sqrt t - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (1 / t) = 2 * Real.log (1 / Real.sqrt t) := by
      have : (1 : ℝ) / t = (1 / Real.sqrt t) ^ 2 := by
        rw [div_pow, Real.sq_sqrt ht.le, one_pow]
      rw [this, Real.log_pow]; push_cast; ring
    rw [h2]
    have : 1 / Real.sqrt t - 1 ≤ 1 / Real.sqrt t := by linarith
    calc 2 * Real.log (1 / Real.sqrt t) ≤ 2 * (1 / Real.sqrt t) := by linarith
      _ = 2 / Real.sqrt t := by ring
  have hA : 1 + max 0 (Real.log (1 / t)) ≤ 3 / Real.sqrt t := by
    have : 1 ≤ 1 / Real.sqrt t := by rw [le_div_iff₀ hs]; linarith
    calc 1 + max 0 (Real.log (1 / t)) ≤ 1 / Real.sqrt t + 2 / Real.sqrt t := by linarith
      _ = 3 / Real.sqrt t := by ring
  have h0 : 0 ≤ 1 + max 0 (Real.log (1 / t)) := by positivity
  calc t ^ 2 * (1 + max 0 (Real.log (1 / t))) ^ 2 ≤ t ^ 2 * (3 / Real.sqrt t) ^ 2 := by gcongr
    _ = 9 * t := by
        rw [div_pow, Real.sq_sqrt ht.le]; field_simp; norm_num

set_option maxHeartbeats 800000 in
/-- **Free interior part**: `∬ 𝟙_{Ωᶜ}(x) u² G_u(x-y)² Y_i(y) = o(γ)`, since the cut lies in the
component discs `B(X_C, A_C)` and `u A_C ≤ e^{-κ log s_C} ≤ e^{-κ c'/γ}`. -/
theorem free_interior_hs (C : ShallowCells F) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
        freeKernel u (x - y) ^ 2 * C.Y n i y) ≤ ENNReal.ofReal (ε * T.γ n) := by
  intro ε hε
  obtain ⟨CB, hCB, hball⟩ := integral_ball_freeKernel_sq_le
  set Fc := F.components
  obtain ⟨κ, hκ, hwin⟩ := Fc.window_small
  obtain ⟨c', hc', hdepth⟩ := Fc.depth
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  set nc := Fc.nc
  set K := 8 * Real.pi * (nc * (CB * 4 * 9))
  -- `2 e^{-κ c'/γ} → 0` faster than any multiple
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), K * (2 * Real.exp (-(κ * c' / T.γ n))) ≤ ε ∧
      2 * Real.exp (-(κ * c' / T.γ n)) ≤ 1 := by
    have hlim : Tendsto (fun n => 2 * Real.exp (-(κ * c' / T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
      have hinv : Tendsto (fun n => (T.γ n)⁻¹) (𝔘 : Filter ℕ) atTop :=
        tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.2 ⟨T.γ_lim, Eventually.of_forall fun n => T.γ_pos n⟩)
      have h1 : Tendsto (fun n => κ * c' / T.γ n) (𝔘 : Filter ℕ) atTop := by
        simp_rw [div_eq_mul_inv]
        exact hinv.const_mul_atTop (by positivity)
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
      simpa using h2
    have hK : 0 ≤ K := by positivity
    have e1 := hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / (K + 1) by positivity))
    have e2 := hlim.eventually (ge_mem_nhds one_pos)
    filter_upwards [e1, e2] with n h1 h2
    refine ⟨?_, h2⟩
    have h0 : 0 ≤ 2 * Real.exp (-(κ * c' / T.γ n)) := by positivity
    calc K * (2 * Real.exp (-(κ * c' / T.γ n))) ≤ K * (ε / (K + 1)) := by gcongr
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  filter_upwards [hwin, hpos, hsmall, C.eventually_mass_le, hdepth] with n hwn hhn hsn hmn hdn
  intro u hu i
  have hγn := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  set Y := C.Y n i
  have hY0 := C.cell_nonneg n i
  have hYm := C.Y_meas n i
  set e := 2 * Real.exp (-(κ * c' / T.γ n))
  -- each disc: `u (2A) ≤ e ≤ 1`
  have ht : ∀ c, u * (2 * Fc.A n c) ≤ e := by
    intro c
    have h1 := hwn c u hu
    have h2 : Real.exp (-(κ * Real.log (Fc.sC n c))) ≤ Real.exp (-(κ * c' / T.γ n)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := hdn c
      rw [div_le_iff₀ hγn]
      nlinarith
    calc u * (2 * Fc.A n c) = 2 * (u * Fc.A n c) := by ring
      _ ≤ 2 * Real.exp (-(κ * c' / T.γ n)) := by linarith
  -- inner integral over the cut
  have hin : ∀ y, ∫⁻ x, ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
      freeKernel u (x - y) ^ 2) ≤ ENNReal.ofReal (nc * (CB * 9) * e) := by
    intro y
    have hpt : ∀ x, ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
        freeKernel u (x - y) ^ 2) ≤ ∑ c, (ball (Fc.centre n c) (2 * Fc.A n c)).indicator
          (fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2)) x := by
      intro x
      by_cases hx : x ∈ (F.Ω n)ᶜ
      · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (Fc.cut_sub n hx)
        have hxb : x ∈ ball (Fc.centre n c) (2 * Fc.A n c) := by
          rw [mem_ball]; rw [mem_closedBall] at hc
          have := Fc.A_pos n c; linarith
        rw [Set.indicator_of_mem hx, one_mul]
        refine le_trans ?_ (Finset.single_le_sum (f := fun c => (ball (Fc.centre n c)
          (2 * Fc.A n c)).indicator (fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2)) x)
          (fun _ _ => by positivity) (Finset.mem_univ c))
        simp [Set.indicator_of_mem hxb]
      · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul, ENNReal.ofReal_zero]; positivity
    refine (lintegral_mono hpt).trans ?_
    have hGy : Measurable fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2) :=
      ((((measurable_freeKernel u).comp (measurable_id.sub_const y)).pow_const 2).const_mul
        _).ennreal_ofReal
    have hmc : ∀ c, Measurable fun x => (ball (Fc.centre n c) (2 * Fc.A n c)).indicator
        (fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2)) x := fun c =>
      hGy.indicator measurableSet_ball
    rw [lintegral_finsetSum _ fun c _ => hmc c]
    have hbd : ∀ c, ∫⁻ x, (ball (Fc.centre n c) (2 * Fc.A n c)).indicator
        (fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2)) x ≤
        ENNReal.ofReal (CB * 9 * e) := by
      intro c
      have hA := Fc.A_pos n c
      obtain ⟨hint, hle⟩ := hball u (2 * Fc.A n c) hu0 (by positivity) (Fc.centre n c) y
      rw [lintegral_indicator measurableSet_ball,
        ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (Eventually.of_forall fun x => by positivity), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      set R := 2 * Fc.A n c
      have htR : u * R ≤ e := ht c
      have he1 : e ≤ 1 := hsn.2
      have h9 := sq_one_add_logPlus_le (t := u * R) (by positivity) (htR.trans he1)
      calc u ^ 2 * ∫ x in ball (Fc.centre n c) R, freeKernel u (x - y) ^ 2
          ≤ u ^ 2 * (CB * (R * (1 + max 0 (Real.log (1 / (u * R))))) ^ 2) := by gcongr
        _ = CB * ((u * R) ^ 2 * (1 + max 0 (Real.log (1 / (u * R)))) ^ 2) := by ring
        _ ≤ CB * (9 * (u * R)) := by gcongr
        _ ≤ CB * (9 * e) := by gcongr
        _ = CB * 9 * e := by ring
    calc ∑ c, ∫⁻ x, (ball (Fc.centre n c) (2 * Fc.A n c)).indicator
          (fun x => ENNReal.ofReal (u ^ 2 * freeKernel u (x - y) ^ 2)) x
        ≤ ∑ _c : Fin nc, ENNReal.ofReal (CB * 9 * e) := Finset.sum_le_sum fun c _ => hbd c
      _ = ENNReal.ofReal (nc * (CB * 9) * e) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  -- swap and integrate against `Y`
  have hjoint : AEMeasurable (Function.uncurry fun x y =>
      ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
        freeKernel u (x - y) ^ 2 * Y y)) (volume.prod volume) := by
    have hG : Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
      (measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)
    have hI : Measurable fun p : Plane × Plane =>
        (F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) p.1 :=
      (measurable_const.indicator (F.Ω_meas n).compl).comp measurable_fst
    exact (((hI.mul_const _).mul (hG.pow_const 2)).mul (hYm.comp measurable_snd)).ennreal_ofReal
      |>.aemeasurable
  rw [lintegral_lintegral_swap hjoint]
  have hpt2 : ∀ y, ∫⁻ x, ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
      freeKernel u (x - y) ^ 2 * Y y) ≤ ENNReal.ofReal (Y y) * ENNReal.ofReal (nc * (CB * 9) * e) := by
    intro y
    have : ∀ x, ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
        freeKernel u (x - y) ^ 2 * Y y) = ENNReal.ofReal (Y y) *
          ENNReal.ofReal ((F.Ω n)ᶜ.indicator (fun _ => (1 : ℝ)) x * u ^ 2 *
            freeKernel u (x - y) ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_mul (hY0 y)]; congr 1; ring
    simp_rw [this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hin y
  refine (lintegral_mono hpt2).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (C.Y_int n i) (Eventually.of_forall hY0),
    ← ENNReal.ofReal_mul (integral_nonneg hY0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμ := hmn i
  have he0 : 0 ≤ e := by positivity
  have hK : K * e ≤ ε := hsn.1
  calc (∫ x, Y x) * (nc * (CB * 9) * e) ≤ (8 * Real.pi * T.γ n) * (nc * (CB * 9) * e) := by
        gcongr
    _ = T.γ n * (K * e) / 4 := by simp only [K]; ring
    _ ≤ T.γ n * ε / 4 := by gcongr
    _ ≤ ε * T.γ n := by nlinarith

end LTFixedRank
