import LTFixedRank.Shallow.Blocks.Window
import LTFixedRank.Shallow.AbsorbedScreen
import LTFixedRank.Shallow.Blocks.FreeVariation

/-!
# The mixed blocks `A_{ii'}` (paper, Section 5.4, `(blocks)` for `i ≠ i'`)

`blocks_mixed_of` proves the mixed half of `(blocks)` in Hilbert–Schmidt (lintegral) form from:

* `(screenout)` for the absorbed background `W` (`ShallowCells.absorbed_screen_ae`);
* the change of kernel from `W` to the true background `𝒲 = W + Z₀` (hypothesis `hbg`, the
  "small positive additions" step, requested from the `ShallowCells` owner as `bg_kernel`);
* the pole moments `∫ Y_i ℓ(u|x - X_l|)² ≤ δ T_l(u)` (hypothesis `hpole`; paper l.599,
  `μ_i M_l² / T_l = o(1)`);
* measurability and integrability of the cells (requested from the `ShallowCells` owner).

Paper argument (l.611): divide the deficit by `K(u|x-y|)`, use `(3g)` to bound
`Σ_u(x,y)/K(u|x-y|) ≤ C Σ_l [ℓ(u|x-X_l|) + ℓ(u|y-X_l|)]/T_l`, integrate, and use that the free
kernel varies by a relative `O(us + s/D)` on the pair (`abs_freeKernel_sub_le`,
`cell_radius_small`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

lemma besselK0_zero : besselK0 0 = 0 := by
  simp [besselK0, Measure.real, Real.volume_Ioi]

lemma measurable_ell : Measurable ell := by
  unfold ell; fun_prop

/-- `(3g)` at a pole: `K(u|x-X|) K(u|y-X|) ≤ C K(u|x-y|) [ℓ(u|x-X|) + ℓ(u|y-X|)]` for `x ≠ y`. -/
theorem pole_three_g : ∃ C > 0, ∀ u : ℝ, 0 < u → ∀ x y X : Plane, x ≠ y →
    besselK0 (u * ‖x - X‖) * besselK0 (u * ‖y - X‖) ≤
      C * besselK0 (u * ‖x - y‖) * (ell (u * ‖x - X‖) + ell (u * ‖y - X‖)) := by
  obtain ⟨C, hC, h3⟩ := besselK0_mul_besselK0_le
  refine ⟨C, hC, fun u hu x y X hxy => ?_⟩
  have hR : 0 ≤ C * besselK0 (u * ‖x - y‖) * (ell (u * ‖x - X‖) + ell (u * ‖y - X‖)) := by
    have := ell_pos (u * ‖x - X‖); have := ell_pos (u * ‖y - X‖)
    have := besselK0_nonneg (u * ‖x - y‖)
    positivity
  rcases eq_or_ne x X with hx | hx
  · have h0 : besselK0 (u * ‖x - X‖) = 0 := by
      rw [hx, sub_self, norm_zero, mul_zero, besselK0_zero]
    rw [h0, zero_mul]; exact hR
  rcases eq_or_ne y X with hy | hy
  · have h0 : besselK0 (u * ‖y - X‖) = 0 := by
      rw [hy, sub_self, norm_zero, mul_zero, besselK0_zero]
    rw [h0, mul_zero]; exact hR
  have hpx : 0 < ‖x - X‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hpy : 0 < ‖y - X‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hpxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have htri : ‖x - y‖ ≤ ‖x - X‖ + ‖y - X‖ := by
    have : x - y = (x - X) - (y - X) := by abel
    rw [this]; exact norm_sub_le _ _
  have hd : u * ‖x - y‖ ≤ u * ‖x - X‖ + u * ‖y - X‖ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hu.le
  exact h3 (u * ‖x - X‖) (u * ‖y - X‖) (u * ‖x - y‖) (mul_pos hu hpx) (mul_pos hu hpy)
    (mul_pos hu hpxy) hd

theorem ShallowCells.cell_nonneg (C : ShallowCells F) (n : ℕ) (i : Fin F.q) (x : Plane) :
    0 ≤ C.Y n i x := by
  rw [C.Y_eq n i]
  refine Set.indicator_nonneg (fun z _ => ?_) x
  have hV : 0 ≤ F.V' n z := by
    rw [F.V'_eq n]
    exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)
  simp only [FinalStage.U, FinalStage.U₀, FinalStage.Z, Pi.sub_apply]
  by_cases hz : z ∈ F.Ω n
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    linarith [min_le_left (F.V' n z) ((2 * F.Df n z) ^ (1 / T.γ n))]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, sub_self]

theorem ShallowCells.mem_of_Y_ne_zero (C : ShallowCells F) {n : ℕ} {i : Fin F.q} {x : Plane}
    (hx : C.Y n i x ≠ 0) : x ∈ closedBall (C.x n i) (2 * C.rad n) ∧ x ∈ F.Ω n := by
  rw [C.Y_eq n i] at hx
  exact Set.mem_of_indicator_ne_zero hx

/-- The double lintegral of a finite sum of products. -/
theorem lintegral_lintegral_sum_mul {ι : Type*} [Fintype ι] (φ ψ : ι → Plane → ℝ≥0∞)
    (hφ : ∀ k, Measurable (φ k)) (hψ : ∀ k, Measurable (ψ k)) :
    ∫⁻ x, ∫⁻ y, ∑ k, φ k x * ψ k y = ∑ k, (∫⁻ x, φ k x) * ∫⁻ y, ψ k y := by
  have hin : ∀ x, ∫⁻ y, ∑ k, φ k x * ψ k y = ∑ k, φ k x * ∫⁻ y, ψ k y := by
    intro x
    rw [lintegral_finsetSum _ (fun k _ => (hψ k).const_mul _)]
    exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hψ k)
  simp_rw [hin]
  rw [lintegral_finsetSum _ (fun k _ => (hφ k).mul_const _)]
  exact Finset.sum_congr rfl fun k _ => lintegral_mul_const _ (hφ k)

/-- The pointwise deficit bound behind the mixed blocks. -/
theorem mixed_pointwise {n : ℕ} {Γ ΓW G GD a b η : ℝ} {e₁ e₂ τ : Fin n → ℝ}
    (hGD : 0 ≤ GD) (hτ : ∀ l, 0 < τ l) (he₁ : ∀ l, 0 ≤ e₁ l) (he₂ : ∀ l, 0 ≤ e₂ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : η ≤ 1)
    (h1 : |Γ - ΓW| ≤ a * G) (h2 : |ΓW - G| ≤ b * G * ∑ l, (e₁ l + e₂ l) / τ l)
    (h3 : |G - GD| ≤ η * GD) :
    (Γ - GD) ^ 2 ≤ 3 * GD ^ 2 * ((2 * a) ^ 2 + η ^ 2) +
      ∑ l, 24 * n * b ^ 2 * GD ^ 2 / τ l ^ 2 * (e₁ l ^ 2 + e₂ l ^ 2) := by
  set S := ∑ l, (e₁ l + e₂ l) / τ l
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (add_nonneg (he₁ l) (he₂ l))
    (hτ l).le
  have hG2 : G ≤ 2 * GD := by have := (abs_le.1 h3).2; nlinarith
  have hG0 : 0 ≤ G := by have := (abs_le.1 h3).1; nlinarith
  have hbd : |Γ - GD| ≤ GD * (2 * a + η + 2 * b * S) := by
    have e : Γ - GD = (Γ - ΓW) + (ΓW - G) + (G - GD) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      |>.trans ?_
    have : a * G ≤ a * (2 * GD) := mul_le_mul_of_nonneg_left hG2 ha
    have : b * G * S ≤ b * (2 * GD) * S := by gcongr
    nlinarith
  have hsq : (Γ - GD) ^ 2 ≤ (GD * (2 * a + η + 2 * b * S)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hS2 : S ^ 2 ≤ n * ∑ l, 2 * (e₁ l ^ 2 + e₂ l ^ 2) / τ l ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    gcongr with l
    rw [div_pow, div_le_div_iff_of_pos_right (pow_pos (hτ l) 2)]
    nlinarith [sq_nonneg (e₁ l - e₂ l)]
  have h3s : (GD * (2 * a + η + 2 * b * S)) ^ 2 ≤
      3 * GD ^ 2 * ((2 * a) ^ 2 + η ^ 2) + 12 * b ^ 2 * GD ^ 2 * S ^ 2 := by
    nlinarith [sq_nonneg (2 * a - η), sq_nonneg (2 * a - 2 * b * S), sq_nonneg (η - 2 * b * S),
      sq_nonneg GD]
  have hsum : 12 * b ^ 2 * GD ^ 2 * S ^ 2 ≤
      ∑ l, 24 * n * b ^ 2 * GD ^ 2 / τ l ^ 2 * (e₁ l ^ 2 + e₂ l ^ 2) := by
    calc 12 * b ^ 2 * GD ^ 2 * S ^ 2 ≤ 12 * b ^ 2 * GD ^ 2 *
          (n * ∑ l, 2 * (e₁ l ^ 2 + e₂ l ^ 2) / τ l ^ 2) := by gcongr
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
  linarith

/-- Double lintegral of `A Y(x) Y'(y) + Σ_l (P_l(x) Y'(y) + Y(x) Q_l(y))`. -/
theorem lintegral_lintegral_three {m : ℕ} (A : ℝ) (hA : 0 ≤ A) (Y Y' : Plane → ℝ)
    (P Q : Fin m → Plane → ℝ) (hY : Measurable Y) (hY' : Measurable Y')
    (hP : ∀ l, Measurable (P l)) (hQ : ∀ l, Measurable (Q l)) (hY0 : ∀ x, 0 ≤ Y x)
    (hY'0 : ∀ x, 0 ≤ Y' x) (hP0 : ∀ l x, 0 ≤ P l x) (hQ0 : ∀ l x, 0 ≤ Q l x) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (A * Y x * Y' y + ∑ l, (P l x * Y' y + Y x * Q l y)) =
      ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (Y x)) * (∫⁻ y, ENNReal.ofReal (Y' y)) +
        ∑ l, ((∫⁻ x, ENNReal.ofReal (P l x)) * (∫⁻ y, ENNReal.ofReal (Y' y)) +
          (∫⁻ x, ENNReal.ofReal (Y x)) * ∫⁻ y, ENNReal.ofReal (Q l y)) := by
  let φ : Option (Fin m × Bool) → Plane → ℝ≥0∞ := fun k => match k with
    | none => fun x => ENNReal.ofReal (A * Y x)
    | some (l, false) => fun x => ENNReal.ofReal (P l x)
    | some (_, true) => fun x => ENNReal.ofReal (Y x)
  let ψ : Option (Fin m × Bool) → Plane → ℝ≥0∞ := fun k => match k with
    | none => fun y => ENNReal.ofReal (Y' y)
    | some (_, false) => fun y => ENNReal.ofReal (Y' y)
    | some (l, true) => fun y => ENNReal.ofReal (Q l y)
  have hφ : ∀ k, Measurable (φ k) := by
    rintro (_ | ⟨l, _ | _⟩)
    · exact ENNReal.measurable_ofReal.comp (hY.const_mul A)
    · exact ENNReal.measurable_ofReal.comp (hP l)
    · exact ENNReal.measurable_ofReal.comp hY
  have hψ : ∀ k, Measurable (ψ k) := by
    rintro (_ | ⟨l, _ | _⟩)
    · exact ENNReal.measurable_ofReal.comp hY'
    · exact ENNReal.measurable_ofReal.comp hY'
    · exact ENNReal.measurable_ofReal.comp (hQ l)
  have hpt : ∀ x y, ENNReal.ofReal (A * Y x * Y' y + ∑ l, (P l x * Y' y + Y x * Q l y)) =
      ∑ k, φ k x * ψ k y := by
    intro x y
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, φ, ψ]
    rw [ENNReal.ofReal_add (by have := hY0 x; have := hY'0 y; positivity)
      (Finset.sum_nonneg fun l _ => by
        have := hP0 l x; have := hY'0 y; have := hY0 x; have := hQ0 l y; positivity),
      ENNReal.ofReal_sum_of_nonneg (fun l _ => by
        have := hP0 l x; have := hY'0 y; have := hY0 x; have := hQ0 l y; positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hA (hY0 x))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.ofReal_add (mul_nonneg (hP0 l x) (hY'0 y)) (mul_nonneg (hY0 x) (hQ0 l y)),
      ENNReal.ofReal_mul (hP0 l x), ENNReal.ofReal_mul (hY0 x), add_comm]
  simp_rw [hpt]
  rw [lintegral_lintegral_sum_mul φ ψ hφ hψ, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, φ, ψ]
  have hAY : ∫⁻ x, ENNReal.ofReal (A * Y x) = ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (Y x) := by
    rw [show ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (Y x) =
        ∫⁻ x, ENNReal.ofReal A * ENNReal.ofReal (Y x) from
      (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hY)).symm]
    exact lintegral_congr fun x => ENNReal.ofReal_mul hA
  rw [hAY]
  congr 1
  exact Finset.sum_congr rfl fun l _ => add_comm _ _

set_option maxHeartbeats 1600000 in
/-- **`(blocks)`, mixed part**, from the screened background, the background change `hbg` and
the pole moments `hpole`. -/
theorem blocks_mixed_of (C : ShallowCells F)
    (hYm : ∀ n i, Measurable (C.Y n i))
    (hYint : ∀ n i, Integrable (C.Y n i))
    (hbg : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      ∀ᵐ p ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
        |resolventKernel (C.bg n) u p.1 p.2 - resolventKernel (F.W n) u p.1 p.2| ≤
          ε * T.γ n * freeKernel u (p.1 - p.2))
    (hpole : ∀ l, ∀ δ > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δ * Real.log (F.s n l / u))) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i i', i ≠ i' →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i' y *
          (resolventKernel (C.bg n) u x y - freeKernel u (C.x n i - C.x n i')) ^ 2) ≤
        ENNReal.ofReal ((ε * T.γ n * besselK0 (u * ‖C.x n i - C.x n i'‖)) ^ 2) := by
  intro ε hε
  obtain ⟨Cf, hCf, hfree⟩ := abs_freeKernel_sub_le
  obtain ⟨C3, hC3, h3g⟩ := pole_three_g
  obtain ⟨cs, Cs, hcs, hscr⟩ := (ShallowCells.absorbed_screen_ae F).2
  obtain ⟨cd, hcd, hdeep⟩ := F.deep
  obtain ⟨hpos, -⟩ := gamma_log_h_tendsto F
  set np := F.npole
  set b := |Cs| * C3 with hb_def
  have hb : 0 ≤ b := mul_nonneg (abs_nonneg _) hC3.le
  set ε₁ := ε / 24
  set δp := Real.pi * ε ^ 2 * cd / (288 * ((np : ℝ) ^ 2 * b ^ 2 + 1))
  have hδp : 0 < δp := by positivity
  set δw := min (min (ε / 12) 1 / (8 * Cf)) (1 / 8)
  have hδw : 0 < δw := lt_min (div_pos (lt_min (by positivity) one_pos) (by positivity))
    (by norm_num)
  have hmass : ∀ i, ∀ᶠ n in (𝔘 : Filter ℕ), ∫ x, C.Y n i x ≤ 8 * Real.pi * T.γ n := by
    intro i
    filter_upwards [(isO1_iff.1 (C.mass i)) 1 one_pos] with n hn
    have hγn := T.γ_pos n
    have h := (abs_lt.1 hn).2
    simp only [mass, Measure.restrict_univ] at h
    have h4 : (0 : ℝ) < 4 * Real.pi * T.γ n := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h4] at h
    linarith
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ 1 :=
    T.γ_lim.eventually (ge_mem_nhds one_pos)
  have hpole' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ∫⁻ x, ENNReal.ofReal (C.Y n i x * ell (u * ‖x - F.X n l‖) ^ 2) ≤
        ENNReal.ofReal (δp * Real.log (F.s n l / u)) := by
    rw [eventually_all]; exact fun l => hpole l δp hδp
  have hmass' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫ x, C.Y n i x ≤ 8 * Real.pi * T.γ n := by
    rw [eventually_all]; exact hmass
  filter_upwards [hbg ε₁ (by positivity), hscr, hdeep, hpos, hγ1, hpole', hmass',
    cell_radius_small C δw hδw] with n hbgn hscrn hdeepn hhn hγ1n hpolen hmassn hradn
  intro u hu i i' hii
  have hγn := T.γ_pos n
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
  have hτ : ∀ l, cd / T.γ n ≤ Real.log (F.s n l / u) := fun l => hdeepn l u hu
  have hτ0 : ∀ l, 0 < Real.log (F.s n l / u) := fun l =>
    lt_of_lt_of_le (by positivity) (hτ l)
  set τ : Fin np → ℝ := fun l => Real.log (F.s n l / u)
  set D := ‖C.x n i - C.x n i'‖
  set r := C.rad n
  have hr0 : 0 < r := by rw [show r = C.rad n from rfl, (C.rad_eq.choose_spec.2 n)];
                         exact Real.exp_pos _
  have hur : u * r ≤ δw := hradn.1 u hu
  have hrD : r ≤ δw * D := hradn.2 i i' hii
  have hD : 0 < D := by
    by_contra h
    have : δw * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδw.le (not_lt.1 h)
    linarith
  have hδw1 : δw ≤ 1 / 8 := min_le_right _ _
  have hδw2 : δw ≤ min (ε / 12) 1 / (8 * Cf) := min_le_left _ _
  set η := Cf * (2 * u * (2 * r) + 2 * (2 * r) / D)
  have hη0 : 0 ≤ η := by positivity
  have hηle : η ≤ min (ε / 12) 1 := by
    have h1 : 2 * u * (2 * r) + 2 * (2 * r) / D ≤ 8 * δw := by
      have : 2 * (2 * r) / D ≤ 4 * δw := by rw [div_le_iff₀ hD]; linarith
      nlinarith
    calc η ≤ Cf * (8 * δw) := mul_le_mul_of_nonneg_left h1 hCf.le
      _ ≤ Cf * (8 * (min (ε / 12) 1 / (8 * Cf))) := by gcongr
      _ = min (ε / 12) 1 := by field_simp
  have hη1 : η ≤ 1 := hηle.trans (min_le_right _ _)
  have hηε : η ≤ ε / 12 := hηle.trans (min_le_left _ _)
  set GD := freeKernel u (C.x n i - C.x n i')
  have hGD : 0 ≤ GD := freeKernel_nonneg _ _
  set e : Fin np → Plane → ℝ := fun l x => ell (u * ‖x - F.X n l‖)
  have he0 : ∀ l x, 0 ≤ e l x := fun l x => (ell_pos _).le
  have hem : ∀ l, Measurable (e l) := fun l =>
    measurable_ell.comp (by fun_prop)
  set A := 3 * GD ^ 2 * ((2 * (ε₁ * T.γ n)) ^ 2 + η ^ 2)
  set B : Fin np → ℝ := fun l => 24 * np * b ^ 2 * GD ^ 2 / τ l ^ 2
  have hB0 : ∀ l, 0 ≤ B l := fun l => by positivity
  have hA0 : 0 ≤ A := by positivity
  set Y := C.Y n i
  set Y' := C.Y n i'
  have hY0 := C.cell_nonneg n i
  have hY'0 := C.cell_nonneg n i'
  -- pointwise bound
  have hpt : ∀ᵐ x, ∀ᵐ y, ENNReal.ofReal (Y x * Y' y *
      (resolventKernel (C.bg n) u x y - GD) ^ 2) ≤
      ENNReal.ofReal (A * Y x * Y' y +
        ∑ l, ((B l * Y x * e l x ^ 2) * Y' y + Y x * (B l * Y' y * e l y ^ 2))) := by
    have hcomb := Measure.ae_ae_of_ae_prod (hbgn u hu |>.and (hscrn u hu))
    filter_upwards [hcomb] with x hx
    filter_upwards [hx] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hYx : Y x = 0
    · rw [hYx]; simp only [zero_mul, mul_zero, zero_add]
      exact Finset.sum_nonneg fun l _ => by
        have := hB0 l; have := hY'0 y; positivity
    by_cases hYy : Y' y = 0
    · rw [hYy]; simp only [zero_mul, mul_zero, add_zero]
      refine add_nonneg (by positivity) (Finset.sum_nonneg fun l _ => ?_)
      simp
    obtain ⟨hxB, hxΩ⟩ := C.mem_of_Y_ne_zero hYx
    obtain ⟨hyB, hyΩ⟩ := C.mem_of_Y_ne_zero hYy
    have hxy : x ≠ y := by
      intro h
      exact Set.disjoint_left.1 (C.disjoint n hii) hxB (h ▸ hyB)
    obtain ⟨hbgxy, hscxy⟩ := hy
    have h1 := hbgxy hxΩ hyΩ
    obtain ⟨-, -, hlow, hup⟩ := hscxy hxΩ hyΩ
    set Kd := besselK0 (u * ‖x - y‖)
    set Gxy := freeKernel u (x - y)
    have hGxy : Gxy = (2 * Real.pi)⁻¹ * Kd := rfl
    set S := ∑ l, (e l x + e l y) / τ l
    have hsum0 : 0 ≤ poleSum u (F.X n) τ x y := by
      rw [poleSum]
      exact Finset.sum_nonneg fun l _ =>
        div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)) (hτ0 l).le
    have hsumle : poleSum u (F.X n) τ x y ≤ C3 * Kd * S := by
      rw [poleSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (h3g u hu0 x y (F.X n l) hxy) (hτ0 l).le
    have h2 : |resolventKernel (F.W n) u x y - Gxy| ≤ b * Gxy * S := by
      have hlow' : 0 ≤ Kd - 2 * Real.pi * resolventKernel (F.W n) u x y :=
        le_trans (mul_nonneg hcs.le hsum0) hlow
      have : resolventKernel (F.W n) u x y - Gxy =
          -((2 * Real.pi)⁻¹ * (Kd - 2 * Real.pi * resolventKernel (F.W n) u x y)) := by
        rw [hGxy]; field_simp; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
      have hup' : Kd - 2 * Real.pi * resolventKernel (F.W n) u x y ≤ |Cs| * (C3 * Kd * S) :=
        hup.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cs) hsum0).trans
          (mul_le_mul_of_nonneg_left hsumle (abs_nonneg _)))
      calc (2 * Real.pi)⁻¹ * (Kd - 2 * Real.pi * resolventKernel (F.W n) u x y)
          ≤ (2 * Real.pi)⁻¹ * (|Cs| * (C3 * Kd * S)) := by gcongr
        _ = b * Gxy * S := by rw [hGxy, hb_def]; ring
    have h3 : |Gxy - GD| ≤ η * GD := by
      have := hfree u (2 * r) hu0 (by positivity) (by nlinarith) (C.x n i) (C.x n i') x y
        (by nlinarith) hD (by rw [← dist_eq_norm]; exact hxB) (by rw [← dist_eq_norm]; exact hyB)
      simpa [η, mul_assoc] using this
    have key := mixed_pointwise (n := np) (e₁ := fun l => e l x) (e₂ := fun l => e l y)
      (τ := τ) hGD hτ0 (fun l => he0 l x) (fun l => he0 l y) (by positivity) hb hη1 h1 h2 h3
    have hYY : 0 ≤ Y x * Y' y := mul_nonneg (hY0 x) (hY'0 y)
    calc Y x * Y' y * (resolventKernel (C.bg n) u x y - GD) ^ 2
        ≤ Y x * Y' y * (A + ∑ l, B l * (e l x ^ 2 + e l y ^ 2)) :=
          mul_le_mul_of_nonneg_left key hYY
      _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun l _ => by ring
  refine (lintegral_mono_ae (hpt.mono fun x hx => lintegral_mono_ae hx)).trans ?_
  rw [lintegral_lintegral_three A hA0 Y Y' (fun l x => B l * Y x * e l x ^ 2)
    (fun l y => B l * Y' y * e l y ^ 2) (hYm n i) (hYm n i')
    (fun l => ((hYm n i).const_mul _).mul ((hem l).pow_const 2))
    (fun l => ((hYm n i').const_mul _).mul ((hem l).pow_const 2)) hY0 hY'0
    (fun l x => by have := hB0 l; have := hY0 x; positivity)
    (fun l y => by have := hB0 l; have := hY'0 y; positivity)]
  -- masses and pole moments
  have hμ : ∀ k, ∫⁻ x, ENNReal.ofReal (C.Y n k x) ≤ ENNReal.ofReal (8 * Real.pi * T.γ n) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hYint n k)
      (Eventually.of_forall (C.cell_nonneg n k))]
    exact ENNReal.ofReal_le_ofReal (hmassn k)
  have hP : ∀ k l, ∫⁻ x, ENNReal.ofReal (B l * C.Y n k x * e l x ^ 2) ≤
      ENNReal.ofReal (B l * (δp * τ l)) := by
    intro k l
    calc ∫⁻ x, ENNReal.ofReal (B l * C.Y n k x * e l x ^ 2)
        = ∫⁻ x, ENNReal.ofReal (B l) * ENNReal.ofReal (C.Y n k x * e l x ^ 2) :=
          lintegral_congr fun x => by rw [mul_assoc, ENNReal.ofReal_mul (hB0 l)]
      _ = ENNReal.ofReal (B l) * ∫⁻ x, ENNReal.ofReal (C.Y n k x * e l x ^ 2) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((hYm n k).mul ((hem l).pow_const 2)))
      _ ≤ ENNReal.ofReal (B l) * ENNReal.ofReal (δp * τ l) := by
          gcongr; exact hpolen l u hu k
      _ = _ := (ENNReal.ofReal_mul (hB0 l)).symm
  set M := 8 * Real.pi * T.γ n
  have hM : 0 ≤ M := by positivity
  calc ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (Y x)) * (∫⁻ y, ENNReal.ofReal (Y' y)) +
        ∑ l, ((∫⁻ x, ENNReal.ofReal (B l * Y x * e l x ^ 2)) * (∫⁻ y, ENNReal.ofReal (Y' y)) +
          (∫⁻ x, ENNReal.ofReal (Y x)) * ∫⁻ y, ENNReal.ofReal (B l * Y' y * e l y ^ 2))
      ≤ ENNReal.ofReal A * ENNReal.ofReal M * ENNReal.ofReal M +
        ∑ l, (ENNReal.ofReal (B l * (δp * τ l)) * ENNReal.ofReal M +
          ENNReal.ofReal M * ENNReal.ofReal (B l * (δp * τ l))) := by
        gcongr
        · exact hμ i
        · exact hμ i'
        · exact hP i _
        · exact hμ i'
        · exact hμ i
        · exact hP i' _
    _ = ENNReal.ofReal (A * M * M + ∑ l, (B l * (δp * τ l) * M + M * (B l * (δp * τ l)))) := by
        have hBl : ∀ l, 0 ≤ B l * (δp * τ l) := fun l =>
          mul_nonneg (hB0 l) (mul_nonneg hδp.le (hτ0 l).le)
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun l _ => by
            have := hBl l; positivity),
          ENNReal.ofReal_sum_of_nonneg (fun l _ => by have := hBl l; positivity),
          ENNReal.ofReal_mul (mul_nonneg hA0 hM), ENNReal.ofReal_mul hA0]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ENNReal.ofReal_add (mul_nonneg (hBl l) hM) (mul_nonneg hM (hBl l)),
          ENNReal.ofReal_mul (hBl l), ENNReal.ofReal_mul hM]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        -- the real inequality
        have hKD : besselK0 (u * D) = 2 * Real.pi * GD := by
          have : GD = (2 * Real.pi)⁻¹ * besselK0 (u * D) := rfl
          rw [this]; field_simp
        rw [hKD]
        have hterm : ∀ l, B l * (δp * τ l) * M + M * (B l * (δp * τ l)) ≤
            2 * M * 24 * np * b ^ 2 * GD ^ 2 * δp * (T.γ n / cd) := by
          intro l
          have hτl := hτ0 l
          have h1τ : 1 / τ l ≤ T.γ n / cd := by
            rw [div_le_div_iff₀ hτl hcd]
            have := hτ l
            rw [div_le_iff₀ hγn] at this
            linarith
          have : B l * (δp * τ l) = 24 * np * b ^ 2 * GD ^ 2 * δp * (1 / τ l) := by
            rw [show B l = 24 * np * b ^ 2 * GD ^ 2 / τ l ^ 2 from rfl]
            generalize τ l = t at hτl ⊢
            field_simp
          rw [this]
          have hK0 : 0 ≤ 24 * (np : ℝ) * b ^ 2 * GD ^ 2 * δp := by positivity
          have hX := mul_le_mul_of_nonneg_left h1τ hK0
          have hM2 : 0 ≤ 2 * M := by positivity
          calc 24 * np * b ^ 2 * GD ^ 2 * δp * (1 / τ l) * M +
                M * (24 * np * b ^ 2 * GD ^ 2 * δp * (1 / τ l))
              = 2 * M * (24 * np * b ^ 2 * GD ^ 2 * δp * (1 / τ l)) := by ring
            _ ≤ 2 * M * (24 * np * b ^ 2 * GD ^ 2 * δp * (T.γ n / cd)) :=
                mul_le_mul_of_nonneg_left hX hM2
            _ = _ := by ring
        have hsum : ∑ l, (B l * (δp * τ l) * M + M * (B l * (δp * τ l))) ≤
            np * (2 * M * 24 * np * b ^ 2 * GD ^ 2 * δp * (T.γ n / cd)) := by
          refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine le_trans (add_le_add_right hsum _) ?_
        -- collect: everything is `GD² γ²` times a small constant
        have hε₁ : (2 * (ε₁ * T.γ n)) ^ 2 ≤ ε ^ 2 / 144 := by
          have h1 : ε₁ * T.γ n ≤ ε / 24 := by
            calc ε₁ * T.γ n ≤ ε₁ * 1 := by gcongr
              _ = ε / 24 := by ring
          have h0 : 0 ≤ ε₁ * T.γ n := by positivity
          calc (2 * (ε₁ * T.γ n)) ^ 2 = 4 * ((ε₁ * T.γ n) * (ε₁ * T.γ n)) := by ring
            _ ≤ 4 * ((ε / 24) * (ε / 24)) := by gcongr
            _ = ε ^ 2 / 144 := by ring
        have hη2 : η ^ 2 ≤ ε ^ 2 / 144 := by
          calc η ^ 2 = η * η := by ring
            _ ≤ (ε / 12) * (ε / 12) := mul_le_mul hηε hηε hη0 (by positivity)
            _ = ε ^ 2 / 144 := by ring
        have hA : A ≤ GD ^ 2 * (ε ^ 2 / 24) := by
          have hAeq : A = 3 * GD ^ 2 * ((2 * (ε₁ * T.γ n)) ^ 2 + η ^ 2) := rfl
          rw [hAeq]
          calc 3 * GD ^ 2 * ((2 * (ε₁ * T.γ n)) ^ 2 + η ^ 2)
              ≤ 3 * GD ^ 2 * (ε ^ 2 / 144 + ε ^ 2 / 144) := by gcongr
            _ = GD ^ 2 * (ε ^ 2 / 24) := by ring
        have hMM : M * M = 64 * Real.pi ^ 2 * T.γ n ^ 2 := by
          rw [show M = 8 * Real.pi * T.γ n from rfl]; ring
        have hAMM : A * M * M ≤ GD ^ 2 * T.γ n ^ 2 * (8 * Real.pi ^ 2 * ε ^ 2 / 3) := by
          rw [mul_assoc, hMM]
          calc A * (64 * Real.pi ^ 2 * T.γ n ^ 2)
              ≤ GD ^ 2 * (ε ^ 2 / 24) * (64 * Real.pi ^ 2 * T.γ n ^ 2) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
            _ = _ := by ring
        have hδpb : (np : ℝ) ^ 2 * b ^ 2 * δp ≤ Real.pi * ε ^ 2 * cd / 288 := by
          rw [show δp = Real.pi * ε ^ 2 * cd / (288 * ((np : ℝ) ^ 2 * b ^ 2 + 1)) from rfl]
          set w := (np : ℝ) ^ 2 * b ^ 2
          have hw : 0 ≤ w := by positivity
          have h0 : 0 ≤ Real.pi * ε ^ 2 * cd / 288 := by positivity
          have : w * (Real.pi * ε ^ 2 * cd / (288 * (w + 1))) =
              (Real.pi * ε ^ 2 * cd / 288) * (w / (w + 1)) := by
            field_simp
          rw [this]
          have : w / (w + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          calc (Real.pi * ε ^ 2 * cd / 288) * (w / (w + 1))
              ≤ (Real.pi * ε ^ 2 * cd / 288) * 1 := mul_le_mul_of_nonneg_left this h0
            _ = _ := by ring
        have hrest : np * (2 * M * 24 * np * b ^ 2 * GD ^ 2 * δp * (T.γ n / cd)) ≤
            GD ^ 2 * T.γ n ^ 2 * (4 * Real.pi ^ 2 * ε ^ 2 / 3) := by
          have : np * (2 * M * 24 * np * b ^ 2 * GD ^ 2 * δp * (T.γ n / cd)) =
              (384 * Real.pi / cd) * GD ^ 2 * T.γ n ^ 2 * ((np : ℝ) ^ 2 * b ^ 2 * δp) := by
            rw [show M = 8 * Real.pi * T.γ n from rfl]
            field_simp
            ring
          rw [this]
          have h0 : 0 ≤ (384 * Real.pi / cd) * GD ^ 2 * T.γ n ^ 2 := by positivity
          calc (384 * Real.pi / cd) * GD ^ 2 * T.γ n ^ 2 * ((np : ℝ) ^ 2 * b ^ 2 * δp)
              ≤ (384 * Real.pi / cd) * GD ^ 2 * T.γ n ^ 2 * (Real.pi * ε ^ 2 * cd / 288) :=
                mul_le_mul_of_nonneg_left hδpb h0
            _ = _ := by field_simp; ring
        have : (ε * T.γ n * (2 * Real.pi * GD)) ^ 2 =
            GD ^ 2 * T.γ n ^ 2 * (8 * Real.pi ^ 2 * ε ^ 2 / 3) +
              GD ^ 2 * T.γ n ^ 2 * (4 * Real.pi ^ 2 * ε ^ 2 / 3) := by ring
        rw [this]
        exact add_le_add hAMM hrest

end LTFixedRank
