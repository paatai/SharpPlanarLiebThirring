import LTFixedRank.Cut.NextExterior.Defs
import LTFixedRank.Spectral.BSKernel
import LTFixedRank.Spectral.BSBackground

/-!
# Free counts of the next group

Paper, Section 2.2, first paragraph. At a `GroupStage` with group start `a`, for every `i` in a
group `[a, b]` whose momenta lie in the window `|log(k_i/k_a)| ≤ C/γ`, the Birman–Schwinger
operator of the exterior potential `U = V 𝟙_Ω` at `u = k_i` has its `(i - a + 1)`-st eigenvalue
at least `1 - o(1)` (`free_counts`).

Proof. With `W = V 𝟙_{Ωᶜ}`:
1. background inertia at `u = k_i`: `V = W + U` has `i` min–max values `≥ u²` and `W` has `a - 1`
   values `> u²`, so `√U R_u^W √U` has an eigenvalue `≥ 1` with index `≥ i - a + 1`
   (`exists_eig_bsBg_ge_one`);
2. Weyl and antitonicity: `eig (B_U(u)) (i - a + 1) ≥ 1 - ‖B_U(u) - √U R_u^W √U‖`;
3. `(screenout)`: `0 ≤ G_u - Γ_u^W ≤ (C/2π) Σ_l b_l ⊗ b_l / τ_l` on `Ω × Ω`, so the difference is a
   Hilbert–Schmidt operator of norm at most `Σ_l (C/2πτ_l) ∫ U b_l²` (`norm_bsMul_sub_bsBg_le`);
4. Hölder: `∫ U b_l² ≤ ‖U‖_p ‖K₀(u|·|)‖²_{2Q} ≤ C/γ` by `exterior_price`, `L_j ≥ L_1 ≥ c/γ` and the
   window, while `γ τ_l ≥ γ log(s_l/k_a) → ∞` by `deep`.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace FreeCounts

variable {γ : ℝ} {V : Plane → ℝ} {Ω : Set Plane} {u : ℝ}

/-! ### Step 1: background inertia -/

theorem encard_Icc_one (m : ℕ) : (Set.Icc 1 m : Set ℕ).encard = (m : ℕ∞) := by
  rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  simp

/-- `V 𝟙_{Ωᶜ}` is integrable when `Ωᶜ` has finite measure. -/
theorem integrable_compl_indicator (hγ : 0 < γ) (hV : Admissible γ V) (hΩ : MeasurableSet Ω)
    (hΩc : volume Ωᶜ ≠ ⊤) : Integrable (Ωᶜ.indicator V) := by
  have : Fact (volume Ωᶜ < ⊤) := ⟨hΩc.lt_top⟩
  have hr : MemLp V (ENNReal.ofReal (1 + γ)) (volume.restrict Ωᶜ) := hV.2.2.1.restrict _
  have hi : Integrable V (volume.restrict Ωᶜ) :=
    hr.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  exact (integrable_indicator_iff hΩ.compl).2 hi

/-- The background has no eigenvalue at `-u²` when its `a`-th min–max value vanishes and its
`(a-1)`-st is at least `4u²`. -/
theorem noEigenAt_background {W : Plane → ℝ} {a : ℕ} (hu : 0 < u) (hWa : kSq W a = 0)
    (hW4 : 2 ≤ a → ENNReal.ofReal (4 * u ^ 2) ≤ kSq W (a - 1)) : NoEigenAt W u := by
  have hu2 : (0 : ℝ≥0∞) < ENNReal.ofReal (u ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  intro j hj heq
  rcases le_or_gt a j with haj | hja
  · have : kSq W j = 0 := le_antisymm (hWa ▸ kSq_antitone W haj) (zero_le)
    rw [this] at heq; exact hu2.ne heq
  · have h2 : 2 ≤ a := by omega
    have h1 := (hW4 h2).trans (kSq_antitone W (by omega : j ≤ a - 1))
    rw [heq] at h1
    have : ENNReal.ofReal (u ^ 2) < ENNReal.ofReal (4 * u ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith [sq_pos_of_pos hu])
    exact absurd h1 (not_le.2 this)

/-- From the background inertia identity: an eigenvalue `≥ 1` of `√U R_u^W √U` with index
`≥ i - a + 1`. -/
theorem exists_eig_bsBg_ge_one (hγ : 0 < γ) (hV : Admissible γ V) (hΩ : MeasurableSet Ω)
    (hΩc : volume Ωᶜ ≠ ⊤)
    (hU : Admissible γ (Ω.indicator V)) {a i : ℕ} (ha : 1 ≤ a) (hai : a ≤ i) (hu : 0 < u)
    (hui : kSq V i = ENNReal.ofReal (u ^ 2)) (hWa : kSq (Ωᶜ.indicator V) a = 0)
    (hW4 : 2 ≤ a → ENNReal.ofReal (4 * u ^ 2) ≤ kSq (Ωᶜ.indicator V) (a - 1)) :
    ∃ j', i - a + 1 ≤ j' ∧ 1 ≤ eig (bsBg (Ωᶜ.indicator V) (Ω.indicator V) u) j' := by
  set W := Ωᶜ.indicator V
  set U := Ω.indicator V
  have hWm : Measurable W := hV.1.indicator hΩ.compl
  have hW0 : ∀ x, 0 ≤ W x := fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x
  have hWp : MemLp W (ENNReal.ofReal (1 + γ)) := hV.2.2.1.indicator hΩ.compl.nullMeasurableSet
  have hgap : NoEigenAt W u := noEigenAt_background hu hWa hW4
  have hin := bs_inertia_of_integrable hγ hWp (integrable_compl_indicator hγ hV hΩ hΩc) hWm hW0
    hU hu hgap
  have hWU : W + U = V := Set.indicator_compl_add_self Ω V
  rw [hWU] at hin
  have hSV : (i : ℕ∞) ≤ {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) ≤ kSq V j}.encard := by
    rw [← encard_Icc_one i]
    refine Set.encard_le_encard fun j hj => ⟨hj.1, ?_⟩
    rw [← hui]; exact kSq_antitone V hj.2
  have hSW : {j : ℕ | 1 ≤ j ∧ ENNReal.ofReal (u ^ 2) < kSq W j}.encard ≤ ((a - 1 : ℕ) : ℕ∞) := by
    rw [← encard_Icc_one (a - 1)]
    refine Set.encard_le_encard fun j hj => ⟨hj.1, ?_⟩
    by_contra h
    have haj : a ≤ j := by omega
    have := (kSq_antitone W haj).trans_eq hWa
    exact absurd (hj.2.trans_le this) (not_lt.2 (zero_le))
  by_contra hne
  push Not at hne
  have hC : count (bsBg W U u) 1 ≤ ((i - a : ℕ) : ℕ∞) := by
    rw [count, ← encard_Icc_one (i - a)]
    refine Set.encard_le_encard fun j hj => ⟨hj.1, ?_⟩
    by_contra h
    exact absurd hj.2 (not_le.2 (hne j (by omega)))
  have := hSV.trans (hin.le.trans (add_le_add hSW hC))
  norm_cast at this
  omega

/-! ### Step 3: the screened difference is Hilbert–Schmidt -/

theorem sq_rpow_two_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `‖c φ ⊗ φ‖_{L²(ℝ² × ℝ²)} = c ‖φ‖₂²`. -/
theorem eLpNorm_prod_kernel {φ : Plane → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm (fun z : Plane × Plane => c * (φ z.1 * φ z.2)) 2 (volume.prod volume) =
      ENNReal.ofReal c * ∫⁻ x, ‖φ x‖ₑ ^ 2 := by
  have hm : Measurable fun z : Plane × Plane => c * (φ z.1 * φ z.2) :=
    measurable_const.mul ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have e : ∀ z : Plane × Plane, ‖c * (φ z.1 * φ z.2)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal c ^ 2 * (‖φ z.1‖ₑ ^ 2 * ‖φ z.2‖ₑ ^ 2) := by
    intro z
    rw [ENNReal.rpow_two, eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal hc]; ring
  simp_rw [e]
  have hφe : Measurable fun x => ‖φ x‖ₑ ^ 2 := hφ.eNorm.pow_const 2
  have hpm := lintegral_prod_mul (μ := (volume : Measure Plane)) (ν := (volume : Measure Plane))
    hφe.aemeasurable hφe.aemeasurable
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), hpm,
    show ENNReal.ofReal c ^ 2 * ((∫⁻ x, ‖φ x‖ₑ ^ 2) * ∫⁻ x, ‖φ x‖ₑ ^ 2) =
      (ENNReal.ofReal c * ∫⁻ x, ‖φ x‖ₑ ^ 2) ^ 2 by ring]
  exact sq_rpow_two_half _

/-- The weight `∫ U b_l²` of pole `l`. -/
def poleWeight (U : Plane → ℝ) (u : ℝ) (x₀ : Plane) : ℝ≥0∞ :=
  ∫⁻ x, ‖Real.sqrt (U x) * besselK0 (u * ‖x - x₀‖)‖ₑ ^ 2

/-- Under `(screenout)` on `Ω`, `B_U(u) - √U R_u^W √U` (`U = V 𝟙_Ω`, `W = V 𝟙_{Ωᶜ}`) has norm at
most `Σ_l (C/2πτ_l) ∫ U b_l²`. -/
theorem norm_bsMul_sub_bsBg_le (hγ : 0 < γ) (hV : Admissible γ V) (hΩ : MeasurableSet Ω)
    (hΩc : volume Ωᶜ ≠ ⊤) (hu : 0 < u) (hgap : NoEigenAt (Ωᶜ.indicator V) u) {m : ℕ}
    (X : Fin m → Plane) (τ : Fin m → ℝ) (hτ : ∀ l, 0 < τ l) {c C : ℝ}
    (hS : ScreenOut (resolventKernel (Ωᶜ.indicator V) u) u Ω X τ c C)
    (hI : ∀ l, poleWeight (Ω.indicator V) u (X l) ≠ ⊤) :
    ‖bsMul (Ω.indicator V) u - bsBg (Ωᶜ.indicator V) (Ω.indicator V) u‖ ≤
      (∑ l, ENNReal.ofReal (max C 0 / (2 * π * τ l)) *
        poleWeight (Ω.indicator V) u (X l)).toReal := by
  set W := Ωᶜ.indicator V
  set U := Ω.indicator V
  set Γ := resolventKernel W u
  have hWm : Measurable W := hV.1.indicator hΩ.compl
  have hW0 : ∀ x, 0 ≤ W x := fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x
  have hWp : MemLp W (ENNReal.ofReal (1 + γ)) :=
    hV.2.2.1.indicator hΩ.compl.nullMeasurableSet
  have hW1 : Integrable W := integrable_compl_indicator hγ hV hΩ hΩc
  have hUm : Measurable U := hV.1.indicator hΩ
  have hU0 : ∀ x, 0 ≤ U x := fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x
  have hUp : MemLp U (ENNReal.ofReal (1 + γ)) := hV.2.2.1.indicator hΩ.nullMeasurableSet
  obtain ⟨hΓ, -⟩ := kernelOp_resolventKernel hγ hWp hW1 hWm hW0 hu hgap
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  set φ : Fin m → Plane → ℝ := fun l x => Real.sqrt (U x) * besselK0 (u * ‖x - X l‖)
  have hφ : ∀ l, Measurable (φ l) := fun l =>
    hUm.sqrt.mul (measurable_besselK0.comp (measurable_const.mul
      (measurable_id.sub_const _).norm))
  set F : Fin m → Plane × Plane → ℝ := fun l z => C' / (2 * π * τ l) * (φ l z.1 * φ l z.2)
  set d : Plane → Plane → ℝ := fun x y =>
    Real.sqrt (U x) * (freeKernel u (x - y) - Γ x y) * Real.sqrt (U y)
  have hdm : AEStronglyMeasurable (Function.uncurry d) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : Plane × Plane => freeKernel u (z.1 - z.2))
        (volume.prod volume) :=
      ((measurable_freeKernel u).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact ((hUm.sqrt.comp measurable_fst).aestronglyMeasurable.mul
      (h1.sub hΓ.aestronglyMeasurable)).mul (hUm.sqrt.comp measurable_snd).aestronglyMeasurable
  have hpt : ∀ᵐ z ∂(volume.prod volume), ‖Function.uncurry d z‖ ≤ ‖(∑ l, F l) z‖ := by
    filter_upwards [hS] with z hz
    change ‖d z.1 z.2‖ ≤ _
    simp only [d]
    by_cases h1 : z.1 ∈ Ω
    · by_cases h2 : z.2 ∈ Ω
      · obtain ⟨-, hz2, -, hz4⟩ := hz h1 h2
        have hSig : 0 ≤ poleSum u X τ z.1 z.2 := Finset.sum_nonneg fun l _ =>
          div_nonneg (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _)) (hτ l).le
        have hpi : 0 < 2 * π := by positivity
        have hG : freeKernel u (z.1 - z.2) = besselK0 (u * ‖z.1 - z.2‖) / (2 * π) := by
          rw [freeKernel]; field_simp
        have hlo : 0 ≤ freeKernel u (z.1 - z.2) - Γ z.1 z.2 := by
          rw [hG, sub_nonneg, le_div_iff₀ hpi]; linarith
        have hhi : freeKernel u (z.1 - z.2) - Γ z.1 z.2 ≤ C' / (2 * π) * poleSum u X τ z.1 z.2 := by
          rw [hG, div_sub' hpi.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi]
          nlinarith [le_max_left C 0, mul_le_mul_of_nonneg_right (le_max_left C 0) hSig]
        have hsum : (∑ l, F l) z = Real.sqrt (U z.1) * Real.sqrt (U z.2) *
            (C' / (2 * π) * poleSum u X τ z.1 z.2) := by
          simp only [Finset.sum_apply, F, φ, poleSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
        have hs := mul_nonneg (sqrt_nonneg (U z.1)) (sqrt_nonneg (U z.2))
        rw [hsum, Real.norm_of_nonneg (by
            exact mul_nonneg (mul_nonneg (sqrt_nonneg _) hlo) (sqrt_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg hs (hlo.trans hhi))]
        calc Real.sqrt (U z.1) * (freeKernel u (z.1 - z.2) - Γ z.1 z.2) * Real.sqrt (U z.2)
            = Real.sqrt (U z.1) * Real.sqrt (U z.2) * (freeKernel u (z.1 - z.2) - Γ z.1 z.2) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hhi hs
      · have : U z.2 = 0 := Set.indicator_of_notMem h2 _
        simp [this]
    · have : U z.1 = 0 := Set.indicator_of_notMem h1 _
      simp [this]
  have heF : ∀ l, eLpNorm (F l) 2 (volume.prod volume) =
      ENNReal.ofReal (C' / (2 * π * τ l)) * poleWeight U u (X l) := fun l =>
    eLpNorm_prod_kernel (hφ l) (div_nonneg hC' (by have := hτ l; positivity))
  have hFm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
      AEStronglyMeasurable (F l) (volume.prod volume) := fun l _ =>
    (measurable_const.mul (((hφ l).comp measurable_fst).mul
      ((hφ l).comp measurable_snd))).aestronglyMeasurable
  have hd2 : eLpNorm (Function.uncurry d) 2 (volume.prod volume) ≤
      ∑ l, ENNReal.ofReal (C' / (2 * π * τ l)) * poleWeight U u (X l) :=
    (eLpNorm_mono_ae hdm hpt).trans ((eLpNorm_sum_le (by norm_num)).trans_eq
      (Finset.sum_congr rfl fun l _ => heF l))
  have hfin : ∑ l, ENNReal.ofReal (C' / (2 * π * τ l)) * poleWeight U u (X l) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun l _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hI l)
  have hdL : MemLp (Function.uncurry d) 2 (volume.prod volume) :=
    lt_of_le_of_lt hd2 hfin.lt_top
  have hdk : IsBoundedKernel volume d := isBoundedKernel_of_memLp hdL
  have hkG : IsBoundedKernel volume (bsKernel U u) := isBoundedKernel_bs hγ hUm hU0 hUp hu
  have hmd : IsBoundedKernel volume ((-1 : ℝ) • d) := isBoundedKernel_of_memLp (by
    have := hdL.const_smul (-1 : ℝ)
    exact this)
  have heq : bsBg W U u = bsMul U u + (-1 : ℝ) • kernelOp volume d := by
    rw [bsBg, bsMul, ← kernelOp_smul _ hdk, ← kernelOp_add hkG hmd]
    congr 1
    funext x y
    simp only [bsKernel, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hD : bsMul U u - bsBg W U u = kernelOp volume d := by
    rw [heq, sub_add_cancel_left]; ext1 f; simp
  rw [hD]
  refine (norm_kernelOp_le hdm (kernelBound_hilbertSchmidt hdL)).trans ?_
  rw [ENNReal.coe_toNNReal_eq_toReal]
  exact ENNReal.toReal_mono hfin hd2

/-! ### Step 4: the pole weights -/

/-- `K₀(|·|)ˢ` is integrable on `ℝ²` with `∫ K₀(|x|)ˢ dx ≤ (C s)ˢ` for `s ≥ 1`. -/
theorem integral_besselK0_norm_rpow_le :
    ∃ C > 0, ∀ s : ℝ, 1 ≤ s →
      Integrable (fun x : Plane => besselK0 ‖x‖ ^ s) ∧
        ∫ x : Plane, besselK0 ‖x‖ ^ s ≤ (C * s) ^ s := by
  obtain ⟨C, hC, h⟩ := integral_exp_mul_besselK0_rpow_le
  refine ⟨C, hC, fun s hs => ?_⟩
  obtain ⟨hint, hle⟩ := h s hs
  have hs0 : 0 ≤ s := by linarith
  have hpt : ∀ x : Plane, besselK0 ‖x‖ ^ s ≤ (exp (‖x‖ / 4) * besselK0 ‖x‖) ^ s := fun x =>
    rpow_le_rpow (besselK0_nonneg _)
      (le_mul_of_one_le_left (besselK0_nonneg _) (one_le_exp (by positivity))) hs0
  have hint' : Integrable (fun x : Plane => besselK0 ‖x‖ ^ s) :=
    hint.mono' ((measurable_besselK0.comp measurable_norm).pow_const s).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (rpow_nonneg (besselK0_nonneg _) _)]; exact hpt x)
  exact ⟨hint', (integral_mono hint' hint hpt).trans hle⟩

/-- Hölder for the pole weight: `∫ U b² ≤ ‖U‖_p ‖K₀(u|·|)‖²_{2Q}`, with the `L^{2Q}` norm of `K₀`
bounded by `B9`. -/
theorem poleWeight_le : ∃ C₀ > 0, ∀ {γ : ℝ} {V : Plane → ℝ} {Ω : Set Plane} {u : ℝ},
    0 < γ → Admissible γ V → MeasurableSet Ω → 0 < u → ∀ x₀ : Plane,
      poleWeight (Ω.indicator V) u x₀ ≤ ENNReal.ofReal (potInt γ V Ω ^ (1 / Exps.p γ) *
        ((u ^ 2)⁻¹ * (C₀ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ)) := by
  obtain ⟨C₀, hC₀, hK⟩ := integral_besselK0_norm_rpow_le
  refine ⟨C₀, hC₀, fun {γ V Ω u} hγ hV hΩ hu x₀ => ?_⟩
  set U := Ω.indicator V
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp0 : 0 < p := Exps.p_pos hγ
  have hQ0 : 0 < Q := Exps.Q_pos hγ
  have hQ1 : 1 ≤ 2 * Q := by linarith [Exps.one_lt_Q hγ]
  have hpq : p.HolderConjugate Q := Exps.holderConjugate hγ
  have hUm : Measurable U := hV.1.indicator hΩ
  have hU0 : ∀ x, 0 ≤ U x := fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x
  have hUp : MemLp U (ENNReal.ofReal (1 + γ)) := hV.2.2.1.indicator hΩ.nullMeasurableSet
  set b : Plane → ℝ := fun x => besselK0 (u * ‖x - x₀‖)
  have hbm : Measurable b :=
    measurable_besselK0.comp (measurable_const.mul (measurable_id.sub_const _).norm)
  have hb0 : ∀ x, 0 ≤ b x := fun x => besselK0_nonneg _
  have e1 : ∀ x, ‖Real.sqrt (U x) * b x‖ₑ ^ 2 = ‖U x‖ₑ * ‖b x‖ₑ ^ 2 := fun x => by
    rw [eNorm_mul, mul_pow, sq ‖Real.sqrt (U x)‖ₑ, ← eNorm_mul, Real.mul_self_sqrt (hU0 x)]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hUm.eNorm.aemeasurable
    (hbm.eNorm.pow_const 2).aemeasurable
  -- the potential factor
  have hUint := integrable_rpow_p_of_memLp hγ hU0 hUp
  have hf : ∫⁻ x, ‖U x‖ₑ ^ p = ENNReal.ofReal (potInt γ V Ω) := by
    have : ∀ x, ‖U x‖ₑ ^ p = ENNReal.ofReal (U x ^ p) := fun x => by
      rw [Real.eNorm_eq_ofReal (hU0 x), ENNReal.ofReal_rpow_of_nonneg (hU0 x) hp0.le]
    simp_rw [this]
    rw [← ofReal_integral_eq_lintegral_ofReal hUint
      (Eventually.of_forall fun x => rpow_nonneg (hU0 x) _)]
    congr 1
    have hind : (fun x => U x ^ p) = Ω.indicator (fun x => V x ^ p) := by
      funext x
      by_cases hx : x ∈ Ω
      · simp [U, hx]
      · simp [U, hx, zero_rpow hp0.ne']
    rw [hind, integral_indicator hΩ]
    rfl
  -- the kernel factor
  obtain ⟨hKi, hKle⟩ := hK (2 * Q) hQ1
  have hKu : Integrable (fun x : Plane => besselK0 (u * ‖x‖) ^ (2 * Q)) :=
    integrable_scale (f := fun r => besselK0 r ^ (2 * Q)) hu hKi
  have hg : ∫⁻ x, (‖b x‖ₑ ^ 2) ^ Q =
      ENNReal.ofReal ((u ^ 2)⁻¹ * ∫ x : Plane, besselK0 ‖x‖ ^ (2 * Q)) := by
    have e2 : ∀ z : Plane, (‖besselK0 (u * ‖z‖)‖ₑ ^ 2) ^ Q =
        ENNReal.ofReal (besselK0 (u * ‖z‖) ^ (2 * Q)) := fun z => by
      have h0 := besselK0_nonneg (u * ‖z‖)
      rw [Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hQ0.le, ← rpow_natCast, ← rpow_mul h0]
      norm_num
    have e3 : (fun x => (‖b x‖ₑ ^ 2) ^ Q) =
        fun x => (fun z : Plane => (‖besselK0 (u * ‖z‖)‖ₑ ^ 2) ^ Q) (x - x₀) := rfl
    rw [e3, lintegral_sub_right_eq_self (fun z : Plane => (‖besselK0 (u * ‖z‖)‖ₑ ^ 2) ^ Q) x₀]
    simp_rw [e2]
    rw [← ofReal_integral_eq_lintegral_ofReal hKu
      (Eventually.of_forall fun x => rpow_nonneg (besselK0_nonneg _) _)]
    congr 1
    exact integral_scale (fun r => besselK0 r ^ (2 * Q)) hu
  have hpot0 : 0 ≤ potInt γ V Ω :=
    setIntegral_nonneg hΩ fun x _ => rpow_nonneg (hV.2.1 x) _
  have hKint0 : 0 ≤ ∫ x : Plane, besselK0 ‖x‖ ^ (2 * Q) :=
    integral_nonneg fun x => rpow_nonneg (besselK0_nonneg _) _
  have hpw : poleWeight U u x₀ = ∫⁻ x, ‖U x‖ₑ * ‖b x‖ₑ ^ 2 := lintegral_congr fun x => e1 x
  rw [hpw]
  refine hH.trans ?_
  rw [hf, hg, ENNReal.ofReal_rpow_of_nonneg hpot0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (rpow_nonneg hpot0 _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hpot0 _))
  refine rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hKle (by positivity))
    (by positivity)

/-- The scalar estimate behind `∫ U b_l² ≤ C/γ`: if `∫_Ω V^p ≤ A γ k^{2γ}` and `u ≥ k e^{-C_w/γ}`,
the Hölder bound of `poleWeight_le` is at most `16 e A C₀² e^{2|C_w|} / γ`. -/
theorem holder_bound_le {γ A k u Cw C₀ I : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hA : 1 ≤ A)
    (hAγ : A * γ ≤ 1) (hk : 0 < k) (hu : 0 < u) (huk : k * exp (-(Cw / γ)) ≤ u) (hI0 : 0 ≤ I)
    (hI : I ≤ A * γ * k ^ (2 * γ)) (hC₀ : 0 < C₀) :
    I ^ (1 / Exps.p γ) * ((u ^ 2)⁻¹ * (C₀ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) ≤
      16 * exp 1 * A * C₀ ^ 2 * exp (2 * |Cw|) / γ := by
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp : p = 1 + γ := rfl
  have hQ : Q = (1 + γ) / γ := rfl
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hQ0 : 0 < Q := Exps.Q_pos hγ
  have hrQ : 1 / Q = γ / p := by rw [hQ, hp]; field_simp
  have hAγ0 : 0 < A * γ := by positivity
  -- the potential factor
  have hk2 : k ^ (2 * γ) = exp (Real.log k * (2 * γ)) := rpow_def_of_pos hk _
  have h1 : I ^ (1 / p) ≤ (A * γ) ^ (1 / p) * exp (Real.log k * (2 * γ) * (1 / p)) := by
    calc I ^ (1 / p) ≤ (A * γ * exp (Real.log k * (2 * γ))) ^ (1 / p) :=
          rpow_le_rpow hI0 (hk2 ▸ hI) (by positivity)
      _ = _ := by rw [mul_rpow hAγ0.le (exp_pos _).le, ← exp_mul]
  -- the momentum factor
  set X := C₀ * (2 * Q)
  have hX : 0 < X := by positivity
  have h2 : ((u ^ 2)⁻¹ * X ^ (2 * Q)) ^ (1 / Q) =
      exp (-(2 * Real.log u) * (1 / Q)) * X ^ 2 := by
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hX.le,
      show 2 * Q * (1 / Q) = 2 by field_simp, rpow_two,
      rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]
    push_cast; ring_nf
  have hlu : Real.log k - Cw / γ ≤ Real.log u := by
    have := Real.log_le_log (by positivity) huk
    rwa [Real.log_mul hk.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
  have hE : Real.log k * (2 * γ) * (1 / p) + -(2 * Real.log u) * (1 / Q) ≤ 2 * |Cw| := by
    rw [hrQ]
    have hγp : 0 < γ / p := by positivity
    have e : Real.log k * (2 * γ) * (1 / p) + -(2 * Real.log u) * (γ / p) =
        2 * (γ / p) * (Real.log k - Real.log u) := by ring
    rw [e]
    have h3 : 2 * (γ / p) * (Real.log k - Real.log u) ≤ 2 * (γ / p) * (Cw / γ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 2 * (γ / p) * (Cw / γ) = 2 * Cw / p := by field_simp
    have h5 : 2 * Cw / p ≤ 2 * |Cw| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self Cw, abs_nonneg Cw]
    linarith
  -- `(Aγ)^{1/p} ≤ e A γ`
  have h6 : (A * γ) ^ (1 / p) ≤ exp 1 * (A * γ) := by
    have hsplit : 1 / p = 1 + -(γ / p) := by rw [hp]; field_simp; ring
    rw [hsplit, rpow_add hAγ0, rpow_one, rpow_def_of_pos hAγ0, mul_comm]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hAγ0.le
    have hL : 1 - 1 / γ ≤ Real.log (A * γ) := by
      have := Real.one_sub_inv_le_log_of_pos hγ
      have h' : Real.log γ ≤ Real.log (A * γ) :=
        Real.log_le_log hγ (le_mul_of_one_le_left hγ.le hA)
      rw [one_div]; linarith
    have hL0 : Real.log (A * γ) ≤ 0 := Real.log_nonpos hAγ0.le hAγ
    have ht : 0 < γ / p := by positivity
    have ht1 : γ / p * (1 / γ) ≤ 1 := by
      rw [div_mul_div_comm, mul_one, div_le_one (by positivity)]; nlinarith
    nlinarith
  have h7 : X ^ 2 ≤ 16 * C₀ ^ 2 / γ ^ 2 := by
    have hQ2 : Q ≤ 2 / γ := by rw [hQ, div_le_div_iff_of_pos_right hγ]; linarith
    have : X ≤ 4 * C₀ / γ := by
      simp only [X]
      calc C₀ * (2 * Q) ≤ C₀ * (2 * (2 / γ)) := by gcongr
        _ = 4 * C₀ / γ := by ring
    calc X ^ 2 ≤ (4 * C₀ / γ) ^ 2 := pow_le_pow_left₀ hX.le this 2
      _ = _ := by ring
  rw [h2]
  calc I ^ (1 / p) * (exp (-(2 * Real.log u) * (1 / Q)) * X ^ 2)
      ≤ (A * γ) ^ (1 / p) * exp (Real.log k * (2 * γ) * (1 / p)) *
          (exp (-(2 * Real.log u) * (1 / Q)) * X ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (A * γ) ^ (1 / p) *
          exp (Real.log k * (2 * γ) * (1 / p) + -(2 * Real.log u) * (1 / Q)) * X ^ 2 := by
        rw [exp_add]; ring
    _ ≤ (exp 1 * (A * γ)) * exp (2 * |Cw|) * (16 * C₀ ^ 2 / γ ^ 2) := by
        gcongr
    _ = 16 * exp 1 * A * C₀ ^ 2 * exp (2 * |Cw|) / γ := by
        field_simp

end FreeCounts

open FreeCounts

variable {j : ℕ}

/-- Free counts of the group `[a, b]`: the momenta `k_i` of the group lie in a window
`|log(k_i/k_a)| ≤ C/γ` (no zero gap inside the group), and then the exterior potential has
`1 - o(1) ≤ eig (B_{V 𝟙_Ω}(k_i)) (i - a + 1)`. -/
theorem free_counts (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b)
    (hbj : b ≤ j)
    (hwin : ∃ Cw : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      1 - ε ≤ eig (bsMul ((S.Ω n).indicator (T.V n)) (T.k n i)) (i - S.a + 1) := by
  intro ε hε
  obtain ⟨Cw, hwin⟩ := hwin
  obtain ⟨c, C, -, hscr⟩ := S.screen
  obtain ⟨C₀, hC₀, hPW⟩ := poleWeight_le
  obtain ⟨c₁, _C₁, hc₁, _, hL1⟩ := L1_bounds
  set A := max (((j : ℝ) + 1) / c₁) 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  set B := 16 * exp 1 * A * C₀ ^ 2 * exp (2 * |Cw|)
  have hB : 0 < B := by positivity
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  set m := S.npole
  set M := (m : ℝ) * C' * B / (2 * π * ε) + 1
  have hM : 0 < M := by positivity
  have hmM : (m : ℝ) * (C' * B / (2 * π * M)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (m : ℝ) * C' * B = 2 * π * ε * ((m : ℝ) * C' * B / (2 * π * ε)) := by
      field_simp
    nlinarith [mul_pos (mul_pos two_pos pi_pos) hε]
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < min 1 (1 / A) :=
    T.γ_lim.eventually (gt_mem_nhds (lt_min one_pos (by positivity)))
  have hdeep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, M ≤ T.γ n * Real.log (S.s n l / T.k n S.a) :=
    Filter.eventually_all.2 fun l => (S.deep l).eventually_ge_atTop M
  filter_upwards [hwin, S.background Cw, hscr Cw, S.exterior_price 1 one_pos, hsmall, hdeep]
    with n hwin hbg hsc hpr hsm hdp
  intro i hi
  obtain ⟨hai, hib⟩ := Finset.mem_Icc.1 hi
  set γ := T.γ n
  set V := T.V n
  set Ω := S.Ω n
  set a := S.a
  set W := Ωᶜ.indicator V
  set U := Ω.indicator V
  have hγ : 0 < γ := T.γ_pos n
  have hγ1 : γ ≤ 1 := (hsm.trans_le (min_le_left _ _)).le
  have hAγ : A * γ ≤ 1 := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hA0] at this; linarith
  have hV : Admissible γ V := (T.opt n).admissible
  have hΩ : MeasurableSet Ω := S.Ω_meas n
  have hΩc : volume Ωᶜ ≠ ⊤ := (S.Ω_compl_bdd n).measure_lt_top.ne
  have ha1 : 1 ≤ a := S.one_le_a
  have hij : i ≤ j := hib.trans hbj
  have hpos : ∀ i', i' ≤ j → 0 < kSq V i' := fun i' h =>
    (T.opt n).top_pos.trans_le (kSq_antitone V h)
  have hfin : ∀ i', 1 ≤ i' → kSq V i' ≠ ⊤ := fun i' h => kSq_ne_top hγ hV h
  have hkpos : ∀ i', 1 ≤ i' → i' ≤ j → 0 < T.k n i' := fun i' h1 h2 =>
    Real.sqrt_pos.2 (ENNReal.toReal_pos (hpos i' h2).ne' (hfin i' h1))
  have hksq : ∀ i', 1 ≤ i' → kSq V i' = ENNReal.ofReal (T.k n i' ^ 2) := fun i' h1 => by
    change kSq V i' = ENNReal.ofReal (Real.sqrt (kSq V i').toReal ^ 2)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin i' h1)]
  set u := T.k n i
  set ka := T.k n a
  have hu : 0 < u := hkpos i (ha1.trans hai) hij
  have hka : 0 < ka := hkpos a ha1 (hai.trans hij)
  have huka : u ≤ ka := Real.sqrt_le_sqrt
    (ENNReal.toReal_mono (hfin a ha1) (kSq_antitone V hai))
  have hwi : u ∈ groupWindow γ ka Cw := hwin i hi
  have hWa : kSq W a = 0 := hbg.1
  have hW4 : 2 ≤ a → ENNReal.ofReal (4 * u ^ 2) ≤ kSq W (a - 1) := hbg.2 u hwi
  have hU : Admissible γ U := by
    refine ⟨hV.1.indicator hΩ, fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x,
      hV.2.2.1.indicator hΩ.nullMeasurableSet, fun h0 => ?_⟩
    have hVW : V =ᵐ[volume] W := by
      filter_upwards [h0] with x hx
      have := congrFun (Set.indicator_compl_add_self Ω V) x
      simp only [Pi.add_apply] at this
      have hx' : Ω.indicator V x = 0 := hx
      calc V x = Ωᶜ.indicator V x + Ω.indicator V x := this.symm
        _ = W x := by rw [hx', add_zero]
    have := (hpos a (hai.trans hij)).ne'
    rw [kSq_congr_ae hVW] at this
    exact this hWa
  -- step 1
  obtain ⟨j', hj', hge⟩ := exists_eig_bsBg_ge_one hγ hV hΩ hΩc hU ha1 hai hu
    (hksq i (ha1.trans hai)) hWa hW4
  -- step 3
  set τ : Fin m → ℝ := fun l => Real.log (S.s n l / u)
  have hτ : ∀ l, M ≤ γ * τ l := fun l => by
    refine (hdp l).trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (div_pos (S.s_pos n l) hka) (div_le_div_of_nonneg_left (S.s_pos n l).le hu huka)) hγ.le)
  have hτ0 : ∀ l, 0 < τ l := fun l => by
    have := (hM.trans_le (hτ l))
    exact pos_of_mul_pos_right this hγ.le
  have hgap : NoEigenAt W u := noEigenAt_background hu hWa hW4
  have hpot0 : 0 ≤ potInt γ V Ω := setIntegral_nonneg hΩ fun x _ => rpow_nonneg (hV.2.1 x) _
  -- `∫_Ω V^p ≤ A γ k_a^{2γ}`
  have hpotle : potInt γ V Ω ≤ A * γ * ka ^ (2 * γ) := by
    have hLj : c₁ / γ ≤ (L j γ).toReal := by
      refine (hL1 γ hγ hγ1).1.trans ?_
      have hmono : L 1 γ ≤ L j γ := by
        have : ∀ k, L 1 γ ≤ L (k + 1) γ := by
          intro k; induction k with
          | zero => exact le_rfl
          | succ k ih => exact ih.trans (by simpa using L_pred_le (k + 2) γ)
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        exact this k
      exact ENNReal.toReal_mono (L_ne_top hγ j) hmono
    have hsum : ∑ i' ∈ Finset.Icc a j, T.k n i' ^ Exps.r γ ≤ (j : ℝ) * ka ^ (2 * γ) := by
      calc ∑ i' ∈ Finset.Icc a j, T.k n i' ^ Exps.r γ
          ≤ ∑ _i' ∈ Finset.Icc a j, ka ^ (2 * γ) := Finset.sum_le_sum fun i' hi' => by
            have h1 := (Finset.mem_Icc.1 hi').1
            exact rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
              (ENNReal.toReal_mono (hfin a ha1) (kSq_antitone V h1))) (Exps.r_pos hγ).le
        _ = ((j + 1 - a : ℕ) : ℝ) * ka ^ (2 * γ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        _ ≤ (j : ℝ) * ka ^ (2 * γ) := by
            gcongr; exact_mod_cast (by omega : j + 1 - a ≤ j)
    have hr : Exps.r γ = 2 * γ := rfl
    rw [hr] at hpr
    have hkr : 0 ≤ ka ^ (2 * γ) := rpow_nonneg hka.le _
    have h1 : c₁ / γ * potInt γ V Ω ≤ ((j : ℝ) + 1) * ka ^ (2 * γ) := by
      calc c₁ / γ * potInt γ V Ω ≤ (L j γ).toReal * potInt γ V Ω :=
            mul_le_mul_of_nonneg_right hLj hpot0
        _ ≤ ∑ i' ∈ Finset.Icc a j, T.k n i' ^ (2 * γ) + 1 * ka ^ (2 * γ) := hpr
        _ ≤ (j : ℝ) * ka ^ (2 * γ) + 1 * ka ^ (2 * γ) := by rw [hr] at hsum; linarith
        _ = _ := by ring
    have h2 : potInt γ V Ω ≤ ((j : ℝ) + 1) / c₁ * γ * ka ^ (2 * γ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
      nlinarith
    calc potInt γ V Ω ≤ ((j : ℝ) + 1) / c₁ * γ * ka ^ (2 * γ) := h2
      _ ≤ A * γ * ka ^ (2 * γ) := by gcongr; exact le_max_left _ _
  have hP : potInt γ V Ω ^ (1 / Exps.p γ) *
      ((u ^ 2)⁻¹ * (C₀ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) ≤ B / γ :=
    holder_bound_le hγ hγ1 hA1 hAγ hka hu hwi.1 hpot0 hpotle hC₀
  have hI : ∀ l, poleWeight U u (S.X n l) ≠ ⊤ := fun l =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hPW hγ hV hΩ hu (S.X n l))
  have hD := norm_bsMul_sub_bsBg_le hγ hV hΩ hΩc hu hgap (S.X n) τ hτ0 (hsc u hwi) hI
  have hDε : ‖bsMul U u - bsBg W U u‖ ≤ ε := by
    refine hD.trans (ENNReal.toReal_le_of_le_ofReal hε.le ?_)
    have hterm : ∀ l, ENNReal.ofReal (C' / (2 * π * τ l)) * poleWeight U u (S.X n l) ≤
        ENNReal.ofReal (C' * B / (2 * π * M)) := fun l => by
      refine (mul_le_mul' le_rfl (hPW hγ hV hΩ hu (S.X n l))).trans ?_
      rw [← ENNReal.ofReal_mul (by have := hτ0 l; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hτl := hτ0 l
      calc C' / (2 * π * τ l) * (potInt γ V Ω ^ (1 / Exps.p γ) *
            ((u ^ 2)⁻¹ * (C₀ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ))
          ≤ C' / (2 * π * τ l) * (B / γ) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
        _ = C' * B / (2 * π * (γ * τ l)) := by field_simp
        _ ≤ C' * B / (2 * π * M) := by
            gcongr
            exact hτ l
    calc ∑ l, ENNReal.ofReal (C' / (2 * π * τ l)) * poleWeight U u (S.X n l)
        ≤ ∑ _l : Fin m, ENNReal.ofReal (C' * B / (2 * π * M)) := Finset.sum_le_sum fun l _ => hterm l
      _ = ENNReal.ofReal ((m : ℝ) * (C' * B / (2 * π * M))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hmM
  -- step 2
  have hW := abs_eig_add_sub_le (bsBg W U u) (bsMul U u - bsBg W U u) j'
  rw [add_sub_cancel] at hW
  have hanti := eig_antitone (bsMul_isPositive hγ hU hu) (by omega : 1 ≤ i - a + 1) hj'
  have := (abs_le.1 hW).1
  linarith

end LTFixedRank
