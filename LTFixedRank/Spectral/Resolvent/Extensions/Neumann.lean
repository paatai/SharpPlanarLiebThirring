import LTFixedRank.Spectral.Resolvent.Extensions.ThreePoint

/-!
# The kernel Neumann series for a small positive addition on a set

Abstract form of the paper's "small positive additions" (§5): let `T ≥ 0` be bounded,
integrable and supported in `Ω`, `d_T = ∫ T + M / u²`, and let `Γ, Γ'` be bounded kernels with
`Γ' = Γ + Γ T Γ'` a.e., `|Γ| ≤ C G_u` on `Ω²` and `‖kernelOp Γ‖ ≤ C / u²`. If `C C₃ d_T ≤ 1/2`
and `C M / u² ≤ 1/2`, then on `Ω²`, `|Γ' - Γ| ≤ 2 C² C₃ d_T G_u`, and `Γ' ≥ Γ` when `Γ ≥ 0`
(`neumann_restrict`). Proof: the Neumann series of the kernels restricted to `Ω²` converges
pointwise by the three-point bound; its difference with the restriction of `Γ'` solves the
homogeneous equation, whose operator has norm at most `C M / u² < 1`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

local notation "μ₂" => Measure.prod (volume : Measure Plane) (volume : Measure Plane)

/-! ### A.e. bookkeeping on the product -/

lemma ae_ne_diag : ∀ᵐ p ∂μ₂, p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : Plane × Plane | p.1 = p.2} := measurableSet_diagonal
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.prod_apply hm]
  simp only [Set.preimage_setOf_eq]
  have : ∀ x : Plane, (volume : Measure Plane) {y | x = y} = 0 := fun x => by
    rw [show {y : Plane | x = y} = {x} by ext; simp [eq_comm]]
    exact measure_singleton x
  simp only [this, lintegral_zero]

lemma ae_ae_swap_of_ae_prod {P : Plane × Plane → Prop} (h : ∀ᵐ p ∂μ₂, P p) :
    ∀ᵐ y, ∀ᵐ z, P (z, y) := by
  have h' : ∀ᵐ p ∂μ₂, P p.swap :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae h
  exact Measure.ae_ae_of_ae_prod h'

lemma ae_prod_of_ae_ae {Q₁ Q₂ : Plane → Prop} (h1 : ∀ᵐ x, Q₁ x) (h2 : ∀ᵐ y, Q₂ y) :
    ∀ᵐ p ∂μ₂, Q₁ p.1 ∧ Q₂ p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with p h1 h2
  exact ⟨h1, h2⟩

theorem KernelBound.mono_ae {k k' : Plane → Plane → ℝ} {C : NNReal}
    (hC : KernelBound volume k C) (h : ∀ᵐ p ∂μ₂, |k' p.1 p.2| ≤ |k p.1 p.2|) :
    KernelBound volume k' C := by
  intro f g hf hg
  refine le_trans (lintegral_mono_ae ?_) (hC f g hf hg)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  gcongr
  simpa [Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hy

/-! ### The one-step domination -/

variable {u M : ℝ} {T : Plane → ℝ} {k₁ k₂ : Plane → Plane → ℝ}

/-- If `|k₁| ≤ a G` and `|k₂| ≤ b G` a.e., then a.e.
`∫ |k₁(x,z)| T(z) |k₂(z,y)| dz ≤ a b C₃ d_T G(x - y)`. -/
theorem lintegral_comp_dom {C₃ : ℝ}
    (h3 : ∀ x y : Plane, x ≠ y →
      ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (T z) *
          ENNReal.ofReal (freeKernel u (z - y)) ≤
        ENNReal.ofReal (C₃ * ((∫ z, T z) + M / u ^ 2) * freeKernel u (x - y)))
    (hT0 : ∀ z, 0 ≤ T z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ᵐ p ∂μ₂, |k₁ p.1 p.2| ≤ a * freeKernel u (p.1 - p.2))
    (h₂ : ∀ᵐ p ∂μ₂, |k₂ p.1 p.2| ≤ b * freeKernel u (p.1 - p.2)) :
    ∀ᵐ p ∂μ₂, ∫⁻ z, ‖k₁ p.1 z‖ₑ * ‖T z‖ₑ * ‖k₂ z p.2‖ₑ ≤
      ENNReal.ofReal (a * b * (C₃ * ((∫ z, T z) + M / u ^ 2)) * freeKernel u (p.1 - p.2)) := by
  filter_upwards [ae_prod_of_ae_ae (Measure.ae_ae_of_ae_prod h₁) (ae_ae_swap_of_ae_prod h₂),
    ae_ne_diag] with p hp hne
  obtain ⟨hx, hy⟩ := hp
  calc ∫⁻ z, ‖k₁ p.1 z‖ₑ * ‖T z‖ₑ * ‖k₂ z p.2‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (a * b) * (ENNReal.ofReal (freeKernel u (p.1 - z)) *
          ENNReal.ofReal (T z) * ENNReal.ofReal (freeKernel u (z - p.2))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx, hy] with z hz1 hz2
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          abs_of_nonneg (hT0 z), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hT0 z)),
          ← ENNReal.ofReal_mul (freeKernel_nonneg _ _),
          ← ENNReal.ofReal_mul (mul_nonneg (freeKernel_nonneg _ _) (hT0 z)),
          ← ENNReal.ofReal_mul (mul_nonneg ha hb)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hG1 := freeKernel_nonneg u (p.1 - z)
        have hG2 := freeKernel_nonneg u (z - p.2)
        calc |k₁ p.1 z| * T z * |k₂ z p.2|
            ≤ (a * freeKernel u (p.1 - z)) * T z * (b * freeKernel u (z - p.2)) := by
              have := hT0 z
              gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (a * b) * ∫⁻ z, ENNReal.ofReal (freeKernel u (p.1 - z)) *
          ENNReal.ofReal (T z) * ENNReal.ofReal (freeKernel u (z - p.2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (a * b) *
          ENNReal.ofReal (C₃ * ((∫ z, T z) + M / u ^ 2) * freeKernel u (p.1 - p.2)) := by
        gcongr; exact h3 _ _ hne
    _ = _ := by rw [← ENNReal.ofReal_mul (mul_nonneg ha hb)]; ring_nf

/-! ### Kernels: scaling, differences, restriction -/

theorem kernelBound_const_mul {k : Plane → Plane → ℝ} {C : NNReal} (hC : KernelBound volume k C)
    {c : ℝ} (hc : 0 ≤ c) : KernelBound volume (fun x y => c * k x y) (Real.toNNReal c * C) := by
  intro f g hf hg
  have e : ∀ x y, g x * ‖c * k x y‖ₑ * f y = ENNReal.ofReal c * (g x * ‖k x y‖ₑ * f y) := by
    intro x y
    rw [enorm_mul, Real.enorm_eq_ofReal hc]; ring
  simp_rw [e]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal c * (g x * ‖k x y‖ₑ * f y)
      = ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c * (C * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr; exact hC f g hf hg
    _ = _ := by rw [ENNReal.ofReal]; push_cast; ring

theorem IsBoundedKernel.sub {k k' : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    (hk' : IsBoundedKernel volume k') : IsBoundedKernel volume (fun x y => k x y - k' x y) := by
  have hneg : IsBoundedKernel volume ((-1 : ℝ) • k') := by
    obtain ⟨C, hC⟩ := hk'.exists_bound
    refine ⟨hk'.aestronglyMeasurable.const_smul (-1 : ℝ), C, hC.mono fun x y => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_one, one_mul]
  have := hk.add hneg
  convert this using 1
  funext x y
  simp [sub_eq_add_neg]

/-- The restriction `1_Ω(x) k(x,y) 1_Ω(y)`. -/
def restrictKernel (Ω : Set Plane) (k : Plane → Plane → ℝ) (x y : Plane) : ℝ :=
  Ω.indicator (fun _ => (1 : ℝ)) x * k x y * Ω.indicator (fun _ => (1 : ℝ)) y

variable {Ω : Set Plane} {k : Plane → Plane → ℝ}

lemma restrictKernel_of_mem {x y : Plane} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    restrictKernel Ω k x y = k x y := by
  simp [restrictKernel, hx, hy]

lemma restrictKernel_of_not_mem {x y : Plane} (h : ¬(x ∈ Ω ∧ y ∈ Ω)) :
    restrictKernel Ω k x y = 0 := by
  by_cases hx : x ∈ Ω
  · have hy : y ∉ Ω := fun hy => h ⟨hx, hy⟩
    simp [restrictKernel, hy]
  · simp [restrictKernel, hx]

lemma abs_restrictKernel_le (x y : Plane) : |restrictKernel Ω k x y| ≤ |k x y| := by
  by_cases h : x ∈ Ω ∧ y ∈ Ω
  · rw [restrictKernel_of_mem h.1 h.2]
  · rw [restrictKernel_of_not_mem h, abs_zero]; exact abs_nonneg _

lemma abs_indicator_one_le (x : Plane) : |Ω.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ Ω <;> simp [hx]

theorem IsBoundedKernel.restrict (hΩ : MeasurableSet Ω) (hk : IsBoundedKernel volume k) :
    IsBoundedKernel volume (restrictKernel Ω k) := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  have hi : Measurable (Ω.indicator fun _ : Plane => (1 : ℝ)) := measurable_const.indicator hΩ
  refine ⟨((hi.comp measurable_fst).aestronglyMeasurable.mul hk.aestronglyMeasurable).mul
    (hi.comp measurable_snd).aestronglyMeasurable, C, hC.mono fun x y => abs_restrictKernel_le x y⟩

theorem kernelOp_restrict (hΩ : MeasurableSet Ω) (hk : IsBoundedKernel volume k) :
    kernelOp volume (restrictKernel Ω k) =
      mulL2 _ (measurable_const.indicator hΩ) abs_indicator_one_le ∘L kernelOp volume k ∘L
        mulL2 _ (measurable_const.indicator hΩ) abs_indicator_one_le := by
  set P := mulL2 _ (measurable_const.indicator hΩ) (abs_indicator_one_le (Ω := Ω))
  refine kernelOp_eq_of_ae_eq _ fun f => ?_
  have hPf := coeFn_mulL2 (measurable_const.indicator hΩ) (abs_indicator_one_le (Ω := Ω)) f
  filter_upwards [coeFn_mulL2 (measurable_const.indicator hΩ) (abs_indicator_one_le (Ω := Ω))
    (kernelOp volume k (P f)), kernelOp_ae_eq hk (P f)] with x h1 h2
  change (P (kernelOp volume k (P f)) : Plane → ℝ) x = _
  rw [h1, h2, kernelApply_congr hPf]
  simp only [kernelApply, restrictKernel]
  rw [← integral_const_mul]
  congr 1; funext y; ring

theorem norm_kernelOp_restrict_le (hΩ : MeasurableSet Ω) (hk : IsBoundedKernel volume k) :
    ‖kernelOp volume (restrictKernel Ω k)‖ ≤ ‖kernelOp volume k‖ := by
  rw [kernelOp_restrict hΩ hk]
  set P := mulL2 _ (measurable_const.indicator hΩ) (abs_indicator_one_le (Ω := Ω))
  have hP : ‖P‖ ≤ 1 := norm_mulL2_le _ _ zero_le_one
  calc ‖P ∘L kernelOp volume k ∘L P‖ ≤ ‖P‖ * (‖kernelOp volume k‖ * ‖P‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 * (‖kernelOp volume k‖ * 1) := by gcongr
    _ = _ := by ring

/-! ### The Neumann terms -/

/-- `K₀ = k`, `K_{n+1} = k T K_n`. -/
def neumannTerm (k : Plane → Plane → ℝ) (T : Plane → ℝ) : ℕ → Plane → Plane → ℝ
  | 0 => k
  | n + 1 => compKernel k T (neumannTerm k T n)

section Main

variable {C C₃ : ℝ} {Γ Γ' : Plane → Plane → ℝ}

/-- **The kernel Neumann series on `Ω²`.** -/
theorem neumann_restrict (hC : 0 < C) (hC₃ : 0 ≤ C₃) (hu : 0 < u) (hΩ : MeasurableSet Ω)
    (hTm : Measurable T) (hT0 : ∀ z, 0 ≤ T z) (hTΩ : ∀ z, z ∉ Ω → T z = 0)
    (hTM : ∀ z, T z ≤ M)
    (h3 : ∀ x y : Plane, x ≠ y →
      ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (T z) *
          ENNReal.ofReal (freeKernel u (z - y)) ≤
        ENNReal.ofReal (C₃ * ((∫ z, T z) + M / u ^ 2) * freeKernel u (x - y)))
    (hΓ : IsBoundedKernel volume Γ) (hΓ' : IsBoundedKernel volume Γ')
    (hdom : ∀ᵐ p ∂μ₂, p.1 ∈ Ω → p.2 ∈ Ω → |Γ p.1 p.2| ≤ C * freeKernel u (p.1 - p.2))
    (hR : ‖kernelOp volume Γ‖ ≤ C / u ^ 2)
    (hid : ∀ᵐ p ∂μ₂, Γ' p.1 p.2 = Γ p.1 p.2 + compKernel Γ T Γ' p.1 p.2)
    (hq : C * (C₃ * ((∫ z, T z) + M / u ^ 2)) ≤ 1 / 2) (hsmall : C / u ^ 2 * M ≤ 1 / 2) :
    (∀ᵐ p ∂μ₂, p.1 ∈ Ω → p.2 ∈ Ω → |Γ' p.1 p.2 - Γ p.1 p.2| ≤
        2 * C ^ 2 * C₃ * ((∫ z, T z) + M / u ^ 2) * freeKernel u (p.1 - p.2)) ∧
      ((∀ᵐ p ∂μ₂, p.1 ∈ Ω → p.2 ∈ Ω → 0 ≤ Γ p.1 p.2) →
        ∀ᵐ p ∂μ₂, p.1 ∈ Ω → p.2 ∈ Ω → Γ p.1 p.2 ≤ Γ' p.1 p.2) := by
  set d := (∫ z, T z) + M / u ^ 2
  set q := C * (C₃ * d)
  have hM : 0 ≤ M := (hT0 0).trans (hTM 0)
  have hd : 0 ≤ d := add_nonneg (integral_nonneg hT0) (by positivity)
  have hq0 : 0 ≤ q := by positivity
  have hTb : ∀ z, |T z| ≤ M := fun z => by rw [abs_of_nonneg (hT0 z)]; exact hTM z
  set Γr := restrictKernel Ω Γ
  set Γr' := restrictKernel Ω Γ'
  have hΓr := hΓ.restrict hΩ
  have hΓr' := hΓ'.restrict hΩ
  have hdomr : ∀ᵐ p ∂μ₂, |Γr p.1 p.2| ≤ C * freeKernel u (p.1 - p.2) := by
    filter_upwards [hdom] with p hp
    simp only [Γr]
    by_cases h : p.1 ∈ Ω ∧ p.2 ∈ Ω
    · rw [restrictKernel_of_mem h.1 h.2]; exact hp h.1 h.2
    · rw [restrictKernel_of_not_mem h, abs_zero]
      exact mul_nonneg hC.le (freeKernel_nonneg _ _)
  -- the restricted identity
  have hcompr : ∀ x y, x ∈ Ω → y ∈ Ω → compKernel Γr T Γr' x y = compKernel Γ T Γ' x y := by
    intro x y hx hy
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Ω
    · simp only [Γr, Γr']
      rw [restrictKernel_of_mem hx hz, restrictKernel_of_mem hz hy]
    · simp [hTΩ z hz]
  have hcomp0 : ∀ x y, ¬(x ∈ Ω ∧ y ∈ Ω) → compKernel Γr T Γr' x y = 0 := by
    intro x y h
    have e : (fun z => Γr x z * T z * Γr' z y) = fun _ => (0 : ℝ) := by
      funext z
      by_cases hx : x ∈ Ω
      · have hy : y ∉ Ω := fun hy => h ⟨hx, hy⟩
        simp only [Γr']
        rw [restrictKernel_of_not_mem (fun h' => hy h'.2), mul_zero]
      · simp only [Γr]
        rw [restrictKernel_of_not_mem (fun h' => hx h'.1), zero_mul, zero_mul]
    simp only [compKernel]
    rw [e, integral_zero]
  have hidr : ∀ᵐ p ∂μ₂, Γr' p.1 p.2 = Γr p.1 p.2 + compKernel Γr T Γr' p.1 p.2 := by
    filter_upwards [hid] with p hp
    by_cases h : p.1 ∈ Ω ∧ p.2 ∈ Ω
    · simp only [Γr, Γr']
      rw [restrictKernel_of_mem h.1 h.2, restrictKernel_of_mem h.1 h.2, hcompr _ _ h.1 h.2]
      exact hp
    · rw [hcomp0 _ _ h]
      simp only [Γr, Γr']
      rw [restrictKernel_of_not_mem h, restrictKernel_of_not_mem h, add_zero]
  -- the Neumann terms
  set K := neumannTerm Γr T
  have hK0 : K 0 = Γr := rfl
  have hKs : ∀ n, K (n + 1) = compKernel Γr T (K n) := fun n => rfl
  have hKb : ∀ n, IsBoundedKernel volume (K n) := by
    intro n
    induction n with
    | zero => exact hΓr
    | succ n ih => rw [hKs]; exact hΓr.comp ih hTm hTb
  have hKdom : ∀ n, ∀ᵐ p ∂μ₂, |K n p.1 p.2| ≤ C * q ^ n * freeKernel u (p.1 - p.2) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hdomr] with p hp
      simp only [pow_zero, mul_one]
      exact hp
    | succ n ih =>
      filter_upwards [lintegral_comp_dom h3 hT0 hC.le (by positivity) hdomr ih] with p hp
      have h1 := (enorm_compKernel_le (k₁ := Γr) (T := T) (k₂ := K n) p.1 p.2).trans hp
      rw [hKs]
      rw [Real.enorm_eq_ofReal_abs] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by
        have := freeKernel_nonneg u (p.1 - p.2); positivity)).1 h1
      calc |compKernel Γr T (K n) p.1 p.2| ≤ _ := h2
        _ = C * q ^ (n + 1) * freeKernel u (p.1 - p.2) := by simp only [q]; ring
  have hall := ae_all_iff.2 hKdom
  -- summability and the sum
  have hgeom : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one hq0 (by linarith)
  have hsumm : ∀ p : Plane × Plane, (∀ n, |K n p.1 p.2| ≤ C * q ^ n * freeKernel u (p.1 - p.2)) →
      Summable fun n => K n p.1 p.2 := by
    intro p hp
    refine Summable.of_norm_bounded (g := fun n => C * freeKernel u (p.1 - p.2) * q ^ n)
      (hgeom.summable.mul_left _) fun n => ?_
    rw [Real.norm_eq_abs]
    calc |K n p.1 p.2| ≤ C * q ^ n * freeKernel u (p.1 - p.2) := hp n
      _ = _ := by ring
  set S : Plane → Plane → ℝ := fun x y => ∑' n, K n x y
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hSbound : ∀ᵐ p ∂μ₂, |S p.1 p.2| ≤ 2 * C * freeKernel u (p.1 - p.2) := by
    filter_upwards [hall] with p hp
    have hG := freeKernel_nonneg u (p.1 - p.2)
    have := tsum_of_norm_bounded (f := fun n => K n p.1 p.2)
      (hgeom.mul_left (C * freeKernel u (p.1 - p.2))) (fun n => by
        rw [Real.norm_eq_abs]
        calc |K n p.1 p.2| ≤ C * q ^ n * freeKernel u (p.1 - p.2) := hp n
          _ = _ := by ring)
    rw [Real.norm_eq_abs] at this
    calc |S p.1 p.2| ≤ C * freeKernel u (p.1 - p.2) * (1 - q)⁻¹ := this
      _ ≤ C * freeKernel u (p.1 - p.2) * 2 := by gcongr
      _ = _ := by ring
  have hSdiff : ∀ᵐ p ∂μ₂, S p.1 p.2 - Γr p.1 p.2 = ∑' n, K (n + 1) p.1 p.2 ∧
      |S p.1 p.2 - Γr p.1 p.2| ≤ 2 * C * q * freeKernel u (p.1 - p.2) := by
    filter_upwards [hall] with p hp
    have hs := hsumm p hp
    have e : S p.1 p.2 - Γr p.1 p.2 = ∑' n, K (n + 1) p.1 p.2 := by
      simp only [S]
      rw [hs.tsum_eq_zero_add, hK0]; ring
    refine ⟨e, ?_⟩
    have hG := freeKernel_nonneg u (p.1 - p.2)
    have := tsum_of_norm_bounded (f := fun n => K (n + 1) p.1 p.2)
      ((hgeom.mul_left (C * q * freeKernel u (p.1 - p.2)))) (fun n => by
        rw [Real.norm_eq_abs]
        calc |K (n + 1) p.1 p.2| ≤ C * q ^ (n + 1) * freeKernel u (p.1 - p.2) := hp (n + 1)
          _ = _ := by ring)
    rw [Real.norm_eq_abs] at this
    rw [e]
    calc |∑' n, K (n + 1) p.1 p.2| ≤ C * q * freeKernel u (p.1 - p.2) * (1 - q)⁻¹ := this
      _ ≤ C * q * freeKernel u (p.1 - p.2) * 2 := by gcongr
      _ = _ := by ring
  -- `S` is a bounded kernel
  have hSm : AEStronglyMeasurable (Function.uncurry S) μ₂ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun N p => ∑ n ∈ Finset.range N, K n p.1 p.2) (fun N => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hKb n).aestronglyMeasurable
    · filter_upwards [hall] with p hp
      exact (hsumm p hp).hasSum.tendsto_sum_nat
  have hSb : IsBoundedKernel volume S := by
    refine ⟨hSm, _, KernelBound.mono_ae (kernelBound_const_mul (kernelBound_freeKernelDiff hu)
      (by positivity : (0 : ℝ) ≤ 2 * C)) ?_⟩
    filter_upwards [hSbound] with p hp
    exact hp.trans (le_abs_self _)
  -- `S = Γr + Γr T S`
  have hmeasn : ∀ n, ∀ᵐ p ∂μ₂, AEStronglyMeasurable (fun z => Γr p.1 z * T z * K n z p.2) :=
    fun n => (aestronglyMeasurable_compIntegrand hΓr.aestronglyMeasurable
      (hKb n).aestronglyMeasurable hTm).prodMk_left
  have hlin : ∀ n, ∀ᵐ p ∂μ₂, ∫⁻ z, ‖Γr p.1 z‖ₑ * ‖T z‖ₑ * ‖K n z p.2‖ₑ ≤
      ENNReal.ofReal (C * q ^ (n + 1) * freeKernel u (p.1 - p.2)) := by
    intro n
    filter_upwards [lintegral_comp_dom h3 hT0 hC.le (by positivity) hdomr (hKdom n)] with p hp
    refine hp.trans (le_of_eq ?_)
    congr 1; simp only [q]; ring
  have hSid : ∀ᵐ p ∂μ₂, S p.1 p.2 = Γr p.1 p.2 + compKernel Γr T S p.1 p.2 := by
    filter_upwards [hall, ae_all_iff.2 hmeasn, ae_all_iff.2 hlin] with p hp hpm hpl
    have hs := hsumm p hp
    have hfin : ∑' n, ∫⁻ z, ‖Γr p.1 z * T z * K n z p.2‖ₑ ≠ ⊤ := by
      have hle : ∀ n, ∫⁻ z, ‖Γr p.1 z * T z * K n z p.2‖ₑ ≤
          ENNReal.ofReal (C * q ^ (n + 1) * freeKernel u (p.1 - p.2)) := fun n => by
        simpa only [enorm_mul] using hpl n
      refine ne_top_of_le_ne_top (b := ∑' n, ENNReal.ofReal (C * q ^ (n + 1) *
        freeKernel u (p.1 - p.2))) ?_ (ENNReal.tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        have := freeKernel_nonneg u (p.1 - p.2); positivity)
        ((hgeom.summable.mul_left (C * q * freeKernel u (p.1 - p.2))).congr fun n => by ring)]
      exact ENNReal.ofReal_ne_top
    have hint := integral_tsum hpm hfin
    simp only [S]
    rw [hs.tsum_eq_zero_add, hK0]
    congr 1
    simp only [compKernel]
    rw [show (fun z => Γr p.1 z * T z * ∑' n, K n z p.2) =
      fun z => ∑' n, Γr p.1 z * T z * K n z p.2 from funext fun z => tsum_mul_left.symm, hint]
    rfl
  -- the difference solves the homogeneous equation
  set D : Plane → Plane → ℝ := fun x y => Γr' x y - S x y
  have hDb : IsBoundedKernel volume D := hΓr'.sub hSb
  have hDid : ∀ᵐ p ∂μ₂, D p.1 p.2 = compKernel Γr T D p.1 p.2 := by
    filter_upwards [hidr, hSid, ae_integrable_compKernel hΓr hΓr' hTm hTb,
      ae_integrable_compKernel hΓr hSb hTm hTb] with p h1 h2 h3' h4
    simp only [D, compKernel]
    rw [h1, h2]
    simp only [compKernel]
    rw [add_sub_add_left_eq_sub, ← integral_sub h3' h4]
    congr 1; funext z; ring
  have hop : kernelOp volume D =
      kernelOp volume Γr ∘L mulL2 T hTm hTb ∘L kernelOp volume D := by
    rw [← kernelOp_compKernel hΓr hDb hTm hTb]
    exact kernelOp_congr hDid
  have hnorm : ‖kernelOp volume D‖ ≤ 1 / 2 * ‖kernelOp volume D‖ := by
    calc ‖kernelOp volume D‖ = ‖kernelOp volume Γr ∘L mulL2 T hTm hTb ∘L kernelOp volume D‖ := by
          rw [← hop]
      _ ≤ ‖kernelOp volume Γr‖ * (‖mulL2 T hTm hTb‖ * ‖kernelOp volume D‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ C / u ^ 2 * (M * ‖kernelOp volume D‖) := by
          gcongr
          · exact (norm_kernelOp_restrict_le hΩ hΓ).trans hR
          · exact norm_mulL2_le hTm hTb hM
      _ = C / u ^ 2 * M * ‖kernelOp volume D‖ := by ring
      _ ≤ 1 / 2 * ‖kernelOp volume D‖ := by gcongr
  have hD0 : kernelOp volume D = 0 := by
    rw [← norm_eq_zero]
    linarith [norm_nonneg (kernelOp volume D)]
  have hDae := ae_eq_zero_of_kernelOp_eq_zero hDb hD0
  -- conclusion
  have hfinal : ∀ᵐ p ∂μ₂, Γr' p.1 p.2 = S p.1 p.2 := by
    filter_upwards [hDae] with p hp
    simp only [Function.uncurry, Pi.zero_apply, D] at hp
    linarith
  refine ⟨?_, fun hpos => ?_⟩
  · filter_upwards [hfinal, hSdiff] with p hp hS hx hy
    have e1 : Γ' p.1 p.2 = Γr' p.1 p.2 := (restrictKernel_of_mem hx hy).symm
    have e2 : Γ p.1 p.2 = Γr p.1 p.2 := (restrictKernel_of_mem hx hy).symm
    rw [e1, e2, hp]
    calc |S p.1 p.2 - Γr p.1 p.2| ≤ 2 * C * q * freeKernel u (p.1 - p.2) := hS.2
      _ = _ := by simp only [q]; ring
  · -- positivity of the terms
    have hposr : ∀ᵐ p ∂μ₂, 0 ≤ Γr p.1 p.2 := by
      filter_upwards [hpos] with p hp
      simp only [Γr]
      by_cases h : p.1 ∈ Ω ∧ p.2 ∈ Ω
      · rw [restrictKernel_of_mem h.1 h.2]; exact hp h.1 h.2
      · rw [restrictKernel_of_not_mem h]
    have hKpos : ∀ n, ∀ᵐ p ∂μ₂, 0 ≤ K n p.1 p.2 := by
      intro n
      induction n with
      | zero => exact hposr
      | succ n ih =>
        filter_upwards [ae_prod_of_ae_ae (Measure.ae_ae_of_ae_prod hposr)
          (ae_ae_swap_of_ae_prod ih)] with p hp
        rw [hKs]
        refine integral_nonneg_of_ae ?_
        filter_upwards [hp.1, hp.2] with z h1 h2
        exact mul_nonneg (mul_nonneg h1 (hT0 z)) h2
    filter_upwards [hfinal, hSdiff, ae_all_iff.2 hKpos] with p hp hS hpos' hx hy
    have e1 : Γ' p.1 p.2 = Γr' p.1 p.2 := (restrictKernel_of_mem hx hy).symm
    have e2 : Γ p.1 p.2 = Γr p.1 p.2 := (restrictKernel_of_mem hx hy).symm
    rw [e1, e2, hp]
    have : 0 ≤ ∑' n, K (n + 1) p.1 p.2 := tsum_nonneg fun n => hpos' (n + 1)
    linarith [hS.1]

end Main

end LTFixedRank
