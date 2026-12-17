import LTFixedRank.Analysis.RankOne

/-!
# Elementary facts about the variational eigenvalues `kSq`

Facts used by the existence proof for optimizers, all proved directly from the min–max
definition of `kSq` on test functions:

* `kSq V (j+1) ≤ kSq V j`;
* extraction of a `j`-dimensional subspace on which `q_V ≤ -E ‖·‖²` from `E < kSq V j`, and the
  converse;
* the rank-one form bound `∫ V f² ≤ ∫ |∇f|² + kSq V 1 ∫ f²`;
* `momentSum M γ V ≤ L M γ * potentialNorm γ V`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The kinetic energy `∫ |∇f|²`. -/
def kin (f : Plane → ℝ) : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2

lemma energy_eq (V f : Plane → ℝ) : energy V f = kin f - ∫ x, V x * f x ^ 2 := rfl

lemma mem_testFunctions {f : Plane → ℝ} :
    f ∈ testFunctions ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f := Iff.rfl

lemma kin_nonneg (f : Plane → ℝ) : 0 ≤ kin f :=
  integral_nonneg fun _ => sq_nonneg _

lemma massSq_pos {f : Plane → ℝ} (hf : f ∈ testFunctions) (h0 : f ≠ 0) : 0 < massSq f := by
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext h)
  have hc : Continuous f := hf.1.continuous
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (hc.pow 2)
    (hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)) (fun z => sq_nonneg (f z)) (pow_ne_zero 2 hy)

lemma kin_smul (c : ℝ) (f : Plane → ℝ) : kin (c • f) = c ^ 2 * kin f := by
  unfold kin
  rw [← integral_const_mul]
  congr 1
  funext x
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have : Invertible c := invertibleOfNonzero hc
    rw [fderiv_const_smul_of_invertible, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma massSq_smul (c : ℝ) (f : Plane → ℝ) : massSq (c • f) = c ^ 2 * massSq f := by
  unfold massSq
  rw [← integral_const_mul]
  congr 1
  funext x
  simp [mul_pow]

lemma energy_smul (V : Plane → ℝ) (c : ℝ) (f : Plane → ℝ) :
    energy V (c • f) = c ^ 2 * energy V f := by
  rw [energy_eq, energy_eq, kin_smul, mul_sub, ← integral_const_mul]
  congr 2
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Monotonicity in the index -/

theorem kSq_antitone (V : Plane → ℝ) : Antitone (kSq V) :=
  antitone_nat_of_succ_le (kSq_succ_le V)

/-! ### Level extraction -/

/-- If `E < kSq V j` (with `E ≥ 0` real), there is a `j`-dimensional space of test functions on
which `q_V(f) ≤ -E ∫ f²`. -/
theorem exists_subspace_of_lt_kSq {V : Plane → ℝ} {j : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (h : ENNReal.ofReal E < kSq V j) :
    ∃ F : Submodule ℝ (Plane → ℝ), F ≤ testFunctions ∧ Module.finrank ℝ F = j ∧
      ∀ f ∈ F, energy V f ≤ -E * massSq f := by
  unfold kSq at h
  obtain ⟨F, h⟩ := lt_iSup_iff.1 h
  obtain ⟨hF, h⟩ := lt_iSup_iff.1 h
  obtain ⟨hdim, h⟩ := lt_iSup_iff.1 h
  refine ⟨F, hF, hdim, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · subst h0
    simp [energy, massSq]
  have hlt : ENNReal.ofReal E < ENNReal.ofReal (-(energy V f / massSq f)) :=
    lt_of_lt_of_le h (iInf₂_le_of_le f hf (iInf_le _ h0))
  have hpos := massSq_pos (hF hf) h0
  have : E < -(energy V f / massSq f) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hE).1 hlt
  have h2 : E * massSq f < -energy V f := by
    rw [← neg_div, lt_div_iff₀ hpos] at this
    linarith
  linarith

/-- Converse of `exists_subspace_of_lt_kSq`. -/
theorem le_kSq_of_subspace {V : Plane → ℝ} {j : ℕ} {E : ℝ} (F : Submodule ℝ (Plane → ℝ))
    (hF : F ≤ testFunctions) (hdim : Module.finrank ℝ F = j)
    (h : ∀ f ∈ F, f ≠ 0 → energy V f ≤ -E * massSq f) :
    ENNReal.ofReal E ≤ kSq V j := by
  unfold kSq
  refine le_iSup₂_of_le F hF (le_iSup_of_le hdim ?_)
  refine le_iInf₂ fun f hf => le_iInf fun h0 => ENNReal.ofReal_le_ofReal ?_
  have hpos := massSq_pos (hF hf) h0
  rw [le_neg, div_le_iff₀ hpos]
  linarith [h f hf h0]

/-! ### The rank-one form bound -/

/-- `∫ V f² ≤ ∫ |∇f|² + kSq V 1 · ∫ f²` for every test function `f`, from the definition of
`kSq V 1` on the one-dimensional space spanned by `f`. -/
theorem integral_mul_sq_le {V f : Plane → ℝ} (hf : f ∈ testFunctions) (hk : kSq V 1 ≠ ⊤) :
    ∫ x, V x * f x ^ 2 ≤ kin f + (kSq V 1).toReal * massSq f := by
  by_cases h0 : f = 0
  · subst h0
    simp [kin, massSq]
  have hpos := massSq_pos hf h0
  have hle : ENNReal.ofReal (-(energy V f / massSq f)) ≤ kSq V 1 := by
    unfold kSq
    refine le_iSup₂_of_le (Submodule.span ℝ {f}) ?_ (le_iSup_of_le (finrank_span_singleton h0) ?_)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hf
    · refine le_iInf₂ fun g hg => le_iInf fun hg0 => le_of_eq ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
      have hc : c ≠ 0 := by rintro rfl; simp at hg0
      rw [energy_smul, massSq_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  have h1 : -(energy V f / massSq f) ≤ (kSq V 1).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hk).1 hle
  rw [← neg_div, div_le_iff₀ hpos, energy_eq] at h1
  linarith

/-! ### Potentials and the definition of `L` -/

/-- Nonnegative measurable potentials in `L^{1+γ}`: admissible ones and the zero potential. -/
def IsPot (γ : ℝ) (V : Plane → ℝ) : Prop :=
  Measurable V ∧ (∀ x, 0 ≤ V x) ∧ MemLp V (ENNReal.ofReal (1 + γ))

lemma Admissible.isPot {γ : ℝ} {V : Plane → ℝ} (h : Admissible γ V) : IsPot γ V :=
  ⟨h.1, h.2.1, h.2.2.1⟩

lemma energy_congr_ae {V W : Plane → ℝ} (h : V =ᵐ[volume] W) (f : Plane → ℝ) :
    energy V f = energy W f := by
  unfold energy
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

lemma kSq_congr_ae {V W : Plane → ℝ} (h : V =ᵐ[volume] W) (j : ℕ) : kSq V j = kSq W j := by
  unfold kSq
  simp_rw [energy_congr_ae h]

lemma kSq_eq_zero_of_ae_zero {V : Plane → ℝ} (h : V =ᵐ[volume] 0) {j : ℕ} (hj : 1 ≤ j) :
    kSq V j = 0 := by
  rw [kSq_congr_ae h]
  unfold kSq
  refine le_antisymm (iSup₂_le fun F hF => iSup_le fun hdim => ?_) bot_le
  have : 0 < Module.finrank ℝ F := by omega
  have : Nontrivial F := Module.nontrivial_of_finrank_pos this
  obtain ⟨⟨f, hfF⟩, hf0⟩ := exists_ne (0 : F)
  have hf0' : f ≠ 0 := fun h => hf0 (Subtype.ext h)
  refine iInf₂_le_of_le f hfF (iInf_le_of_le hf0' (le_of_eq ?_))
  rw [ENNReal.ofReal_eq_zero, neg_nonpos]
  have : energy 0 f = kin f := by simp [energy, kin]
  rw [this]
  exact div_nonneg (kin_nonneg f) (massSq_nonneg f)

lemma potentialNorm_ne_top_of_isPot {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (h : IsPot γ V) :
    potentialNorm γ V ≠ ⊤ := by
  have hp : (0 : ℝ) < 1 + γ := by linarith
  have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simp; linarith)
    ENNReal.ofReal_ne_top h.2.2.eLpNorm_lt_top
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h2)
  unfold potentialNorm
  refine lintegral_congr fun x => ?_
  rw [ENNReal.toReal_ofReal hp.le, Real.eNorm_eq_ofReal (h.2.1 x),
    ENNReal.ofReal_rpow_of_nonneg (h.2.1 x) hp.le]

lemma potentialNorm_ne_zero {γ : ℝ} {V : Plane → ℝ} (h : Admissible γ V) :
    potentialNorm γ V ≠ 0 := by
  intro h0
  unfold potentialNorm at h0
  have hmeas : Measurable fun x => ENNReal.ofReal (V x ^ (1 + γ)) :=
    ENNReal.measurable_ofReal.comp (h.1.pow_const _)
  rw [lintegral_eq_zero_iff hmeas] at h0
  apply h.2.2.2
  filter_upwards [h0] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx ⊢
  have h1 : 0 ≤ V x := h.2.1 x
  by_contra hne
  have : 0 < V x := lt_of_le_of_ne h1 (Ne.symm hne)
  have := Real.rpow_pos_of_pos this (1 + γ)
  linarith

/-- `momentSum M γ V ≤ L M γ * potentialNorm γ V` for every potential (admissible or zero). -/
theorem momentSum_le {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (h : IsPot γ V) (M : ℕ) :
    momentSum M γ V ≤ L M γ * potentialNorm γ V := by
  by_cases h0 : V =ᵐ[volume] 0
  · have : momentSum M γ V = 0 := by
      unfold momentSum
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [kSq_eq_zero_of_ae_zero h0 (by omega), ENNReal.zero_rpow_of_pos hγ]
    rw [this]
    exact bot_le
  have hadm : Admissible γ V := ⟨h.1, h.2.1, h.2.2, h0⟩
  have hle : momentSum M γ V / potentialNorm γ V ≤ L M γ :=
    le_iSup₂_of_le (f := fun V (_ : Admissible γ V) => momentSum M γ V / potentialNorm γ V)
      V hadm le_rfl
  rwa [ENNReal.div_le_iff (potentialNorm_ne_zero hadm) (potentialNorm_ne_top_of_isPot hγ h)] at hle

theorem kSq_one_rpow_le {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (h : IsPot γ V) :
    kSq V 1 ^ γ ≤ L 1 γ * potentialNorm γ V := by
  have := momentSum_le hγ h 1
  simpa [momentSum] using this

theorem kSq_one_ne_top {γ : ℝ} (hγ : 0 < γ) (hL : L 1 γ ≠ ⊤) {V : Plane → ℝ} (h : IsPot γ V) :
    kSq V 1 ≠ ⊤ := by
  intro htop
  have := kSq_one_rpow_le hγ h
  rw [htop, ENNReal.top_rpow_of_pos hγ, top_le_iff] at this
  exact ENNReal.mul_ne_top hL (potentialNorm_ne_top_of_isPot hγ h) this

/-- Explicit form bound with relative bound `ε`: for a potential `V` and `ε > 0`,
`∫ V f² ≤ ε ∫|∇f|² + ε (L₁ ε^{-p} ∫V^p)^{1/γ} ∫ f²`. -/
theorem integral_mul_sq_le_eps {γ : ℝ} (hγ : 0 < γ) (hL : L 1 γ ≠ ⊤) {V f : Plane → ℝ}
    (hV : IsPot γ V) (hf : f ∈ testFunctions) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, V x * f x ^ 2 ≤ ε * kin f +
      ε * ((L 1 γ * ENNReal.ofReal (ε ^ (-(1 + γ))) * potentialNorm γ V) ^ (1 / γ)).toReal *
        massSq f := by
  set W : Plane → ℝ := fun x => ε⁻¹ * V x with hWdef
  have hp : 0 ≤ 1 + γ := by linarith
  have hW : IsPot γ W := ⟨measurable_const.mul hV.1, fun x => mul_nonneg (inv_nonneg.2 hε.le)
    (hV.2.1 x), hV.2.2.const_mul _⟩
  have hpW : potentialNorm γ W = ENNReal.ofReal (ε ^ (-(1 + γ))) * potentialNorm γ V := by
    unfold potentialNorm
    have hmeas : Measurable fun x => ENNReal.ofReal (V x ^ (1 + γ)) :=
      ENNReal.measurable_ofReal.comp (hV.1.pow_const (1 + γ))
    rw [← lintegral_const_mul _ hmeas]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), hWdef,
      Real.mul_rpow (inv_nonneg.2 hε.le) (hV.2.1 x), Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  have hk := kSq_one_ne_top hγ hL hW
  have h1 := integral_mul_sq_le (V := W) hf hk
  have hkle : kSq W 1 ≤ (L 1 γ * ENNReal.ofReal (ε ^ (-(1 + γ))) * potentialNorm γ V) ^ (1 / γ) := by
    have h2 := kSq_one_rpow_le hγ hW
    rw [hpW, ← mul_assoc] at h2
    calc kSq W 1 = (kSq W 1 ^ γ) ^ (1 / γ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hγ.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h2 (by positivity)
  have hfin : (L 1 γ * ENNReal.ofReal (ε ^ (-(1 + γ))) * potentialNorm γ V) ^ (1 / γ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top)
        (potentialNorm_ne_top_of_isPot hγ hV))
  have h3 := ENNReal.toReal_mono hfin hkle
  have h4 : ∫ x, V x * f x ^ 2 = ε * ∫ x, W x * f x ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [hWdef]
    field_simp
  rw [h4]
  have hm := massSq_nonneg f
  nlinarith [mul_le_mul_of_nonneg_right h3 hm]

/-! ### Translation invariance -/

lemma measurable_comp_add {V : Plane → ℝ} (h : Measurable V) (y : Plane) :
    Measurable (fun x => V (x + y)) :=
  h.comp (measurable_add_const y)

lemma isPot_comp_add {γ : ℝ} {V : Plane → ℝ} (h : IsPot γ V) (y : Plane) :
    IsPot γ (fun x => V (x + y)) :=
  ⟨measurable_comp_add h.1 y, fun _ => h.2.1 _,
    h.2.2.comp_measurePreserving (measurePreserving_add_right volume y)⟩

lemma admissible_comp_add {γ : ℝ} {V : Plane → ℝ} (h : Admissible γ V) (y : Plane) :
    Admissible γ (fun x => V (x + y)) := by
  refine ⟨(isPot_comp_add h.isPot y).1, (isPot_comp_add h.isPot y).2.1,
    (isPot_comp_add h.isPot y).2.2, fun h0 => h.2.2.2 ?_⟩
  have := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [this] with x hx
  simpa using hx

/-- Translation `g ↦ g(· - y)` as a linear map on functions. -/
def transl (y : Plane) : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) := LinearMap.funLeft ℝ ℝ (fun x => x - y)

lemma transl_apply (y : Plane) (g : Plane → ℝ) (x : Plane) : transl y g x = g (x - y) := rfl

lemma transl_injective (y : Plane) : Function.Injective (transl y) :=
  LinearMap.funLeft_injective_of_surjective _ _ _ fun x => ⟨x + y, by simp⟩

lemma transl_mem_testFunctions {g : Plane → ℝ} (hg : g ∈ testFunctions) (y : Plane) :
    transl y g ∈ testFunctions := by
  refine ⟨hg.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact hg.2.comp_homeomorph (Homeomorph.subRight y)

lemma kin_transl (y : Plane) (g : Plane → ℝ) : kin (transl y g) = kin g := by
  unfold kin
  rw [show transl y g = fun x => g (x - y) from rfl]
  simp_rw [fderiv_comp_sub]
  exact integral_sub_right_eq_self (fun x => ‖fderiv ℝ g x‖ ^ 2) y

lemma massSq_transl (y : Plane) (g : Plane → ℝ) : massSq (transl y g) = massSq g := by
  unfold massSq
  simp_rw [transl_apply]
  exact integral_sub_right_eq_self (fun x => g x ^ 2) y

lemma energy_transl (V : Plane → ℝ) (y : Plane) (g : Plane → ℝ) :
    energy V (transl y g) = energy (fun x => V (x + y)) g := by
  rw [energy_eq, energy_eq, kin_transl]
  congr 1
  have := integral_add_right_eq_self (μ := volume) (fun x => V x * transl y g x ^ 2) y
  rw [← this]
  simp [transl_apply]

lemma kSq_comp_add_le (V : Plane → ℝ) (y : Plane) (j : ℕ) :
    kSq (fun x => V (x + y)) j ≤ kSq V j := by
  unfold kSq
  refine iSup₂_le fun F hF => iSup_le fun hdim => ?_
  refine le_iSup₂_of_le (F.map (transl y)) ?_ (le_iSup_of_le ?_ ?_)
  · rintro _ ⟨g, hg, rfl⟩
    exact transl_mem_testFunctions (hF hg) y
  · rw [← hdim]
    exact (Submodule.equivMapOfInjective _ (transl_injective y) F).finrank_eq.symm
  · refine le_iInf₂ fun h hh => le_iInf fun h0 => ?_
    obtain ⟨g, hg, rfl⟩ := hh
    have hg0 : g ≠ 0 := by rintro rfl; simp at h0
    refine iInf₂_le_of_le g hg (iInf_le_of_le hg0 (le_of_eq ?_))
    rw [energy_transl, massSq_transl]

theorem potentialNorm_comp_add (γ : ℝ) (V : Plane → ℝ) (y : Plane) :
    potentialNorm γ (fun x => V (x + y)) = potentialNorm γ V := by
  unfold potentialNorm
  exact lintegral_add_right_eq_self (fun x => ENNReal.ofReal (V x ^ (1 + γ))) y

theorem kSq_comp_add (V : Plane → ℝ) (y : Plane) (j : ℕ) :
    kSq (fun x => V (x + y)) j = kSq V j := by
  refine le_antisymm (kSq_comp_add_le V y j) ?_
  have := kSq_comp_add_le (fun x => V (x + y)) (-y) j
  simpa using this

theorem momentSum_comp_add (N : ℕ) (γ : ℝ) (V : Plane → ℝ) (y : Plane) :
    momentSum N γ (fun x => V (x + y)) = momentSum N γ V := by
  simp only [momentSum, kSq_comp_add]

end LTFixedRank
