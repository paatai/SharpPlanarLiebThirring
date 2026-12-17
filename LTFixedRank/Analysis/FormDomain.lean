import LTFixedRank.Analysis.H1
import LTFixedRank.Analysis.RankOne

/-!
# The form domain: `∫ V f g`, the energy on `H¹`, and `kSq` over `H¹`

* `FormBounded V`: `∫ V f g` is defined (integrable) for all `f g ∈ H¹` and bounded by
  `C ‖f‖ ‖g‖`; `formBounded_of_memLp`: this holds for `V ∈ Lᵖ`, `p > 1`.
* `formV V : H1 →L[ℝ] H1 →L[ℝ] ℝ`, `formV V f g = ∫ V f g` for form-bounded `V` (`0` otherwise).
* `energyH1 V f = ‖∇f‖² - ∫ V f²`, extending `energy` (`energyH1_ofTest`).
* `kSqH1 V j`: the min–max value over `j`-dimensional subspaces of `H¹`;
  `kSq_eq_H1`: it equals the Challenge `kSq V j` for admissible `V`.
* `kSq_ne_top`: `kSq V j < ∞` for admissible `V` and `j ≥ 1`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- `V` defines a bounded quadratic form on `H¹`: all `V f g` are integrable and
`|∫ V f g| ≤ C ‖f‖ ‖g‖`. -/
def FormBounded (V : Plane → ℝ) : Prop :=
  (∀ f g : H1, Integrable (fun x => V x * toL2 f x * toL2 g x)) ∧
    ∃ C : ℝ, ∀ f g : H1, |∫ x, V x * toL2 f x * toL2 g x| ≤ C * ‖f‖ * ‖g‖

/-- The integral `∫ V f g` for `f g ∈ H¹`. -/
def formInt (V : Plane → ℝ) (f g : H1) : ℝ := ∫ x, V x * toL2 f x * toL2 g x

theorem formInt_add_left {V : Plane → ℝ} (hV : FormBounded V) (f f' g : H1) :
    formInt V (f + f') g = formInt V f g + formInt V f' g := by
  rw [formInt, formInt, formInt, ← integral_add (hV.1 f g) (hV.1 f' g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (toL2 f) (toL2 f')] with x hx
  rw [map_add, hx, Pi.add_apply]
  ring

theorem formInt_smul_left {V : Plane → ℝ} (c : ℝ) (f g : H1) :
    formInt V (c • f) g = c * formInt V f g := by
  rw [formInt, formInt, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (toL2 f)] with x hx
  rw [map_smul, hx, Pi.smul_apply, smul_eq_mul]
  ring

theorem formInt_comm (V : Plane → ℝ) (f g : H1) : formInt V f g = formInt V g f := by
  rw [formInt, formInt]
  congr 1; ext x; ring

theorem formInt_add_right {V : Plane → ℝ} (hV : FormBounded V) (f g g' : H1) :
    formInt V f (g + g') = formInt V f g + formInt V f g' := by
  rw [formInt_comm, formInt_add_left hV, formInt_comm V g, formInt_comm V g']

theorem formInt_smul_right {V : Plane → ℝ} (c : ℝ) (f g : H1) :
    formInt V f (c • g) = c * formInt V f g := by
  rw [formInt_comm, formInt_smul_left, formInt_comm]

/-- The bounded bilinear form `f, g ↦ ∫ V f g` on `H¹` (`0` if `V` is not form-bounded). -/
def formV (V : Plane → ℝ) : H1 →L[ℝ] H1 →L[ℝ] ℝ := by
  classical
  exact if hV : FormBounded V then
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (formInt V) (formInt_add_left hV) (fun c f g => formInt_smul_left c f g)
        (formInt_add_right hV) (fun c f g => formInt_smul_right c f g))
      hV.2.choose (fun f g => by
        simpa [Real.norm_eq_abs, formInt] using hV.2.choose_spec f g)
  else 0

theorem formV_apply {V : Plane → ℝ} (hV : FormBounded V) (f g : H1) :
    formV V f g = ∫ x, V x * toL2 f x * toL2 g x := by
  simp [formV, hV, formInt]

theorem formV_comm (V : Plane → ℝ) (f g : H1) : formV V f g = formV V g f := by
  by_cases hV : FormBounded V
  · rw [formV_apply hV, formV_apply hV]; exact formInt_comm V f g
  · simp [formV, hV]

theorem exists_seq_ofTest_tendsto (f : H1) :
    ∃ u : ℕ → testFunctions, Filter.Tendsto (fun n => ofTest (u n)) Filter.atTop (nhds f) := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_ofTest f)
  choose u hu using hx
  exact ⟨u, by simpa [hu] using hlim⟩

/-- Weighted `L²` bounds pass from test functions to `H¹` (Fatou along an a.e. convergent
subsequence). -/
theorem lintegral_le_of_test {W : Plane → ℝ≥0∞} (hW : Measurable W) (hWtop : ∀ x, W x ≠ ⊤)
    {C : ℝ}
    (h : ∀ φ : testFunctions,
      ∫⁻ x, W x * ENNReal.ofReal ((φ : Plane → ℝ) x ^ 2) ≤ ENNReal.ofReal (C * ‖ofTest φ‖ ^ 2))
    (f : H1) :
    ∫⁻ x, W x * ENNReal.ofReal (toL2 f x ^ 2) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  obtain ⟨u, hu⟩ := exists_seq_ofTest_tendsto f
  have hL2 : Filter.Tendsto (fun n => toL2 (ofTest (u n))) Filter.atTop (nhds (toL2 f)) :=
    (toL2.continuous.tendsto f).comp hu
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hL2
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂volume, ∀ n, (toL2 (ofTest (u n)) : Plane → ℝ) x = (u n : Plane → ℝ) x := by
    rw [ae_all_iff]
    intro n
    rw [toL2_ofTest]
    exact MemLp.coeFn_toLp _
  have hlim : ∀ᵐ x ∂volume, Filter.Tendsto (fun i => W x * ENNReal.ofReal ((u (ns i) : Plane → ℝ) x ^ 2))
      Filter.atTop (nhds (W x * ENNReal.ofReal (toL2 f x ^ 2))) := by
    filter_upwards [hae, hcoe] with x hx hc
    simp only [hc] at hx
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp hx)
      (Or.inr (hWtop x))
  have hnorm : Filter.Tendsto (fun i => ENNReal.ofReal (C * ‖ofTest (u (ns i))‖ ^ 2))
      Filter.atTop (nhds (ENNReal.ofReal (C * ‖f‖ ^ 2))) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)))).continuousAt.tendsto.comp
      (hu.comp hns.tendsto_atTop)
  calc ∫⁻ x, W x * ENNReal.ofReal (toL2 f x ^ 2)
      = ∫⁻ x, Filter.liminf (fun i => W x * ENNReal.ofReal ((u (ns i) : Plane → ℝ) x ^ 2))
          Filter.atTop := lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ Filter.liminf (fun i => ∫⁻ x, W x * ENNReal.ofReal ((u (ns i) : Plane → ℝ) x ^ 2))
          Filter.atTop :=
        lintegral_liminf_le fun i => hW.mul
          ((u (ns i)).2.1.continuous.pow 2).measurable.ennreal_ofReal
    _ ≤ Filter.liminf (fun i => ENNReal.ofReal (C * ‖ofTest (u (ns i))‖ ^ 2)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun i => h (u (ns i)))
    _ = ENNReal.ofReal (C * ‖f‖ ^ 2) := hnorm.liminf_eq

theorem potentialNorm_ne_top_of_memLp {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) (hV : MemLp V (ENNReal.ofReal (1 + γ))) :
    potentialNorm γ V ≠ ⊤ := by
  have h := hV.eLpNorm_lt_top
  have hp0 : ENNReal.ofReal (1 + γ) ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hV.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith)] at h
  have h' := (ENNReal.rpow_lt_top_iff_of_pos (by simp; linarith)).1 h
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h')
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_of_nonneg (hV0 x), ENNReal.ofReal_rpow_of_nonneg (hV0 x) (by linarith)]

/-- `∫ |V| f² ≤ C ‖f‖²` on `H¹` for `V ∈ Lᵖ`, `p > 1`. -/
theorem exists_lintegral_absV_le {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (1 + γ))) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : H1,
      ∫⁻ x, ENNReal.ofReal (|V x|) * ENNReal.ofReal (toL2 f x ^ 2) ≤
        ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  obtain ⟨C, -, hCf⟩ := exists_potTerm_le hγ
  have hA : MemLp (fun x => |V x|) (ENNReal.ofReal (1 + γ)) := by
    simpa [Real.norm_eq_abs] using hV.norm
  have hAm : Measurable fun x => |V x| := hVm.abs
  have hP := potentialNorm_ne_top_of_memLp hγ (fun x => abs_nonneg (V x)) hA
  set C' := max 1 (C * (potentialNorm γ fun x => |V x|).toReal ^ (1 / γ))
  refine ⟨C', le_trans zero_le_one (le_max_left _ _), lintegral_le_of_test
    hVm.abs.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) fun φ => ?_⟩
  have hloc := hA.locallyIntegrable (by simp; linarith)
  have hint : Integrable (fun x => |V x| * (φ : Plane → ℝ) x ^ 2) := by
    have h2 : HasCompactSupport (fun x => (φ : Plane → ℝ) x ^ 2) :=
      φ.2.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    simpa [smul_eq_mul] using
      hloc.integrable_smul_right_of_hasCompactSupport (φ.2.1.continuous.pow 2) h2
  have h1 := hCf (fun x => |V x|) hAm (fun x => abs_nonneg _) hP φ φ.2
  have e : ∫⁻ x, ENNReal.ofReal (|V x|) * ENNReal.ofReal ((φ : Plane → ℝ) x ^ 2) =
      ENNReal.ofReal (∫ x, |V x| * (φ : Plane → ℝ) x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => by positivity)]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (abs_nonneg _)).symm
  rw [e, norm_ofTest_sq]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  have hG := gradSq_nonneg φ
  have hI := massSq_nonneg φ
  have h3 : C * (potentialNorm γ fun x => |V x|).toReal ^ (1 / γ) ≤ C' := le_max_right _ _
  have h4 : (1 : ℝ) ≤ C' := le_max_left _ _
  nlinarith

/-- **Form bound on `H¹`**: every `V ∈ Lᵖ(ℝ²)`, `p > 1`, is form-bounded. -/
theorem formBounded_of_memLp {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (1 + γ))) : FormBounded V := by
  obtain ⟨C, hC, hCf⟩ := exists_lintegral_absV_le hγ hVm hV
  have hmeas : ∀ f : H1, AEStronglyMeasurable (fun x => |V x| * toL2 f x ^ 2) volume :=
    fun f => hVm.abs.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).pow 2)
  have hint : ∀ f : H1, Integrable (fun x => |V x| * toL2 f x ^ 2) := fun f => by
    refine ⟨hmeas f, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x => by positivity)).2 ?_⟩
    calc ∫⁻ x, ENNReal.ofReal (|V x| * toL2 f x ^ 2)
        = ∫⁻ x, ENNReal.ofReal (|V x|) * ENNReal.ofReal (toL2 f x ^ 2) :=
          lintegral_congr fun x => ENNReal.ofReal_mul (abs_nonneg _)
      _ ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := hCf f
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hle : ∀ f : H1, ∫ x, |V x| * toL2 f x ^ 2 ≤ C * ‖f‖ ^ 2 := fun f => by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity)
      (hmeas f)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ x, ENNReal.ofReal (|V x| * toL2 f x ^ 2)
        = ∫⁻ x, ENNReal.ofReal (|V x|) * ENNReal.ofReal (toL2 f x ^ 2) :=
          lintegral_congr fun x => ENNReal.ofReal_mul (abs_nonneg _)
      _ ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := hCf f
  have hsq : ∀ f : H1, MemLp (fun x => √|V x| * toL2 f x) 2 volume := fun f => by
    rw [memLp_two_iff_integrable_sq (show AEStronglyMeasurable (fun x => √|V x| * toL2 f x) volume
      from (hVm.abs.sqrt).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))]
    refine (hint f).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hpt : ∀ f g : H1, ∀ x, |V x * toL2 f x * toL2 g x| =
      (√|V x| * |toL2 f x|) * (√|V x| * |toL2 g x|) := fun f g x => by
    have := Real.mul_self_sqrt (abs_nonneg (V x))
    calc |V x * toL2 f x * toL2 g x| = (√|V x| * √|V x|) * |toL2 f x| * |toL2 g x| := by
          rw [this, abs_mul, abs_mul]
      _ = _ := by ring
  refine ⟨fun f g => ?_, C, fun f g => ?_⟩
  · refine Integrable.mono' (((hsq f).norm).integrable_mul ((hsq g).norm)) ?_ ?_
    · exact (hVm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
        (Lp.aestronglyMeasurable _)
    · refine Filter.Eventually.of_forall fun x => le_of_eq ?_
      rw [Real.norm_eq_abs, hpt]
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (f := fun x => √|V x| * |toL2 f x|) (g := fun x => √|V x| * |toL2 g x|)
      (Filter.Eventually.of_forall fun x => by positivity)
      (Filter.Eventually.of_forall fun x => by positivity)
      (by rw [ENNReal.ofReal_ofNat]; exact (hsq f).norm.ae_eq (Filter.Eventually.of_forall
        fun x => by simp [abs_of_nonneg (Real.sqrt_nonneg _)]))
      (by rw [ENNReal.ofReal_ofNat]; exact (hsq g).norm.ae_eq (Filter.Eventually.of_forall
        fun x => by simp [abs_of_nonneg (Real.sqrt_nonneg _)]))
    have e : ∀ h : H1, ∫ x, (√|V x| * |toL2 h x|) ^ (2 : ℝ) = ∫ x, |V x| * toL2 h x ^ 2 :=
      fun h => integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [Real.rpow_two, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs])
    rw [e f, e g] at hH
    have hf0 := hle f
    have hg0 := hle g
    have hA : 0 ≤ ∫ x, |V x| * toL2 f x ^ 2 := integral_nonneg fun x => by positivity
    have hB : 0 ≤ ∫ x, |V x| * toL2 g x ^ 2 := integral_nonneg fun x => by positivity
    calc |∫ x, V x * toL2 f x * toL2 g x|
        ≤ ∫ x, |V x * toL2 f x * toL2 g x| := abs_integral_le_integral_abs
      _ = ∫ x, (√|V x| * |toL2 f x|) * (√|V x| * |toL2 g x|) :=
          integral_congr_ae (Filter.Eventually.of_forall (hpt f g))
      _ ≤ (∫ x, |V x| * toL2 f x ^ 2) ^ (1 / 2 : ℝ) * (∫ x, |V x| * toL2 g x ^ 2) ^ (1 / 2 : ℝ) := hH
      _ ≤ (C * ‖f‖ ^ 2) ^ (1 / 2 : ℝ) * (C * ‖g‖ ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = C * ‖f‖ * ‖g‖ := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            show C * ‖f‖ ^ 2 * (C * ‖g‖ ^ 2) = (C * ‖f‖ * ‖g‖) ^ 2 by ring,
            ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

/-- The quadratic form `q_V(f) = ‖∇f‖² - ∫ V f²` on `H¹`. -/
def energyH1 (V : Plane → ℝ) (f : H1) : ℝ := ‖grad f‖ ^ 2 - formV V f f

theorem energyH1_ofTest {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (f : testFunctions) : energyH1 V (ofTest f) = energy V f := by
  have hFB := formBounded_of_memLp hγ hV.1 hV.2.2.1
  have e : ∫ x, V x * toL2 (ofTest f) x * toL2 (ofTest f) x = ∫ x, V x * (f : Plane → ℝ) x ^ 2 := by
    rw [toL2_ofTest]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_of_mem f.2 2)] with x hx
    rw [hx]; ring
  rw [energyH1, formV_apply hFB, norm_grad_ofTest_sq, e]
  rfl

/-- `k_j²` computed by min–max over `j`-dimensional subspaces of `H¹`. -/
def kSqH1 (V : Plane → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ (F : Submodule ℝ H1) (_ : Module.finrank ℝ F = j),
    ⨅ (f : H1) (_ : f ∈ F) (_ : f ≠ 0), ENNReal.ofReal (-(energyH1 V f / ‖toL2 f‖ ^ 2))

/-- The Rayleigh value `(-q_V(f)/‖f‖²)₊` on `H¹`. -/
def rayleighH1 (V : Plane → ℝ) (f : H1) : ℝ≥0∞ :=
  ENNReal.ofReal (-(energyH1 V f / ‖toL2 f‖ ^ 2))

theorem rayleighH1_ofTest {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (φ : testFunctions) :
    rayleighH1 V (ofTest φ) = ENNReal.ofReal (-(energy V φ / massSq φ)) := by
  rw [rayleighH1, energyH1_ofTest hγ hV, norm_toL2_ofTest_sq]

theorem finrank_map_ofTest (G : Submodule ℝ testFunctions) :
    Module.finrank ℝ (G.map ofTest) = Module.finrank ℝ G :=
  (Submodule.equivMapOfInjective ofTest ofTest_injective G).finrank_eq.symm

theorem finrank_map_subtype (G : Submodule ℝ testFunctions) :
    Module.finrank ℝ (G.map testFunctions.subtype) = Module.finrank ℝ G :=
  (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) G).finrank_eq.symm

/-- A subspace of `H¹` made of test functions gives a lower bound for `kSq`. -/
theorem iInf_le_kSq_of_le_range {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    {G : Submodule ℝ H1} (hG : G ≤ LinearMap.range ofTest) {j : ℕ}
    (hrank : Module.finrank ℝ G = j) :
    ⨅ (f : H1) (_ : f ∈ G) (_ : f ≠ 0), rayleighH1 V f ≤ kSq V j := by
  set G₀ := G.comap ofTest
  set Ft := G₀.map testFunctions.subtype
  have hFt : Ft ≤ testFunctions := by
    rintro _ ⟨φ, _, rfl⟩; exact φ.2
  have hrankFt : Module.finrank ℝ Ft = j := by
    rw [finrank_map_subtype, ← finrank_map_ofTest, Submodule.map_comap_eq_of_le hG, hrank]
  refine le_iSup_of_le Ft (le_iSup_of_le hFt (le_iSup_of_le hrankFt ?_))
  refine le_iInf fun φ' => le_iInf fun hφ' => le_iInf fun hφ'0 => ?_
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hφ'
  have hφ0 : φ ≠ 0 := by rintro rfl; exact hφ'0 rfl
  refine iInf_le_of_le (ofTest φ) (iInf_le_of_le hφ (iInf_le_of_le ?_ ?_))
  · intro h; exact hφ0 (ofTest_injective (h.trans (map_zero ofTest).symm))
  · rw [rayleighH1_ofTest hγ hV]; rfl

theorem kSq_le_kSqH1 {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) (j : ℕ) :
    kSq V j ≤ kSqH1 V j := by
  refine iSup₂_le fun F hF => iSup_le fun hrank => ?_
  set F₀ := F.comap testFunctions.subtype
  have hmap : F₀.map testFunctions.subtype = F := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hF]
  have hrank₀ : Module.finrank ℝ (F₀.map ofTest) = j := by
    rw [finrank_map_ofTest, ← finrank_map_subtype, hmap, hrank]
  refine le_iSup_of_le (F₀.map ofTest) (le_iSup_of_le hrank₀ ?_)
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hg0 => ?_
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hg
  have hφ0 : (φ : Plane → ℝ) ≠ 0 := by
    intro h; apply hg0; rw [show φ = 0 from Subtype.ext h, map_zero]
  refine iInf_le_of_le φ (iInf_le_of_le hφ (iInf_le_of_le hφ0 ?_))
  rw [← rayleighH1_ofTest hγ hV]; rfl

theorem quad_sub_le (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (x y : H1) :
    |B y y - B x x| ≤ ‖B‖ * ‖y - x‖ * (‖y‖ + ‖x‖) := by
  have e : B y y - B x x = B (y - x) y + B x (y - x) := by
    simp only [map_sub, sub_apply]; ring
  rw [e]
  calc |B (y - x) y + B x (y - x)| ≤ |B (y - x) y| + |B x (y - x)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖y - x‖ * ‖y‖ + ‖B‖ * ‖x‖ * ‖y - x‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.trans_le (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.trans_le (B.le_opNorm₂ _ _)
    _ = _ := by ring

/-- Finite-dimensional subspaces of `H¹` are approximated by test-function maps. -/
theorem exists_approx (F : Submodule ℝ H1) [FiniteDimensional ℝ F] {ε : ℝ} (hε : 0 < ε) :
    ∃ T : F →ₗ[ℝ] H1, (∀ f, T f ∈ LinearMap.range ofTest) ∧ ∀ f : F, ‖T f - f‖ ≤ ε * ‖(f : H1)‖ := by
  set n := Module.finrank ℝ F
  let b := Module.finBasis ℝ F
  set M : ℝ := ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => ContinuousLinearMap.opNorm_nonneg _
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → testFunctions, ∀ i, dist ((b i : F) : H1) (ofTest (φ i)) < ε / (M + 1) :=
    ⟨fun i => (denseRange_ofTest.exists_dist_lt ((b i : F) : H1)
      (div_pos hε (by linarith))).choose,
     fun i => (denseRange_ofTest.exists_dist_lt ((b i : F) : H1)
      (div_pos hε (by linarith))).choose_spec⟩
  refine ⟨∑ i, (b.coord i).smulRight (ofTest (φ i)), fun f => ?_, fun f => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    have hf : (f : H1) = ∑ i, b.coord i f • ((b i : F) : H1) := by
      have h := congrArg F.subtype (b.sum_equivFun f)
      simp only [map_sum, map_smul, Submodule.subtype_apply, Module.Basis.equivFun_apply] at h
      simpa [Module.Basis.coord_apply] using h.symm
    nth_rewrite 1 [hf]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i, (b.coord i f • ofTest (φ i) - b.coord i f • ((b i : F) : H1))‖
        ≤ ∑ i, ‖b.coord i f • ofTest (φ i) - b.coord i f • ((b i : F) : H1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖f‖) * (ε / (M + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← smul_sub, norm_smul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
          · exact (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm f
          · rw [← dist_eq_norm, dist_comm]; exact (hφ i).le
      _ = M * (ε / (M + 1)) * ‖f‖ := by
          rw [hM, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ε * ‖(f : H1)‖ := by
          rw [Submodule.norm_coe]
          gcongr
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith

/-- The Challenge min–max over test functions equals the min–max over `H¹`. -/
theorem kSq_eq_H1 {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) (j : ℕ) :
    kSq V j = kSqH1 V j := by
  refine le_antisymm (kSq_le_kSqH1 hγ hV j) ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine le_trans le_top (le_of_eq ?_)
    refine (eq_top_iff.2 (le_iSup_of_le (⊥ : Submodule ℝ (Plane → ℝ))
      (le_iSup_of_le bot_le (le_iSup_of_le (by simp) ?_)))).symm
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hf0 => ?_
    exact absurd ((Submodule.mem_bot ℝ).1 hf) hf0
  refine iSup₂_le fun F hrank => ?_
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (hrank ▸ hj)
  change ⨅ (f : H1) (_ : f ∈ F) (_ : f ≠ 0), rayleighH1 V f ≤ kSq V j
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨r', hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hrr : (r : ℝ) < r' := by exact_mod_cast hr1
  have hF : ∀ f ∈ F, f ≠ 0 → energyH1 V f + r' * ‖toL2 f‖ ^ 2 ≤ 0 := by
    intro f hf hf0
    have hN : 0 < ‖toL2 f‖ ^ 2 := by
      have := norm_pos_iff.2 (toL2_ne_zero hf0); positivity
    have h := lt_of_lt_of_le hr2 (iInf_le_of_le f (iInf_le_of_le hf (iInf_le _ hf0)))
    rw [rayleighH1, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at h
    have h1 : energyH1 V f / ‖toL2 f‖ ^ 2 < -(r' : ℝ) := by linarith [h.1]
    rw [div_lt_iff₀ hN] at h1
    linarith
  -- coercivity of `toL2` on `F`
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith
    ((toL2 : H1 →L[ℝ] Lp ℝ 2 (volume : Measure Plane)).toLinearMap ∘ₗ F.subtype)
    (by
      rw [LinearMap.ker_eq_bot]
      exact toL2_injective.comp (Submodule.injective_subtype F))
  have hKf : ∀ f : F, ‖(f : H1)‖ ≤ K * ‖toL2 f‖ := fun f => by
    have := hK.le_mul_dist f 0
    simpa [dist_eq_norm] using this
  -- the quadratic form `q_V + r ‖·‖²`
  set B : H1 →L[ℝ] H1 →L[ℝ] ℝ := innerU √(r : ℝ) - formV V with hB
  have hBf : ∀ f, B f f = energyH1 V f + r * ‖toL2 f‖ ^ 2 := fun f => by
    rw [hB, sub_apply, sub_apply, innerU_self, Real.sq_sqrt r.coe_nonneg, energyH1]
    ring
  set δ : ℝ := (r' - r) / (K : ℝ) ^ 2 with hδ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  set ε : ℝ := min 1 (δ / (2 * (3 * ‖B‖ + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ0 (by positivity))
  obtain ⟨T, hTrange, hT⟩ := exists_approx F hε0
  have hneg : ∀ f : F, f ≠ 0 → B (T f) (T f) < 0 := by
    intro f hf0
    have hf0' : (f : H1) ≠ 0 := fun h => hf0 (Subtype.ext h)
    have h1 := hF f f.2 hf0'
    have hpos : 0 < ‖(f : H1)‖ := norm_pos_iff.2 hf0'
    have hN : ‖(f : H1)‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖toL2 f‖ ^ 2 := by
      have := hKf f
      calc ‖(f : H1)‖ ^ 2 ≤ (K * ‖toL2 f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = _ := by ring
    have hBff : B f f ≤ -δ * ‖(f : H1)‖ ^ 2 := by
      rw [hBf]
      have : δ * ‖(f : H1)‖ ^ 2 ≤ (r' - r) * ‖toL2 f‖ ^ 2 := by
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖toL2 (f : H1)‖]
      nlinarith
    have hTf : ‖T f‖ ≤ 2 * ‖(f : H1)‖ := by
      have := hT f
      have h2 : ‖T f‖ ≤ ‖T f - f‖ + ‖(f : H1)‖ := by
        have := norm_le_insert' (T f) (f : H1); linarith
      have : ε ≤ 1 := min_le_left _ _
      nlinarith [norm_nonneg (f : H1)]
    have hpert := quad_sub_le B f (T f)
    have hε1 : ε * (3 * ‖B‖ + 1) ≤ δ / 2 := by
      have := min_le_right 1 (δ / (2 * (3 * ‖B‖ + 1)))
      rw [← hε] at this
      calc ε * (3 * ‖B‖ + 1) ≤ δ / (2 * (3 * ‖B‖ + 1)) * (3 * ‖B‖ + 1) := by gcongr
        _ = δ / 2 := by field_simp
    have hdiff : B (T f) (T f) - B f f ≤ ‖B‖ * (ε * ‖(f : H1)‖) * (3 * ‖(f : H1)‖) := by
      refine (le_abs_self _).trans (hpert.trans ?_)
      gcongr
      · exact hT f
      · linarith
    have key : 3 * ‖B‖ * ε ≤ δ / 2 := by nlinarith
    have hx : 0 < ‖(f : H1)‖ ^ 2 := by positivity
    have e : ‖B‖ * (ε * ‖(f : H1)‖) * (3 * ‖(f : H1)‖) = (3 * ‖B‖ * ε) * ‖(f : H1)‖ ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right key hx.le]
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra h0
    have := hneg f h0
    rw [hf, map_zero] at this
    exact lt_irrefl _ this
  have hGr : LinearMap.range T ≤ LinearMap.range ofTest := by
    rintro _ ⟨f, rfl⟩; exact hTrange f
  have hGrank : Module.finrank ℝ (LinearMap.range T) = j := by
    rw [LinearMap.finrank_range_of_inj hTinj, hrank]
  refine le_trans ?_ (iInf_le_kSq_of_le_range hγ hV hGr hGrank)
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hg0 => ?_
  obtain ⟨f, rfl⟩ := hg
  have hf0 : f ≠ 0 := by rintro rfl; exact hg0 (map_zero T)
  have h := hneg f hf0
  rw [hBf] at h
  have hN : 0 < ‖toL2 (T f)‖ ^ 2 := by
    have := norm_pos_iff.2 (toL2_ne_zero hg0); positivity
  rw [rayleighH1, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have : energyH1 V (T f) / ‖toL2 (T f)‖ ^ 2 ≤ -(r : ℝ) := by
    rw [div_le_iff₀ hN]; linarith
  linarith

theorem potentialNorm_ne_top {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) :
    potentialNorm γ V ≠ ⊤ := by
  have h := hV.2.2.1.eLpNorm_lt_top
  have hp0 : ENNReal.ofReal (1 + γ) ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hV.1.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith)] at h
  have h' := (ENNReal.rpow_lt_top_iff_of_pos (by simp; linarith)).1 h
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h')
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_of_nonneg (hV.2.1 x), ENNReal.ofReal_rpow_of_nonneg (hV.2.1 x) (by linarith)]

/-- `k_j² < ∞` for admissible `V` and `j ≥ 1`. -/
theorem kSq_ne_top {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) {j : ℕ}
    (hj : 1 ≤ j) : kSq V j ≠ ⊤ := by
  obtain ⟨C, hC, hCf⟩ := exists_kSq_rpow_le hγ
  have h := hCf V hV.1 hV.2.1 j hj
  have hfin : kSq V j ^ γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (potentialNorm_ne_top hγ hV)) h
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hγ] at hfin
  exact hfin rfl

end LTFixedRank
