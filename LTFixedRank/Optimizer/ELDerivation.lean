import LTFixedRank.Optimizer.FirstVariation

/-!
# The Euler–Lagrange equation from the first variation

Fix an admissible `V` attaining `L_N`, with `L²`-orthonormal eigenfunctions `e₁, …, e_N` at levels
`-κᵢ²`, `κᵢ > 0`, and `∑ κᵢ^{2γ} = L_N ∫ V^p`. With `ρ = ∑ᵢ (κᵢ²)^{γ-1} eᵢ²`:

* two-sided variations `V ↦ V(1 + εφ)`, `|φ| ≤ 1`, give `∫ V φ (γ ρ - p L_N V^γ) = 0`
  (`integral_mul_elDefect_eq_zero`), hence `p L_N V^γ = γ ρ` a.e. on `{V > 0}`;
* one-sided variations `V ↦ V + ε 1_S`, `ε ≥ 0`, `S ⊆ {V = 0}` bounded, give `∫_S ρ ≤ 0`, hence
  `ρ = 0` a.e. on `{V = 0}` (`ae_density_eq_zero`).

Together: `V^γ = γ/(p L_N) ρ` a.e. (`ae_rpow_eq_density`), for every orthonormal choice of the
eigenfunctions.
-/

open MeasureTheory Filter Topology Matrix Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {N : ℕ} {γ : ℝ} {V : Plane → ℝ}

theorem integrable_potRpow (hγ : 0 < γ) (hV : Admissible γ V) :
    Integrable (fun x => V x ^ (1 + γ)) := by
  refine ⟨(hV.1.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => Real.rpow_nonneg (hV.2.1 x) _)]
  exact lt_top_iff_ne_top.2 (potentialNorm_ne_top hγ hV)

theorem toReal_potentialNorm {W : Plane → ℝ} (hW0 : ∀ x, 0 ≤ W x) (hWm : Measurable W) :
    (potentialNorm γ W).toReal = ∫ x, W x ^ (1 + γ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (hW0 x) _) (hWm.pow_const _).aestronglyMeasurable]
  rfl

/-- `ε ↦ ∫ V^p (1 + εφ)^p` has derivative `p ∫ V^p φ` at `0`, for `|φ| ≤ 1`. -/
theorem hasDerivAt_integral_rpow_mul (hγ : 0 < γ) (hV : Admissible γ V) {φ : Plane → ℝ}
    (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    HasDerivAt (fun ε : ℝ => ∫ x, V x ^ (1 + γ) * (1 + ε * φ x) ^ (1 + γ))
      ((1 + γ) * ∫ x, V x ^ (1 + γ) * φ x) 0 := by
  set P := 1 + γ
  have hI := integrable_potRpow hγ hV
  have hbase : ∀ x, ∀ ε ∈ ball (0 : ℝ) (1 / 2), 1 / 2 ≤ 1 + ε * φ x ∧ 1 + ε * φ x ≤ 2 := by
    intro x ε hε
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have h1 : |ε * φ x| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [hφ1 x, abs_nonneg ε, abs_nonneg (φ x)]
    constructor <;> linarith [abs_le.1 h1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun ε x => V x ^ P * (1 + ε * φ x) ^ P)
    (F' := fun ε x => V x ^ P * (φ x * P * (1 + ε * φ x) ^ (P - 1)))
    (bound := fun x => V x ^ P * (P * 2 ^ (P - 1)))
    (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    (Eventually.of_forall fun ε => ((hV.1.pow_const P).mul
      ((measurable_const.add (measurable_const.mul hφ)).pow_const P)).aestronglyMeasurable)
    (hI.congr (Eventually.of_forall fun x => by simp [P]))
    ((hV.1.pow_const P).mul ((hφ.mul measurable_const).mul
      ((measurable_const.add (measurable_const.mul hφ)).pow_const _))).aestronglyMeasurable
    (Eventually.of_forall fun x ε hε => by
      obtain ⟨h1, h2⟩ := hbase x ε hε
      have hP : 0 ≤ P - 1 := by simp [P]; linarith
      have hp : 0 < P := by simp [P]; linarith
      have hVP : 0 ≤ V x ^ P := Real.rpow_nonneg (hV.2.1 x) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hVP]
      refine mul_le_mul_of_nonneg_left ?_ hVP
      rw [abs_mul, abs_mul, abs_of_pos hp,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have h3 : (1 + ε * φ x) ^ (P - 1) ≤ 2 ^ (P - 1) :=
        Real.rpow_le_rpow (by linarith) h2 hP
      have h4 := hφ1 x
      have h5 : 0 ≤ (1 + ε * φ x) ^ (P - 1) := Real.rpow_nonneg (by linarith) _
      calc |φ x| * P * (1 + ε * φ x) ^ (P - 1) ≤ 1 * P * 2 ^ (P - 1) := by gcongr
        _ = P * 2 ^ (P - 1) := by ring)
    (hI.mul_const _)
    (Eventually.of_forall fun x ε hε => by
      obtain ⟨h1, -⟩ := hbase x ε hε
      have hd : HasDerivAt (fun ε : ℝ => 1 + ε * φ x) (φ x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (φ x)).const_add 1
      exact (hd.rpow_const (p := P) (Or.inl (by linarith))).const_mul _)
  convert key.2 using 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Real.one_rpow, mul_one]
  ring

/-! ### The setting -/

/-- The density `ρ = ∑ᵢ (κᵢ²)^{γ-1} eᵢ²`. -/
def elDensity (γ : ℝ) (e : Fin N → H1) (κ : Fin N → ℝ) (x : Plane) : ℝ :=
  ∑ i, (κ i ^ 2) ^ (γ - 1) * (toL2 (e i) x * toL2 (e i) x)

theorem elDensity_nonneg (γ : ℝ) (e : Fin N → H1) (κ : Fin N → ℝ) (x : Plane) :
    0 ≤ elDensity γ e κ x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (mul_self_nonneg _)

theorem measurable_elDensity (γ : ℝ) (e : Fin N → H1) (κ : Fin N → ℝ) :
    Measurable (elDensity γ e κ) := by
  unfold elDensity
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  exact (Lp.stronglyMeasurable _).measurable.mul (Lp.stronglyMeasurable _).measurable

/-- `γ ρ - p L V^γ`. -/
def elDefect (γ : ℝ) (Lr : ℝ) (V : Plane → ℝ) (e : Fin N → H1) (κ : Fin N → ℝ) (x : Plane) : ℝ :=
  γ * elDensity γ e κ x - Lr * (1 + γ) * V x ^ γ

/-- The integral of `h ρ` as the trace `∑ (κᵢ²)^{γ-1} Hᵢᵢ`. -/
theorem integral_mul_elDensity {h : Plane → ℝ} (hh : FormBounded h) (e : Fin N → H1)
    (κ : Fin N → ℝ) :
    ∫ x, h x * elDensity γ e κ x = ∑ i, (κ i ^ 2) ^ (γ - 1) * potMatrix h e i i := by
  simp only [potMatrix, formV_apply hh, elDensity, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => ((hh.1 (e i) (e i)).const_mul ((κ i ^ 2) ^ (γ - 1))).congr
    (Eventually.of_forall fun x => by simp only; ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

theorem integrable_mul_elDensity {h : Plane → ℝ} (hh : FormBounded h) (e : Fin N → H1)
    (κ : Fin N → ℝ) : Integrable fun x => h x * elDensity γ e κ x := by
  simp only [elDensity, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ =>
    ((hh.1 (e i) (e i)).const_mul ((κ i ^ 2) ^ (γ - 1))).congr
      (Eventually.of_forall fun x => by simp only; ring)

section variation

variable (hγ : 0 < γ) (hV : Admissible γ V) {e : Fin N → H1}
  (he : Orthonormal ℝ fun i => toL2 (e i)) {κ : Fin N → ℝ}
  (hκ : ∀ i, IsEigenfunction V (κ i) (e i)) (hκpos : ∀ i, 0 < κ i)
  (hbudget : ∑ i, (κ i ^ 2) ^ γ = (L N γ).toReal * (potentialNorm γ V).toReal)

include hγ hV he hκ hκpos hbudget

/-- Two-sided variations `V(1 + εφ)`: `γ ∑ (κᵢ²)^{γ-1} ∫ Vφ eᵢ² = p L ∫ V^p φ`. -/
theorem firstVariation_eq {φ : Plane → ℝ} (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    γ * ∑ i, (κ i ^ 2) ^ (γ - 1) * potMatrix (fun x => V x * φ x) e i i =
      (L N γ).toReal * ((1 + γ) * ∫ x, V x ^ (1 + γ) * φ x) := by
  set h : Plane → ℝ := fun x => V x * φ x
  have hhm : Measurable h := hV.1.mul hφ
  have hhp : MemLp h (ENNReal.ofReal (1 + γ)) :=
    hV.2.2.1.mono hhm.aestronglyMeasurable (Eventually.of_forall fun x => by
      simp only [h, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ1 x))
  obtain ⟨C, δ, hδ, hle⟩ := firstVariation_le hγ hV he hκ hκpos hhm hhp
  set ψ := pertLower (fun i => κ i ^ 2) (potMatrix h e) C γ
  have hψ : HasDerivAt ψ (γ * ∑ i, (κ i ^ 2) ^ (γ - 1) * potMatrix h e i i) 0 :=
    hasDerivAt_pertLower (fun i => pow_pos (hκpos i) 2) _ C γ
  set χ : ℝ → ℝ := fun ε => (L N γ).toReal * ∫ x, V x ^ (1 + γ) * (1 + ε * φ x) ^ (1 + γ)
  have hχ : HasDerivAt χ ((L N γ).toReal * ((1 + γ) * ∫ x, V x ^ (1 + γ) * φ x)) 0 :=
    (hasDerivAt_integral_rpow_mul hγ hV hφ hφ1).const_mul _
  have hptw : ∀ ε x, (V + ε • h) x = V x * (1 + ε * φ x) := fun ε x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]; ring
  have hmax : IsLocalMax (fun ε => ψ ε - χ ε) 0 := by
    have hmem : ball (0 : ℝ) (min δ (1 / 2)) ∈ 𝓝 (0 : ℝ) :=
      ball_mem_nhds 0 (lt_min hδ (by norm_num))
    filter_upwards [hmem] with ε hε
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have hεδ : |ε| < δ := lt_of_lt_of_le hε (min_le_left _ _)
    have hε2 : |ε| < 1 / 2 := lt_of_lt_of_le hε (min_le_right _ _)
    have hpos : ∀ x, 0 < 1 + ε * φ x := fun x => by
      have : |ε * φ x| < 1 / 2 := by
        rw [abs_mul]; nlinarith [hφ1 x, abs_nonneg ε, abs_nonneg (φ x)]
      linarith [abs_lt.1 this]
    have hW0 : ∀ x, 0 ≤ (V + ε • h) x := fun x => by
      rw [hptw]; exact mul_nonneg (hV.2.1 x) (hpos x).le
    have hWm : Measurable (V + ε • h) := hV.1.add (hhm.const_smul ε)
    have hW : Admissible γ (V + ε • h) := by
      refine ⟨hWm, hW0, hV.2.2.1.add (hhp.const_smul ε), fun h0 => hV.2.2.2 ?_⟩
      filter_upwards [h0] with x hx
      rw [hptw, Pi.zero_apply] at hx
      simpa [(hpos x).ne'] using hx
    have h1 := hle ε hεδ hW
    have h2 : (potentialNorm γ (V + ε • h)).toReal =
        ∫ x, V x ^ (1 + γ) * (1 + ε * φ x) ^ (1 + γ) := by
      rw [toReal_potentialNorm hW0 hWm]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        show (V + ε • h) x ^ (1 + γ) = _
        rw [hptw, Real.mul_rpow (hV.2.1 x) (hpos x).le])
    have h3 : ψ 0 = χ 0 := by
      simp only [ψ, χ, pertLower_zero (fun i => pow_pos (hκpos i) 2), hbudget, zero_mul,
        add_zero, Real.one_rpow, mul_one, toReal_potentialNorm hV.2.1 hV.1]
    show ψ ε - χ ε ≤ ψ 0 - χ 0
    rw [h3, sub_self, sub_nonpos]
    rw [h2] at h1
    exact h1
  have := hmax.hasDerivAt_eq_zero (hψ.sub hχ)
  linarith

/-- `∫ V φ (γ ρ - p L V^γ) = 0` for measurable `|φ| ≤ 1`. -/
theorem integral_mul_elDefect_eq_zero {φ : Plane → ℝ} (hφ : Measurable φ)
    (hφ1 : ∀ x, |φ x| ≤ 1) :
    Integrable (fun x => V x * φ x * elDefect γ (L N γ).toReal V e κ x) ∧
      ∫ x, V x * φ x * elDefect γ (L N γ).toReal V e κ x = 0 := by
  set h : Plane → ℝ := fun x => V x * φ x
  have hhm : Measurable h := hV.1.mul hφ
  have hhp : MemLp h (ENNReal.ofReal (1 + γ)) :=
    hV.2.2.1.mono hhm.aestronglyMeasurable (Eventually.of_forall fun x => by
      simp only [h, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ1 x))
  have hFh := formBounded_of_memLp hγ hhm hhp
  have hI := integrable_potRpow hγ hV
  have hIφ : Integrable fun x => V x ^ (1 + γ) * φ x :=
    hI.mul_of_top_left (memLp_top_of_bound hφ.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hφ1 x)) |>.congr
      (Eventually.of_forall fun x => rfl)
  have hptw : ∀ x, V x * φ x * elDefect γ (L N γ).toReal V e κ x =
      γ * (h x * elDensity γ e κ x) - (L N γ).toReal * (1 + γ) * (V x ^ (1 + γ) * φ x) := by
    intro x
    have : V x ^ (1 + γ) = V x * V x ^ γ := by
      rw [Real.rpow_add' (hV.2.1 x) (by linarith), Real.rpow_one]
    simp only [elDefect, h, this]; ring
  have hint : Integrable fun x => V x * φ x * elDefect γ (L N γ).toReal V e κ x :=
    (((integrable_mul_elDensity hFh e κ).const_mul γ).sub
      (hIφ.const_mul ((L N γ).toReal * (1 + γ)))).congr
      (Eventually.of_forall fun x => (hptw x).symm)
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hptw),
    integral_sub ((integrable_mul_elDensity hFh e κ).const_mul γ)
      (hIφ.const_mul ((L N γ).toReal * (1 + γ))),
    integral_const_mul, integral_const_mul, integral_mul_elDensity hFh,
    firstVariation_eq hγ hV he hκ hκpos hbudget hφ hφ1]
  ring

/-- `p L V^γ = γ ρ` a.e. on `{V > 0}`. -/
theorem ae_elDefect_eq_zero :
    ∀ᵐ x ∂volume, 0 < V x → elDefect γ (L N γ).toReal V e κ x = 0 := by
  set g := elDefect γ (L N γ).toReal V e κ
  have hgm : Measurable g :=
    (measurable_const.mul (measurable_elDensity γ e κ)).sub
      (measurable_const.mul (hV.1.pow_const γ))
  set φ : Plane → ℝ := fun x => if 0 ≤ g x then 1 else -1
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const hgm) measurable_const measurable_const
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => by simp only [φ]; split_ifs <;> simp
  obtain ⟨hint, h0⟩ := integral_mul_elDefect_eq_zero hγ hV he hκ hκpos hbudget hφ hφ1
  have habs : ∀ x, V x * φ x * g x = V x * |g x| := fun x => by
    simp only [φ]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hnn : 0 ≤ fun x => V x * φ x * elDefect γ (L N γ).toReal V e κ x := fun x => by
    show 0 ≤ V x * φ x * g x
    rw [habs]; exact mul_nonneg (hV.2.1 x) (abs_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg hnn hint).1 h0
  filter_upwards [hz] with x hx hVx
  change V x * φ x * g x = 0 at hx
  rw [habs] at hx
  exact abs_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left hVx.ne')

/-- One-sided variations `V + ε 1_S` with `S ⊆ {V = 0}` bounded: `∫_S ρ ≤ 0`. -/
theorem trace_indicator_nonpos {S : Set Plane} (hS : MeasurableSet S) (hSV : ∀ x ∈ S, V x = 0)
    (hSfin : volume S ≠ ⊤) :
    ∑ i, (κ i ^ 2) ^ (γ - 1) * potMatrix (S.indicator fun _ => (1 : ℝ)) e i i ≤ 0 := by
  set h : Plane → ℝ := S.indicator fun _ => (1 : ℝ)
  have hhm : Measurable h := measurable_const.indicator hS
  have hhp : MemLp h (ENNReal.ofReal (1 + γ)) :=
    memLp_indicator_const _ hS.nullMeasurableSet 1 (Or.inr hSfin)
  obtain ⟨C, δ, hδ, hle⟩ := firstVariation_le hγ hV he hκ hκpos hhm hhp
  set ψ := pertLower (fun i => κ i ^ 2) (potMatrix h e) C γ
  have hψ : HasDerivAt ψ (γ * ∑ i, (κ i ^ 2) ^ (γ - 1) * potMatrix h e i i) 0 :=
    hasDerivAt_pertLower (fun i => pow_pos (hκpos i) 2) _ C γ
  have hI := integrable_potRpow hγ hV
  set m := volume.real S
  have hP : 1 < 1 + γ := by linarith
  have hbound : ∀ ε, 0 < ε → ε < δ →
      ψ ε - ψ 0 ≤ (L N γ).toReal * m * ε ^ (1 + γ) := by
    intro ε hε0 hεδ
    have hW0 : ∀ x, 0 ≤ (V + ε • h) x := fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
      exact add_nonneg (hV.2.1 x) (mul_nonneg hε0.le (Set.indicator_nonneg (fun _ _ => zero_le_one) x))
    have hWm : Measurable (V + ε • h) := hV.1.add (hhm.const_smul ε)
    have hW : Admissible γ (V + ε • h) := by
      refine ⟨hWm, hW0, hV.2.2.1.add (hhp.const_smul ε), fun h0 => hV.2.2.2 ?_⟩
      filter_upwards [h0] with x hx
      have h1 : V x ≤ (V + ε • h) x := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
        linarith [mul_nonneg hε0.le (Set.indicator_nonneg (fun _ _ => zero_le_one) x : 0 ≤ h x)]
      rw [hx] at h1
      exact le_antisymm h1 (hV.2.1 x)
    have hptw : ∀ x, (V + ε • h) x ^ (1 + γ) =
        V x ^ (1 + γ) + S.indicator (fun _ => ε ^ (1 + γ)) x := fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hSV x hx, mul_one, zero_add,
          Real.zero_rpow (by linarith), zero_add]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, add_zero, add_zero]
    have h2 : (potentialNorm γ (V + ε • h)).toReal = (∫ x, V x ^ (1 + γ)) + m * ε ^ (1 + γ) := by
      rw [toReal_potentialNorm hW0 hWm, integral_congr_ae (Eventually.of_forall hptw),
        integral_add hI ((integrable_indicator_iff hS).2 (integrableOn_const hSfin)),
        integral_indicator_const _ hS, smul_eq_mul]
    have h1 := hle ε (by rw [abs_of_pos hε0]; exact hεδ) hW
    have h3 : ψ 0 = (L N γ).toReal * ∫ x, V x ^ (1 + γ) := by
      simp only [ψ, pertLower_zero (fun i => pow_pos (hκpos i) 2), hbudget,
        toReal_potentialNorm hV.2.1 hV.1]
    rw [h2, mul_add] at h1
    rw [h3]; linarith
  have hslope := hψ.tendsto_slope_zero_right
  have hlim : Tendsto (fun t : ℝ => (L N γ).toReal * m * t ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (L N γ).toReal * m * t ^ γ) (𝓝 0)
        (𝓝 ((L N γ).toReal * m * 0 ^ γ)) :=
      ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto).const_mul _
    rw [Real.zero_rpow hγ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle0 : γ * ∑ i, (κ i ^ 2) ^ (γ - 1) * potMatrix h e i i ≤ 0 := by
    refine le_of_tendsto_of_tendsto hslope hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    simp only [zero_add, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1]
    have e1 : t ^ (1 + γ) = t * t ^ γ := by
      rw [add_comm, Real.rpow_add_one ht.1.ne']; ring
    have := hbound t ht.1 ht.2
    rw [e1] at this
    linarith
  by_contra hc
  push Not at hc
  have := mul_pos hγ hc
  linarith

/-- `ρ = 0` a.e. on `{V = 0}`. -/
theorem ae_elDensity_eq_zero : ∀ᵐ x ∂volume, V x = 0 → elDensity γ e κ x = 0 := by
  have hR : ∀ R : ℕ, ∀ᵐ x ∂volume,
      x ∈ {y | V y = 0} ∩ ball (0 : Plane) R → elDensity γ e κ x = 0 := by
    intro R
    set S := {y | V y = 0} ∩ ball (0 : Plane) R
    have hS : MeasurableSet S := (hV.1 (measurableSet_singleton 0)).inter measurableSet_ball
    have hSfin : volume S ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have h1 := trace_indicator_nonpos hγ hV he hκ hκpos hbudget hS (fun x hx => hx.1) hSfin
    set h : Plane → ℝ := S.indicator fun _ => (1 : ℝ)
    have hFh := formBounded_of_memLp hγ (measurable_const.indicator hS)
      (memLp_indicator_const _ hS.nullMeasurableSet (1 : ℝ) (Or.inr hSfin))
    rw [← integral_mul_elDensity hFh] at h1
    have hnn : 0 ≤ fun x => h x * elDensity γ e κ x := fun x =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (elDensity_nonneg _ _ _ _)
    have hz := (integral_eq_zero_iff_of_nonneg hnn (integrable_mul_elDensity hFh e κ)).1
      (le_antisymm h1 (integral_nonneg hnn))
    filter_upwards [hz] with x hx hxS
    have h1x : h x = 1 := Set.indicator_of_mem hxS _
    have := hx
    simp only [Pi.zero_apply, h1x, one_mul] at this
    exact this
  rw [← ae_all_iff] at hR
  filter_upwards [hR] with x hx hVx
  obtain ⟨R, hRx⟩ := exists_nat_gt ‖x‖
  exact hx R ⟨hVx, mem_ball_zero_iff.2 hRx⟩

/-- **(EL)**: `V^γ = γ/(p L_N) ∑ᵢ (κᵢ²)^{γ-1} eᵢ²` a.e. -/
theorem ae_rpow_eq_elDensity (hL : 0 < (L N γ).toReal) :
    ∀ᵐ x ∂volume, V x ^ γ = γ / ((1 + γ) * (L N γ).toReal) * elDensity γ e κ x := by
  filter_upwards [ae_elDefect_eq_zero hγ hV he hκ hκpos hbudget,
    ae_elDensity_eq_zero hγ hV he hκ hκpos hbudget] with x h1 h2
  rcases (hV.2.1 x).lt_or_eq with hpos | h0
  · have := h1 hpos
    unfold elDefect at this
    have h1γ : 0 < 1 + γ := by linarith
    field_simp
    linarith
  · rw [← h0, Real.zero_rpow hγ.ne', h2 h0.symm, mul_zero]

end variation

end LTFixedRank
