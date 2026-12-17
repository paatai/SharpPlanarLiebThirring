import LTSmallExp.Local.Matrix.Endpoint
import LTSmallExp.Local.Matrix.Iteration.Counts
import LTSmallExp.Local.Matrix.Iteration.Quantities
import LTSmallExp.Local.Matrix.Iteration.Asymp

/-!
# The interior of the deleted disk (paper, lines 785–788)

Blueprint `local-iteration.md` §5, step 3.

* `endpoint_damped_of_sep`: (endpoint) with the damping term, under the hypotheses of Lemma
  `trace` themselves (the clipping level `U` need not dominate `|log k₀|`; it suffices that there
  is no clipping at `a = log k₀`);
* `markMat_submatrix`: `M(k)_I` is the matrix of the restricted data;
* `interior_damped_le`: for a collection `I` of sites, with `U = 30T` and the raised marks `s̄_i` at
  `a = log k₀`,
  `|I| k₀^r + ∫_{(k₀,1]} n₊ M_I d(k^r) + (cg/T) P(I) ≤ Σ_I e^{r s̄_i} + r k₀^r tr M̄_I(k₀)₋`:
  the separation condition of Lemma `trace` holds since `s̄_i ≥ -20T`, there is no clipping since
  `s̄_i - log k₀ ≥ 5T`, and `n₊ M_I ≤ n₊ M̄_I` since the marks were raised.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace LTSmallExp.Local

open LTSmallExp.Trace
open LTFixedRank.Exps (r)

/-- (endpoint) with the damping term, under the hypotheses of Lemma `trace`. -/
theorem endpoint_damped_of_sep : ∃ U₀ c ε₀ : ℝ, 0 < U₀ ∧ 0 < c ∧ 0 < ε₀ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Plane), Function.Injective x →
      ∀ (s : ι → ℝ) (a r U : ℝ), U₀ ≤ U →
      (∀ i j, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖x i - x j‖) ≤ U) →
      (∀ i, -(2 * U) ≤ s i - a) → a ≤ 0 → 0 ≤ r → r * U ≤ ε₀ →
      (Fintype.card ι : ℝ) * Real.exp (r * a) +
          (∫ z in a..0, r * Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) +
          c / U * (r * ∫ z in Ioi a, Real.exp (r * z) * traceGap U s x z) ≤
        ∑ i, Real.exp (r * s i) + r * Real.exp (r * a) * negTrace (markMatrix s x a) := by
  obtain ⟨U₀, c, ε₀, hU₀, hc, hε₀, H⟩ := lemma_trace.{0}
  refine ⟨U₀, c, ε₀, hU₀, hc, hε₀, ?_⟩
  intro ι _ _ x hx s a r U hU₀U hsepU hclip ha hr hrU
  obtain ⟨-, -, hint⟩ := H x hx s U r hU₀U hsepU hrU
  obtain ⟨hIH, hIN, hdamp⟩ := hint a
  have hHa := traceGap_eq_negTrace U s x hclip
  rcases hr.lt_or_eq with hr | hr
  swap
  · subst hr
    simp
  have hIM := integrableOn_exp_mul_markCount r a s
  have hIP : IntegrableOn
      (fun z => Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) (Ioi a) := by
    refine (hIN.add hIM).congr_fun (fun z _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have hsplit : ∫ z in Ioi a, Real.exp (r * z) *
        (((posIndex (markMatrix s x z)).toNat : ℝ) - markCount s z) =
      (∫ z in Ioi a, Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) -
        ∫ z in Ioi a, Real.exp (r * z) * (markCount s z : ℝ) := by
    simp_rw [mul_sub]
    exact integral_sub hIP hIM
  have hlow : ∫ z in a..0, r * Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ) ≤
      r * ∫ z in Ioi a, Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ) := by
    rw [intervalIntegral.integral_of_le ha, ← integral_const_mul]
    simp_rw [mul_assoc]
    exact setIntegral_mono_set (hIP.const_mul r)
      (ae_of_all _ fun z => mul_nonneg hr.le (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))
      Ioc_subset_Ioi_self.eventuallySubset
  have hcount := mul_integral_exp_mul_markCount hr a s
  rw [hsplit, hHa] at hdamp
  have hterm : ∑ i, Real.exp (r * max a (s i)) -
      r * Real.exp (r * a) * ∑ i, max (a - s i) 0 ≤ ∑ i, Real.exp (r * s i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => exp_max_sub_le r a (s i)
  have hcard : (Fintype.card ι : ℝ) * Real.exp (r * a) = ∑ _i : ι, Real.exp (r * a) := by
    simp
  rw [Finset.sum_sub_distrib] at hcount
  have h1 : r * (∫ z in Ioi a, Real.exp (r * z) * ((posIndex (markMatrix s x z)).toNat : ℝ)) -
      r * (∫ z in Ioi a, Real.exp (r * z) * (markCount s z : ℝ)) ≤
      r * Real.exp (r * a) * negTrace (markMatrix s x a) -
        r * Real.exp (r * a) * ∑ i, max (a - s i) 0 -
        c / U * (r * ∫ z in Ioi a, Real.exp (r * z) * traceGap U s x z) := by
    have h := mul_le_mul_of_nonneg_left hdamp hr.le
    linarith
  linarith

section Restrict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `M(k)_I` is the matrix of the marks and points restricted to `I`. -/
theorem markMat_submatrix (s : ι → ℝ) (x : ι → Plane) (k : ℝ) (I : Finset ι) :
    (markMat s x k).submatrix (Subtype.val : I → ι) Subtype.val =
      markMat (fun i : I => s i) (fun i : I => x i) k := by
  ext i j
  simp only [Matrix.submatrix_apply, markMat, Trace.markMatrix, Trace.yukawaMatrix,
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
    simp [hij, this]

omit [Fintype ι] in
/-- Raising the marks: `n₊(M_I(k)) ≤ n₊(M̄_I(k))` for marks `s ≤ s'`. -/
theorem subIdx_le_posIdx_restrict {s s' : ι → ℝ} (hss' : ∀ i, s i ≤ s' i) (x : ι → Plane)
    (k : ℝ) (I : Finset ι) :
    subIdx (markMat s x k) I ≤ posIdx (markMat (fun i : I => s' i) (fun i : I => x i) k) := by
  rw [← markMat_submatrix]
  exact subIdx_markMat_mono hss' x k I

end Restrict

variable {m : ℕ}

/-- **The interior** (lines 785–788): (endpoint) for the sites `I` with the raised marks
`s̄_i = max(σ_i, -20T)`, clipping level `30T` and `a = log k₀ = -25T`, keeping the damping term. -/
theorem interior_damped_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ,
    ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ I : Finset (Fin m),
          (I.card : ℝ) * Real.exp (-(25 * Scales.T g)) ^ r g +
              dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) I)
                (Real.exp (-(25 * Scales.T g))) 1 +
              c * g / Scales.T g * excessInt g b Z x I ≤
            ∑ i ∈ I, Real.exp (r g * raisedMark g b Z x i) +
              r g * Real.exp (-(25 * Scales.T g)) ^ r g *
                negTrace (markMat (fun i : I => raisedMark g b Z x i) (fun i : I => x i)
                  (Real.exp (-(25 * Scales.T g)))) := by
  intro b csep hb hcsep
  obtain ⟨U₀, c, ε₀, hU₀, hc, hε₀, H⟩ := endpoint_damped_of_sep
  refine ⟨c / 15, by positivity, fun ν => ?_⟩
  set L := max 0 (Real.log (1 / csep)) with hL
  filter_upwards [Scales.tendsto_T.eventually_ge_atTop (max 1 ((U₀ + L) / 10)),
    eventually_g_mul_T_pow_le (k := 1) (by norm_num) (by positivity : 0 < ε₀ / 60),
    self_mem_nhdsWithin] with g hT hgT (hg : 0 < g) n Cs lam ε Z m x HH I
  set T := Scales.T g with hTdef
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTU : U₀ + L ≤ 10 * T := by
    have := (le_max_right 1 ((U₀ + L) / 10)).trans hT
    linarith
  rw [pow_one] at hgT
  set k₀ := Real.exp (-(25 * T)) with hk₀
  have hk₀pos : 0 < k₀ := Real.exp_pos _
  have hk₀1 : k₀ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hlogk₀ : Real.log k₀ = -(25 * T) := Real.log_exp _
  set s : I → ℝ := fun i => raisedMark g b Z x i with hs
  set y : I → Plane := fun i => x i with hy
  have hx := HH.sites_injective hcsep
  have hyinj : Function.Injective y := fun i j h => Subtype.ext (hx h)
  have hs20 : ∀ i, -(20 * T) ≤ s i := fun i => le_max_right _ _
  have hsepU : ∀ i j, i ≠ j → U₀ + Real.log (Real.exp (-s i) / ‖y i - y j‖) ≤ 30 * T := by
    intro i j hij
    have hD : csep ≤ ‖y i - y j‖ := by
      rw [← dist_eq_norm]
      exact HH.cores.sep i j fun h => hij (Subtype.ext h)
    have hDpos : 0 < ‖y i - y j‖ := hcsep.trans_le hD
    rw [Real.log_div (Real.exp_pos _).ne' hDpos.ne', Real.log_exp]
    have h1 : -Real.log ‖y i - y j‖ ≤ Real.log (1 / csep) := by
      rw [one_div, Real.log_inv, neg_le_neg_iff]
      exact Real.log_le_log hcsep hD
    linarith [hs20 i, le_max_right 0 (Real.log (1 / csep))]
  have hclip : ∀ i, -(2 * (30 * T)) ≤ s i - -(25 * T) := fun i => by linarith [hs20 i]
  have hrpos : 0 < r g := LTFixedRank.Exps.r_pos hg
  have hrU : r g * (30 * T) ≤ ε₀ := by
    have : r g = 2 * g := rfl
    rw [this]
    linarith
  have h := H y hyinj s (-(25 * T)) (r g) (30 * T)
    (by have := le_max_left 0 (Real.log (1 / csep)); linarith) hsepU hclip (by linarith)
    hrpos.le hrU
  have hpow : k₀ ^ r g = Real.exp (r g * -(25 * T)) := by
    rw [Real.rpow_def_of_pos hk₀pos, hlogk₀, mul_comm]
  have hdkr : dkr (r g) (fun k => posIdx (markMat s y k)) k₀ 1 =
      ∫ z in -(25 * T)..0, r g * Real.exp (r g * z) *
        ((posIndex (markMatrix s y z)).toNat : ℝ) := by
    rw [dkr_eq_integral (r g) _ hk₀pos hk₀1, hlogk₀]
    simp only [posIdx, markMat, Real.log_exp]
  have hmono : dkr (r g) (fun k => subIdx (markMat (markAt g b Z x) x k) I) k₀ 1 ≤
      dkr (r g) (fun k => posIdx (markMat s y k)) k₀ 1 := by
    have hmeas : Measurable fun k => posIdx (markMat s y k) := by
      simpa using measurable_posIdx_markMat s y (P := 0) (Matrix.isSymm_zero)
    have hint2 : IntegrableOn (fun k => posIdx (markMat s y k) * (r g * k ^ (r g - 1)))
        (Set.Ioc k₀ 1) := by
      refine integrableOn_dkr (M := I.card) hk₀pos hmeas fun k => ?_
      rw [abs_of_nonneg (posIdx_nonneg _)]
      have := posIdx_le_card (markMat_isHermitian s y k)
      rwa [Fintype.card_coe] at this
    refine setIntegral_mono_on (integrableOn_dkr_subIdx_markMat _ x I hk₀pos 1) hint2
      measurableSet_Ioc fun k hk => mul_le_mul_of_nonneg_right ?_
        (mul_nonneg hrpos.le (Real.rpow_nonneg (hk₀pos.trans hk.1).le _))
    exact subIdx_le_posIdx_restrict (fun i => le_max_left _ _) x k I
  have hneg : negTrace (markMatrix s y (-(25 * T))) = negTrace (markMat s y k₀) := by
    rw [markMat, hlogk₀]
  have hsum : ∑ i, Real.exp (r g * s i) = ∑ i ∈ I, Real.exp (r g * raisedMark g b Z x i) :=
    Finset.sum_coe_sort I fun i => Real.exp (r g * raisedMark g b Z x i)
  have hcard : (Fintype.card I : ℝ) = I.card := by rw [Fintype.card_coe]
  have hdamp : c / 15 * g / T * excessInt g b Z x I =
      c / (30 * T) * (r g * ∫ z in Ioi (-(25 * T)), Real.exp (r g * z) *
        traceGap (30 * T) s y z) := by
    have hT0 : T ≠ 0 := by linarith
    have hP : excessInt g b Z x I = ∫ z in Ioi (-(25 * T)), Real.exp (r g * z) *
        traceGap (30 * T) s y z := rfl
    rw [hP]
    set Q := ∫ z in Ioi (-(25 * T)), Real.exp (r g * z) * traceGap (30 * T) s y z
    have : r g = 2 * g := rfl
    rw [this]
    field_simp
    ring
  rw [← hdkr, ← hpow, hneg, hsum, hcard] at h
  rw [hdamp]
  linarith

end LTSmallExp.Local
