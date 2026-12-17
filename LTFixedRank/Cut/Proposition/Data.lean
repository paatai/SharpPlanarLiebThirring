import LTFixedRank.Cut.Proposition.Assignment
import LTFixedRank.Cut.Proposition.Shells

/-!
# Data of the simultaneous cut at one index, and its integral identities

`CutData m` collects, at one index of the sequence and in units of the next momentum, the
centres `x`, depths `T` (native momenta `s_i = e^{T_i}`), a common lower bound `Tm ≤ T_i`
(the paper's `T = min T_i`), the potential `V`, the protected sets `K`, the exponent `γ` and the
constant `L₁`. Derived objects: the assigned pieces `Z_i = V 1_{assignSet i}`, their native
rescalings `Z̄_i`, the outer shell of a component and its rescaled potential `W_f`.

`CutData.Hyp` are the per-index hypotheses of Proposition `cut`: depth bound, measurability,
protected sets in `B(x_i, A_i e^{-ν T_i})`, the pair dichotomy, and (farprice).
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank.Cut

/-- The price `L₁ ∫_E V^p` as an extended nonnegative real (no integrability side conditions). -/
def ePrice (L₁ γ : ℝ) (V : Plane → ℝ) (E : Set Plane) : ℝ≥0∞ :=
  ENNReal.ofReal L₁ * ∫⁻ x in E, ENNReal.ofReal (V x) ^ (1 + γ)

/-- Data of the cut at one index of the sequence. -/
structure CutData (m : ℕ) where
  x : Fin m → Plane
  T : Fin m → ℝ
  Tm : ℝ
  V : Plane → ℝ
  K : Fin m → Set Plane
  γ : ℝ
  L₁ : ℝ

namespace CutData

variable {m : ℕ} (D : CutData m) (θ σ : ℝ)

/-- The slowest centre of the component of `i`. -/
def c (i : Fin m) : Fin m := cen (edgeGraph D.x D.T θ σ) D.T i

/-- The union of the protected sets. -/
def Kall : Set Plane := ⋃ j, D.K j

/-- The cut domain `D`, union of the component discs. -/
def dom : Set Plane := cutDomain D.x D.T θ σ

/-- The price of a set. -/
def price (E : Set Plane) : ℝ≥0∞ := ePrice D.L₁ D.γ D.V E

/-- The assigned piece `Z_i = V 1_{assignSet i}`. -/
def Z (i : Fin m) : Plane → ℝ := (assignSet D.x D.T θ σ D.K i).indicator D.V

/-- `Z̄_i`, the piece in its native coordinates. -/
def Zbar (i : Fin m) : Plane → ℝ := rescale (nat_s D.T i) (D.x i) (D.Z θ σ i)

/-- The outer shell `{|X| ≥ S'_C/16}` of the component of `i`, minus the protected sets, in
physical coordinates. -/
def shellSet (i : Fin m) : Set Plane :=
  {y | y ∈ compDisc D.x D.T θ σ i \ D.Kall ∧
    5 * (m + 1) * Real.exp ((θ - σ) * D.T (D.c θ σ i)) ≤
      nat_s D.T (D.c θ σ i) * dist y (D.x (D.c θ σ i))}

/-- `W_f`, the potential on the outer shell in the slowest native units of the component. -/
def Wf (i : Fin m) : Plane → ℝ :=
  rescale (nat_s D.T (D.c θ σ i)) (D.x (D.c θ σ i)) ((D.shellSet θ σ i).indicator D.V)

/-- Per-index hypotheses of Proposition `cut`. -/
structure Hyp (ν C₁ C₂ : ℝ) : Prop where
  Tm_le : ∀ i, D.Tm ≤ D.T i
  V_meas : Measurable D.V
  V_nonneg : ∀ y, 0 ≤ D.V y
  K_meas : ∀ i, MeasurableSet (D.K i)
  K_sub : ∀ i, D.K i ⊆ ball (D.x i) (physA D.T θ i * Real.exp (-ν * D.T i))
  dich : PairDichotomy D.x D.T θ σ
  /-- (farprice): sets avoiding `K` on which all `r_j ≥ y₀ ≥ γ⁻²` have price
  `≤ C₁ + C₂ e^{rT - y₀/8}`. -/
  farprice : ∀ E, MeasurableSet E → Disjoint E D.Kall → ∀ y₀, D.γ⁻¹ ^ 2 ≤ y₀ →
    (∀ y ∈ E, ∀ j, y₀ ≤ natDist D.x D.T j y) →
    D.price E ≤ ENNReal.ofReal (C₁ + C₂ * Real.exp (2 * D.γ * D.Tm - y₀ / 8))

variable {D θ σ}

lemma measurable_rescale {f : Plane → ℝ} (hf : Measurable f) (s : ℝ) (a : Plane) :
    Measurable (rescale s a f) := by
  unfold rescale
  exact measurable_const.mul (hf.comp (measurable_const.add (measurable_const_smul _)))

lemma rescale_nonneg {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) (s : ℝ) (a X : Plane) :
    0 ≤ rescale s a f X := by
  unfold rescale; exact mul_nonneg (by positivity) (hf _)

/-- Rescaled `p`-th power integral of an indicator piece over a native set. -/
lemma lintegral_rescale_indicator {V : Plane → ℝ} {s : ℝ} (hs : 0 < s)
    (a : Plane) {q : ℝ} (hq : 0 < q) (A S S' : Set Plane) (hA : MeasurableSet A)
    (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hSS : ∀ X, X ∈ S ↔ a + s⁻¹ • X ∈ S') :
    ∫⁻ X in S, ENNReal.ofReal (rescale s a (A.indicator V) X) ^ q =
      ENNReal.ofReal (s ^ 2 * (s⁻¹ ^ 2) ^ q) * ∫⁻ x in A ∩ S', ENNReal.ofReal (V x) ^ q := by
  rw [← lintegral_indicator hS, lintegral_native_pow_indicator hs a _ hq.le S S' hSS,
    ← lintegral_indicator (hA.inter hS')]
  congr 2
  ext x
  by_cases h1 : x ∈ S' <;> by_cases h2 : x ∈ A <;>
    simp [Set.indicator, h1, h2, ENNReal.zero_rpow_of_pos hq]

lemma lintegral_rescale_indicator_univ {V : Plane → ℝ} {s : ℝ} (hs : 0 < s)
    (a : Plane) {q : ℝ} (hq : 0 < q) (A : Set Plane) (hA : MeasurableSet A) :
    ∫⁻ X, ENNReal.ofReal (rescale s a (A.indicator V) X) ^ q =
      ENNReal.ofReal (s ^ 2 * (s⁻¹ ^ 2) ^ q) * ∫⁻ x in A, ENNReal.ofReal (V x) ^ q := by
  have := lintegral_rescale_indicator (V := V) hs a hq A Set.univ Set.univ hA MeasurableSet.univ
    MeasurableSet.univ (by simp)
  simpa using this

/-- From a price bound to an integral bound. -/
lemma lintegral_le_of_ePrice {L₁ γ P : ℝ} (hL : 0 < L₁) {V : Plane → ℝ} {E : Set Plane}
    (h : ePrice L₁ γ V E ≤ ENNReal.ofReal P) :
    ∫⁻ x in E, ENNReal.ofReal (V x) ^ (1 + γ) ≤ ENNReal.ofReal (P / L₁) := by
  unfold ePrice at h
  rw [ENNReal.ofReal_div_of_pos hL, ENNReal.le_div_iff_mul_le (by simp [hL]) (by simp),
    mul_comm]
  exact h

/-- `eLpNorm` of a nonnegative function from its `p`-th power integral. -/
lemma eLpNorm_le_of_lintegral {f : Plane → ℝ} (hf : Measurable f) (hf0 : ∀ X, 0 ≤ f X)
    {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (h : ∫⁻ X, ENNReal.ofReal (f X) ^ p ≤ ENNReal.ofReal a) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (a ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have he : ∀ X, ‖f X‖ₑ = ENNReal.ofReal (f X) := fun X => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 X)]
  simp_rw [he]
  rw [← ENNReal.ofReal_rpow_of_nonneg ha (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

section deterministic

variable {ν C₁ C₂ : ℝ} (H : D.Hyp θ σ ν C₁ C₂)
include H

lemma measurableSet_piece (i : Fin m) : MeasurableSet (assignSet D.x D.T θ σ D.K i) :=
  measurableSet_assignSet H.K_meas i

lemma measurable_Z (i : Fin m) : Measurable (D.Z θ σ i) :=
  H.V_meas.indicator (measurableSet_piece H i)

lemma Z_nonneg (i : Fin m) (y : Plane) : 0 ≤ D.Z θ σ i y := by
  unfold Z Set.indicator; split_ifs <;> simp [H.V_nonneg]

lemma measurable_Zbar (i : Fin m) : Measurable (D.Zbar θ σ i) :=
  measurable_rescale (measurable_Z H i) _ _

lemma Zbar_nonneg (i : Fin m) (X : Plane) : 0 ≤ D.Zbar θ σ i X :=
  rescale_nonneg (Z_nonneg H i) _ _ _

/-- `∫ Z̄_i^p = e^{-rT_i} ∫_{piece} V^p`. -/
lemma lintegral_Zbar_pow (hγ : 0 < D.γ) (i : Fin m) :
    ∫⁻ X, ENNReal.ofReal (D.Zbar θ σ i X) ^ (1 + D.γ) =
      ENNReal.ofReal (Real.exp (-(2 * D.γ) * D.T i)) *
        ∫⁻ x in assignSet D.x D.T θ σ D.K i, ENNReal.ofReal (D.V x) ^ (1 + D.γ) := by
  unfold Zbar Z
  rw [lintegral_rescale_indicator_univ (nat_s_pos i) _ (by linarith) _
    (measurableSet_piece H i)]
  unfold nat_s; rw [native_factor_exp]

/-- Tail identity: `∫_{|X|>R} Z̄_i^p = e^{-rT_i} ∫_{piece, r_i > R} V^p`. -/
lemma lintegral_Zbar_tail (hγ : 0 < D.γ) (i : Fin m) (R : ℝ) :
    ∫⁻ X in {X : Plane | R < ‖X‖}, ENNReal.ofReal (D.Zbar θ σ i X) ^ (1 + D.γ) =
      ENNReal.ofReal (Real.exp (-(2 * D.γ) * D.T i)) *
        ∫⁻ x in assignSet D.x D.T θ σ D.K i ∩ {x | R < natDist D.x D.T i x},
          ENNReal.ofReal (D.V x) ^ (1 + D.γ) := by
  have hnd : Measurable fun x : Plane => natDist D.x D.T i x :=
    (continuous_id.dist continuous_const).measurable.const_mul _
  unfold Zbar Z
  rw [lintegral_rescale_indicator (nat_s_pos i) (D.x i) (by linarith) _
    {X : Plane | R < ‖X‖} {x | R < natDist D.x D.T i x}
    (measurableSet_piece H i) (measurableSet_lt measurable_const measurable_norm)
    (measurableSet_lt measurable_const hnd)]
  · unfold nat_s; rw [native_factor_exp]
  · intro X
    show R < ‖X‖ ↔ R < natDist D.x D.T i (D.x i + (nat_s D.T i)⁻¹ • X)
    unfold natDist
    rw [norm_native (nat_s_pos i)]

lemma measurableSet_shellSet (i : Fin m) : MeasurableSet (D.shellSet θ σ i) := by
  have e : D.shellSet θ σ i = (compDisc D.x D.T θ σ i \ D.Kall) ∩
      {y | 5 * (m + 1) * Real.exp ((θ - σ) * D.T (D.c θ σ i)) ≤
        nat_s D.T (D.c θ σ i) * dist y (D.x (D.c θ σ i))} := rfl
  rw [e]
  refine ((measurableSet_ball).diff (MeasurableSet.iUnion H.K_meas)).inter ?_
  exact measurableSet_le measurable_const
    ((continuous_id.dist continuous_const).measurable.const_mul _)

lemma measurable_Wf (i : Fin m) : Measurable (D.Wf θ σ i) :=
  measurable_rescale (H.V_meas.indicator (measurableSet_shellSet H i)) _ _

lemma Wf_nonneg (i : Fin m) (X : Plane) : 0 ≤ D.Wf θ σ i X := by
  refine rescale_nonneg (fun y => ?_) _ _ _
  unfold Set.indicator; split_ifs <;> simp [H.V_nonneg]

lemma lintegral_Wf_pow (hγ : 0 < D.γ) (i : Fin m) :
    ∫⁻ X, ENNReal.ofReal (D.Wf θ σ i X) ^ (1 + D.γ) =
      ENNReal.ofReal (Real.exp (-(2 * D.γ) * D.T (D.c θ σ i))) *
        ∫⁻ x in D.shellSet θ σ i, ENNReal.ofReal (D.V x) ^ (1 + D.γ) := by
  unfold Wf
  rw [lintegral_rescale_indicator_univ (nat_s_pos _) _ (by linarith) _
    (measurableSet_shellSet H i)]
  unfold nat_s; rw [native_factor_exp]

omit H in
/-- Support of `Z̄_i`: it vanishes for `|X| > 2H_i`. -/
lemma Zbar_eq_zero (i : Fin m) {X : Plane} (hX : 2 * nat_H D.T θ i < ‖X‖) :
    D.Zbar θ σ i X = 0 := by
  unfold Zbar Z rescale
  rw [Set.indicator_of_notMem, mul_zero]
  intro hmem
  have h := mem_closedBall.1 (assignSet_subset i hmem)
  rw [norm_native (nat_s_pos i), ← physA_mul_nat_s] at hX
  have hs := nat_s_pos (T := D.T) i
  have := mul_le_mul_of_nonneg_left h hs.le
  exact (not_lt.2 (this.trans_eq (by ring))) hX

end deterministic

end CutData

end LTFixedRank.Cut

end
