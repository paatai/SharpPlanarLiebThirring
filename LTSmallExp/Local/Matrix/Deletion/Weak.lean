import LTSmallExp.Local.Matrix.Deletion.Strong

/-!
# Deletion with a low frequency subspace (paper, lines 743–777 and 785–788)

`deletion_lowFreq_of_farModes` proves `Iteration.deletion_lowFreq` from the field mode estimate
`FarModeBound`: if `R ≤ e^T`, `R' ≥ 1`, `d' = log(R/R') ≥ 40`, `B ≥ 0` is supported on `J(u)`,
`u = 4R'`, and `A - B ≤ -e^{-6T}` on a space `W` of zero sums supported on `J(u)`, then for
`J(R) ⊆ J ⊆ J(2R)`
`Σ_J p_i^r + E_J ≤ (|J| - dim W) k₀^r + 204 (T/d') 1_{W ≠ 0} + Π + ∫_{k₀}^1 ξ_J d(k^r) + η`.

Proof. If `W = 0` this is (extra), (drop) and `Π ≥ 0`, as in the stronger form. Otherwise some
site lies within `u` of `c` and the exterior potential is `≤ e^{-2/g}` on `D = B(c, R/4)`. The
charges are restricted to the subspace `V ⊆ W` on which the angular moments
`Σ_i a_i (x_i - c)^l`, `0 ≤ l ≤ L = ⌈100T/d'⌉`, vanish (complex notation); it has codimension
`≤ 2(L + 1) ≤ 204 T/d'` in `W` (`finrank_le_finrank_momentSpace`). On `V` the exterior field
paired with the charges is bounded by the near field and by `FarModeBound` (`lowFreq_of_modes`):
the far field modulo the annihilated modes is `≤ C ρ⁻¹ ((kρ)² + (64u/ρ)^{L+1}) ‖ψ‖_D` per unit
charge, and `(64u/ρ)^{L+1} = (1024 e^{-d'})^{L+1} ≤ e^{-50T}`, `(kρ)² ≤ e^{-48T}` for `k ≤ k₀`.
The deletion at a fixed coupling (`extra_le_of_lowFreq`) then applies with `λ = e^{-6T}`.

The precise form of the field mode estimate used here (`FarModeBound`) is a statement about the
field, proved in `Deletion.FarModes`; the paper's "mode estimate in (sv) on a circle" is meant at
this level, not as the matrix inequality (sv).
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 L2 bsMul negCount besselK0)
open LTFixedRank.Exps (r)

namespace Deletion

open Point Matrix

variable {m : ℕ} {g ν b csep : ℝ} {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ}
  {x : Fin m → Plane}

/-- The complex coordinate `p₁ + i p₂` of a point of the plane. -/
def cplx (p : Plane) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

/-- **The field mode estimate** with constant `C`: for a source `s ∈ L^r`, `r > 1`, `0 < kd ≤ 1`,
and real charges `a` on points `y_i` within `ϱ ≤ d/64` of `x₀` whose angular moments
`Σ a_i (y_i - x₀)^l`, `l ≤ L`, vanish, the far potential `G_k(s 1_{B(x₀,d)ᶜ})` satisfies
`|Σ a_i G_k(s 1_{Bᶜ})(y_i)| ≤ Σ|a_i| (C d⁻¹ ‖G_k s‖_{L²(B)} ((kd)² + (64ϱ/d)^{L+1}) + C ‖s‖_{L¹(B)})`.
-/
abbrev FarModeBound (C : ℝ) : Prop :=
  ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
    0 < k → 0 < d → k * d ≤ 1 → 1 < r → MemLp s (ENNReal.ofReal r) volume →
    ∀ {m : ℕ} (I : Finset (Fin m)) (y : Fin m → Plane) (a : Fin m → ℝ) (ϱ : ℝ) (L : ℕ),
      (∀ i ∈ I, dist (y i) x₀ ≤ ϱ) → 64 * ϱ ≤ d →
      (∀ l ≤ L, ∑ i ∈ I, (a i : ℂ) * cplx (y i - x₀) ^ l = 0) →
      |∑ i ∈ I, a i * srcPot k ((ball x₀ d)ᶜ.indicator s) (y i)| ≤
        (∑ i ∈ I, |a i|) *
          (C / d * √(∫ z in ball x₀ d, srcPot k s z ^ 2) * ((k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1)) +
            C * ∫ z in ball x₀ d, |s z|)

/-! ### The moment conditions -/

/-- Real parts of the angular moments `(x_i - c)^l`, `l ≤ L`. -/
def momentRe (x : Fin m → Plane) (c : Plane) (L : ℕ) : Matrix (Fin (L + 1)) (Fin m) ℝ :=
  Matrix.of fun l i => (cplx (x i - c) ^ (l : ℕ)).re

/-- Imaginary parts of the angular moments `(x_i - c)^l`, `l ≤ L`. -/
def momentIm (x : Fin m → Plane) (c : Plane) (L : ℕ) : Matrix (Fin (L + 1)) (Fin m) ℝ :=
  Matrix.of fun l i => (cplx (x i - c) ^ (l : ℕ)).im

/-- The vectors of `W` whose angular moments of order `≤ L` about `c` vanish. -/
def momentSpace (W : Submodule ℝ (Fin m → ℝ)) (x : Fin m → Plane) (c : Plane) (L : ℕ) :
    Submodule ℝ (Fin m → ℝ) :=
  W ⊓ LinearMap.ker (momentRe x c L).mulVecLin ⊓ LinearMap.ker (momentIm x c L).mulVecLin

theorem momentSpace_le (W : Submodule ℝ (Fin m → ℝ)) (x : Fin m → Plane) (c : Plane) (L : ℕ) :
    momentSpace W x c L ≤ W := fun _ hv => hv.1.1

theorem finrank_le_finrank_momentSpace (W : Submodule ℝ (Fin m → ℝ)) (x : Fin m → Plane)
    (c : Plane) (L : ℕ) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (momentSpace W x c L) + 2 * (L + 1) := by
  have h1 := finrank_le_finrank_inf_ker_add (W := W) (momentRe x c L).mulVecLin
  have h2 := finrank_le_finrank_inf_ker_add (W := W ⊓ LinearMap.ker (momentRe x c L).mulVecLin)
    (momentIm x c L).mulVecLin
  unfold momentSpace
  omega

theorem sum_mul_cplx_pow_eq_zero {W : Submodule ℝ (Fin m → ℝ)} {c : Plane} {L : ℕ}
    {v : Fin m → ℝ} (hv : v ∈ momentSpace W x c L) {l : ℕ} (hl : l ≤ L) :
    ∑ i, (v i : ℂ) * cplx (x i - c) ^ l = 0 := by
  have hre := congrFun (LinearMap.mem_ker.1 hv.1.2) ⟨l, Nat.lt_succ_of_le hl⟩
  have him := congrFun (LinearMap.mem_ker.1 hv.2) ⟨l, Nat.lt_succ_of_le hl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, momentRe, momentIm,
    Matrix.of_apply, Pi.zero_apply] at hre him
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re, ← hre]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul, mul_comm]
  · rw [Complex.im_sum, Complex.zero_im, ← him]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul, mul_comm]

/-! ### The low frequency bound for charges with vanishing moments -/

/-- AM–GM against a bound by the `ℓ¹` norm of the charges on `I`. -/
theorem two_mul_le_of_le_mul_sum_abs {I : Finset (Fin m)} {a : Fin m → ℝ} {X M q δ : ℝ}
    (hXM : X ≤ M * ∑ i ∈ I, |a i|) (hq : 0 ≤ q) (hδ : 0 < δ) :
    2 * q * X ≤ δ * (a ⬝ᵥ a) + q ^ 2 * I.card * M ^ 2 / δ := by
  set S₁ := ∑ i ∈ I, |a i|
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have habs : X ≤ |M| * S₁ := hXM.trans (mul_le_mul_of_nonneg_right (le_abs_self M) hS₁)
  have hX : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  have hCS : S₁ ^ 2 ≤ I.card * (a ⬝ᵥ a) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => |a i|)
    have h2 : ∑ i ∈ I, |a i| ^ 2 ≤ a ⬝ᵥ a := by
      simp only [sq_abs, dotProduct]
      calc ∑ i ∈ I, a i ^ 2 ≤ ∑ i, a i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              sq_nonneg _
        _ = ∑ i, a i * a i := Finset.sum_congr rfl fun i _ => sq _
    calc S₁ ^ 2 ≤ I.card * ∑ i ∈ I, |a i| ^ 2 := h1
      _ ≤ I.card * (a ⬝ᵥ a) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hM2 : M ^ 2 = |M| ^ 2 := (sq_abs M).symm
  rcases Nat.eq_zero_or_pos I.card with hN | hN
  · have hS0 : S₁ = 0 := by
      rw [Finset.card_eq_zero] at hN
      simp [S₁, hN]
    rw [hS0, mul_zero] at habs
    have h1 : 2 * q * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) habs
    have h2 : 0 ≤ q ^ 2 * (I.card : ℝ) * M ^ 2 / δ := by positivity
    have h3 : 0 ≤ δ * (a ⬝ᵥ a) := mul_nonneg hδ.le hX
    linarith
  · have hN' : (0 : ℝ) < I.card := Nat.cast_pos.2 hN
    have h1 : δ * (S₁ ^ 2 / I.card) ≤ δ * (a ⬝ᵥ a) := by
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      rw [div_le_iff₀ hN']
      linarith
    have h2 : 2 * q * (|M| * S₁) ≤ δ * (S₁ ^ 2 / I.card) + q ^ 2 * I.card * |M| ^ 2 / δ := by
      have e : δ * (S₁ ^ 2 / I.card) + q ^ 2 * I.card * |M| ^ 2 / δ - 2 * q * (|M| * S₁) =
          (δ * S₁ - q * I.card * |M|) ^ 2 / (I.card * δ) := by
        field_simp
        ring
      have : 0 ≤ (δ * S₁ - q * I.card * |M|) ^ 2 / (I.card * δ) := by positivity
      linarith
    have h3 : 2 * q * X ≤ 2 * q * (|M| * S₁) := mul_le_mul_of_nonneg_left habs (by linarith)
    rw [hM2]
    linarith

set_option maxHeartbeats 800000 in
/-- **The low frequency bound** of `posDim_sub_penalty_le_negCount` for charges in `V` supported
on sites `I ⊆ J` within `u ≤ ρ/64` of `c` whose angular moments of order `≤ L` about `c` vanish,
when the exterior potential is `≤ η²` on `B(c, ρ)` and `kρ ≤ 1`: one may take
`θ_D ≥ 32π|I| α²/λ` and `u_D ≥ 32π|I| β²/λ`, with `α = η(√K ρ + C ρ |B_1|^{1/2})` and
`β = C ρ⁻¹ ε'`, `ε' ≥ (kρ)² + (64u/ρ)^{L+1}`. -/
theorem lowFreq_of_modes {K Cm : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCm0 : 0 < Cm)
    (hCm : FarModeBound Cm) (hg : 0 < g) (hZ : IsPot g Z) (J I : Finset (Fin m)) (hIJ : I ⊆ J)
    {c : Plane} {L : ℕ} {V : Submodule ℝ (Fin m → ℝ)}
    (hVI : ∀ v ∈ V, (∀ i, i ∉ I → v i = 0) ∧ ∀ l ≤ L, ∑ i, (v i : ℂ) * cplx (x i - c) ^ l = 0)
    {ρ u η : ℝ} (hρ : 0 < ρ) (hu : 64 * u ≤ ρ) (hη : 0 ≤ η) (hI : ∀ i ∈ I, dist (x i) c ≤ u)
    (hYD : ∀ᵐ y, y ∈ ball c ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ η ^ 2)
    {lam' θD uD ε' k : ℝ} (hlam' : 0 < lam') (hk : 0 < k) (hkρ : k * ρ ≤ 1)
    (hε' : (k * ρ) ^ 2 + (64 * u / ρ) ^ (L + 1) ≤ ε')
    (hθD : 32 * π * I.card * (η * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 / lam' ≤ θD)
    (huD : 32 * π * I.card * (Cm / ρ * ε') ^ 2 / lam' ≤ uD) (f : L2)
    (hf : chargeOn g b Z x J f ∈ V) :
    2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
        restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
        chargeOn g b Z x J f i) ≤
      g * lam' / 4 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f) +
        (θD * (∫ y in ball c ρ,
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
          uD * ∫ y in ball c ρ, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
            restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2) := by
  set A := coreSet g b x J
  have hA : MeasurableSet A := measurableSet_coreSet g b x J
  set Y := Aᶜ.indicator Z
  have hY : IsPot g Y := hZ.indicator hA.compl
  set w := restr Aᶜ hA.compl f
  set s : Plane → ℝ := fun z => √(Y z) * w z with hs_def
  set ψ := srcPot k s
  set â := chargeOn g b Z x J f
  set rr := 2 * (1 + g) / (2 + g)
  have hr : 1 < rr := Drop.one_lt_exponent hg
  have hs : MemLp s (ENNReal.ofReal rr) := Drop.memLp_sqrt_mul hg hY w
  have hBm : MeasurableSet (ball c ρ) := measurableSet_ball
  set X := ∫ y in ball c ρ, w y ^ 2
  set P := ∫ y in ball c ρ, ψ y ^ 2
  have hX : 0 ≤ X := setIntegral_nonneg hBm fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := setIntegral_nonneg hBm fun _ _ => sq_nonneg _
  -- the source on the disk
  have hw2 : Integrable fun y => w y ^ 2 := (Lp.memLp w).integrable_sq
  have hs2le : ∀ᵐ y ∂(volume.restrict (ball c ρ)), s y ^ 2 ≤ η ^ 2 * w y ^ 2 := by
    rw [ae_restrict_iff' hBm]
    filter_upwards [hYD] with y hy hyB
    show (√(Y y) * w y) ^ 2 ≤ η ^ 2 * w y ^ 2
    rw [mul_pow, Real.sq_sqrt (hY.nonneg y)]
    exact mul_le_mul_of_nonneg_right (hy hyB) (sq_nonneg _)
  have hs2 : IntegrableOn (fun y => s y ^ 2) (ball c ρ) := by
    refine Integrable.mono' (hw2.integrableOn.const_mul (η ^ 2))
      (hs.aestronglyMeasurable.pow 2).restrict ?_
    filter_upwards [hs2le] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  have hints2 : ∫ y in ball c ρ, s y ^ 2 ≤ η ^ 2 * X := by
    rw [← integral_const_mul]
    exact integral_mono_ae hs2 (hw2.integrableOn.const_mul (η ^ 2)) hs2le
  have hsqs : √(∫ y in ball c ρ, s y ^ 2) ≤ η * √X := by
    calc √(∫ y in ball c ρ, s y ^ 2) ≤ √(η ^ 2 * X) := Real.sqrt_le_sqrt hints2
      _ = η * √X := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη]
  have habs : ∫ y in ball c ρ, |s y| ≤ ρ * √Drop.unitArea * (η * √X) := by
    have h1int : IntegrableOn (fun _ : Plane => (1 : ℝ)) (ball c ρ) :=
      integrableOn_const measure_ball_lt_top.ne
    have h1 := Drop.abs_setIntegral_mul_le (A := ball c ρ) (a := fun _ => (1 : ℝ))
      (s := fun y => |s y|) aestronglyMeasurable_const
      (continuous_abs.comp_aestronglyMeasurable hs.aestronglyMeasurable).restrict
      (by simpa using h1int) (by simpa only [sq_abs] using hs2)
    simp only [one_mul, one_pow, sq_abs, setIntegral_const, smul_eq_mul, mul_one] at h1
    rw [Drop.volume_real_ball c hρ.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le] at h1
    calc ∫ y in ball c ρ, |s y| ≤ |(∫ y in ball c ρ, |s y|)| := le_abs_self _
      _ ≤ ρ * √Drop.unitArea * √(∫ y in ball c ρ, s y ^ 2) := h1
      _ ≤ ρ * √Drop.unitArea * (η * √X) :=
          mul_le_mul_of_nonneg_left hsqs (mul_nonneg hρ.le (Real.sqrt_nonneg _))
  -- the charges
  obtain ⟨ha0, hamom⟩ := hVI _ hf
  have hmomI : ∀ l ≤ L, ∑ i ∈ I, (â i : ℂ) * cplx (x i - c) ^ l = 0 := fun l hl => by
    rw [← hamom l hl]
    exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [ha0 i hi]; simp
  have hsumI : ∑ i ∈ I, â i = 0 := by
    have h := hmomI 0 (Nat.zero_le L)
    simp only [pow_zero, mul_one] at h
    exact_mod_cast h
  -- the far field
  have hfar := hCm k ρ rr s c hk hρ hkρ hr hs I x â u L hI hu hmomI
  -- the near field
  set κ := (2 * π)⁻¹ * besselK0 (k * ρ) * ∫ z in ball c ρ, s z
  have hnear : ∀ i ∈ I, |srcPot k ((ball c ρ).indicator s) (x i) - κ| ≤
      √K * ρ * √(∫ z in ball c ρ, s z ^ 2) := fun i hi =>
    Drop.abs_near_le hK0 hK hk hρ hr hs hs2 (mem_ball.2 (by have := hI i hi; linarith))
  -- the pairing
  have hJI : ∑ i ∈ J, ψ (x i) * â i = ∑ i ∈ I, ψ (x i) * â i :=
    (Finset.sum_subset hIJ fun i _ hi => by rw [ha0 i hi, mul_zero]).symm
  have hdec : ∑ i ∈ I, ψ (x i) * â i =
      ∑ i ∈ I, â i * srcPot k ((ball c ρ)ᶜ.indicator s) (x i) +
        ∑ i ∈ I, (srcPot k ((ball c ρ).indicator s) (x i) - κ) * â i := by
    have e : ∀ i, ψ (x i) * â i = â i * srcPot k ((ball c ρ)ᶜ.indicator s) (x i) +
        (srcPot k ((ball c ρ).indicator s) (x i) - κ) * â i + κ * â i := fun i => by
      have h := srcPot_eq_add hk hr hs hBm (x i)
      simp only [ψ, h]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsumI, mul_zero, add_zero]
  set S₁ := ∑ i ∈ I, |â i|
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hnearsum : ∑ i ∈ I, (srcPot k ((ball c ρ).indicator s) (x i) - κ) * â i ≤
      √K * ρ * √(∫ z in ball c ρ, s z ^ 2) * S₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    calc (srcPot k ((ball c ρ).indicator s) (x i) - κ) * â i
        ≤ |(srcPot k ((ball c ρ).indicator s) (x i) - κ) * â i| := le_abs_self _
      _ = |srcPot k ((ball c ρ).indicator s) (x i) - κ| * |â i| := abs_mul _ _
      _ ≤ √K * ρ * √(∫ z in ball c ρ, s z ^ 2) * |â i| :=
          mul_le_mul_of_nonneg_right (hnear i hi) (abs_nonneg _)
  set α := η * (√K * ρ + Cm * ρ * √Drop.unitArea)
  set β := Cm / ρ * ε'
  have hε'0 : (k * ρ) ^ 2 + (64 * u / ρ) ^ (L + 1) ≤ ε' := hε'
  have htot : ∑ i ∈ J, ψ (x i) * â i ≤ (α * √X + β * √P) * S₁ := by
    rw [hJI, hdec]
    have hfar' := (le_abs_self _).trans hfar
    have hsP : 0 ≤ √P := Real.sqrt_nonneg _
    have h1 : Cm / ρ * √P * ((k * ρ) ^ 2 + (64 * u / ρ) ^ (L + 1)) ≤ β * √P := by
      have : Cm / ρ * √P * ((k * ρ) ^ 2 + (64 * u / ρ) ^ (L + 1)) ≤ Cm / ρ * √P * ε' :=
        mul_le_mul_of_nonneg_left hε'0 (by positivity)
      calc _ ≤ Cm / ρ * √P * ε' := this
        _ = β * √P := by ring
    have h2 : Cm * ∫ z in ball c ρ, |s z| ≤ Cm * (ρ * √Drop.unitArea * (η * √X)) :=
      mul_le_mul_of_nonneg_left habs hCm0.le
    have h3 : √K * ρ * √(∫ z in ball c ρ, s z ^ 2) ≤ √K * ρ * (η * √X) :=
      mul_le_mul_of_nonneg_left hsqs (by positivity)
    have h4 : S₁ * (Cm / ρ * √P * ((k * ρ) ^ 2 + (64 * u / ρ) ^ (L + 1)) +
        Cm * ∫ z in ball c ρ, |s z|) ≤ S₁ * (β * √P + Cm * (ρ * √Drop.unitArea * (η * √X))) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hS₁
    have h5 : √K * ρ * √(∫ z in ball c ρ, s z ^ 2) * S₁ ≤ √K * ρ * (η * √X) * S₁ :=
      mul_le_mul_of_nonneg_right h3 hS₁
    have e : (α * √X + β * √P) * S₁ =
        S₁ * (β * √P + Cm * (ρ * √Drop.unitArea * (η * √X))) + √K * ρ * (η * √X) * S₁ := by
      simp only [α]
      ring
    linarith
  have hδ : 0 < g * lam' / 4 := by positivity
  have hmain := two_mul_le_of_le_mul_sum_abs (I := I) (a := â) htot
    (Real.sqrt_nonneg (4 * π * g)) hδ
  have hq : √(4 * π * g) ^ 2 = 4 * π * g := Real.sq_sqrt (by positivity)
  have hM2 : (α * √X + β * √P) ^ 2 ≤ 2 * (α ^ 2 * X + β ^ 2 * P) := by
    have h1 : √X ^ 2 = X := Real.sq_sqrt hX
    have h2 : √P ^ 2 = P := Real.sq_sqrt hP
    nlinarith [sq_nonneg (α * √X - β * √P)]
  have hI0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have e : √(4 * π * g) ^ 2 * I.card * (α * √X + β * √P) ^ 2 / (g * lam' / 4) =
      16 * π * I.card * (α * √X + β * √P) ^ 2 / lam' := by
    rw [hq]
    field_simp
    ring
  have h3 : 16 * π * I.card * (α * √X + β * √P) ^ 2 / lam' ≤
      32 * π * I.card * α ^ 2 / lam' * X + 32 * π * I.card * β ^ 2 / lam' * P := by
    have h : 16 * π * I.card * (α * √X + β * √P) ^ 2 ≤
        16 * π * I.card * (2 * (α ^ 2 * X + β ^ 2 * P)) :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    calc _ ≤ 16 * π * I.card * (2 * (α ^ 2 * X + β ^ 2 * P)) / lam' :=
          div_le_div_of_nonneg_right h hlam'.le
      _ = _ := by
          field_simp
          ring
  have h4 : 32 * π * I.card * α ^ 2 / lam' * X ≤ θD * X := mul_le_mul_of_nonneg_right hθD hX
  have h5 : 32 * π * I.card * β ^ 2 / lam' * P ≤ uD * P := mul_le_mul_of_nonneg_right huD hP
  rw [e] at hmain
  linarith

/-! ### Scales -/

section Scalars

theorem le_exp_ten : (1024 : ℝ) ≤ Real.exp 10 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 10
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  exact h3

/-- The number of moment conditions: `2(⌈100T/d'⌉ + 1) ≤ 204 T/d'` for `0 < d' ≤ T`. -/
theorem two_mul_ceil_le {T d' : ℝ} (hd' : 0 < d') (hT : d' ≤ T) :
    ((2 * (⌈100 * T / d'⌉₊ + 1) : ℕ) : ℝ) ≤ 204 * (T / d') := by
  have h1 : (⌈100 * T / d'⌉₊ : ℝ) < 100 * T / d' + 1 :=
    Nat.ceil_lt_add_one (by have : 0 ≤ T := hd'.le.trans hT; positivity)
  have h2 : 1 ≤ T / d' := (one_le_div hd').2 hT
  have e : 100 * T / d' = 100 * (T / d') := by ring
  push_cast
  linarith

/-- The far modes beyond order `L = ⌈100T/d'⌉`: `(64 u/ρ)^{L+1} ≤ e^{-50T}` for `u = 4R'`,
`ρ = R/4` and `d' = log(R/R') ≥ 40`. -/
theorem ratio_pow_le {T R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (h40 : 40 ≤ Real.log (R / R')) :
    (64 * (4 * R') / (R / 4)) ^ (⌈100 * T / Real.log (R / R')⌉₊ + 1) ≤
      Real.exp (-(50 * T)) := by
  set d' := Real.log (R / R') with hd'_def
  have hd'0 : 0 < d' := by linarith
  have hRR : R / R' = Real.exp d' := (Real.exp_log (div_pos hR hR')).symm
  have e : 64 * (4 * R') / (R / 4) = 1024 * Real.exp (-d') := by
    rw [Real.exp_neg, ← hRR]
    field_simp
    ring
  have h1024 : (1024 : ℝ) ≤ Real.exp (d' / 2) :=
    le_exp_ten.trans (Real.exp_le_exp.2 (by linarith))
  have hq : 1024 * Real.exp (-d') ≤ Real.exp (-(d' / 2)) := by
    have h := mul_le_mul_of_nonneg_right h1024 (Real.exp_pos (-d')).le
    rw [← Real.exp_add] at h
    have e2 : d' / 2 + -d' = -(d' / 2) := by ring
    rwa [e2] at h
  have hL : 100 * T ≤ (⌈100 * T / d'⌉₊ : ℝ) * d' := by
    have h := Nat.le_ceil (100 * T / d')
    rwa [div_le_iff₀ hd'0] at h
  rw [e]
  calc (1024 * Real.exp (-d')) ^ (⌈100 * T / d'⌉₊ + 1)
      ≤ Real.exp (-(d' / 2)) ^ (⌈100 * T / d'⌉₊ + 1) := pow_le_pow_left₀ (by positivity) hq _
    _ = Real.exp (((⌈100 * T / d'⌉₊ + 1 : ℕ) : ℝ) * -(d' / 2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(50 * T)) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith

/-- The multipliers of the rule on `S ∪ D` sum to at most `1/2` (`λ = e^{-6T}`). -/
theorem theta_le_weak {K Cf Cm g b csep T lam' ρ N Qα Cθ : ℝ} (hg1 : g ≤ 1) (hCf0 : 0 < Cf)
    (hCm0 : 0 < Cm) (hcsep : 0 < csep) (hd1 : Disks.coreRad b g ≤ 1) (hT0 : 0 ≤ T)
    (hinv : 1 / lam' = Real.exp (6 * T)) (hρ0 : 0 ≤ ρ) (hρE : ρ ≤ Real.exp T)
    (hN : N ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * T))
    (hQα : Qα = (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2)
    (hCθ : Cθ = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cm * √Drop.unitArea) ^ 2)
    (hE10 : (64 * π * Qα + 1024 * π * Qα + Cθ) * Real.exp (10 * T) * Real.exp (-(2 / g)) ≤
      1 / 2) :
    Drop.thetaC K Cf g b csep + 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' +
      32 * π * N * (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 / lam' ≤
        1 / 2 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp (10 * T) * Real.exp (-(2 / g)) := ⟨_, rfl⟩
  have hF1 : Real.exp (-(2 / g)) ≤ F := by
    rw [hF]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by linarith))
  have hQα0 : 0 ≤ Qα := by rw [hQα]; positivity
  have hα := alphaC_sq_le (K := K) (b := b) hCf0.le hcsep.le hd1
  rw [← hQα] at hα
  have hα0 : 0 ≤ Drop.alphaC K Cf g b csep ^ 2 := sq_nonneg _
  have h1 : Drop.thetaC K Cf g b csep ≤ 64 * π * Qα * F := by
    have e : Drop.thetaC K Cf g b csep = 64 * π * (g * Drop.alphaC K Cf g b csep ^ 2) := by
      unfold Drop.thetaC
      ring
    have h : g * Drop.alphaC K Cf g b csep ^ 2 ≤ 1 * (Qα * Real.exp (-(2 / g))) :=
      mul_le_mul hg1 hα hα0 zero_le_one
    have h' : Qα * Real.exp (-(2 / g)) ≤ Qα * F := mul_le_mul_of_nonneg_left hF1 hQα0
    have hπ : (0 : ℝ) ≤ 64 * π := by positivity
    calc Drop.thetaC K Cf g b csep = 64 * π * (g * Drop.alphaC K Cf g b csep ^ 2) := e
      _ ≤ 64 * π * (Qα * F) := mul_le_mul_of_nonneg_left (by linarith) hπ
      _ = 64 * π * Qα * F := by ring
  have h2 : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ 1024 * π * Qα * F := by
    rw [div_eq_mul_one_div, hinv]
    have h3 : Real.exp (-(2 / g)) * Real.exp (6 * T) ≤ F := by
      rw [hF, mul_comm (Real.exp (10 * T))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    have h4 : Drop.alphaC K Cf g b csep ^ 2 * Real.exp (6 * T) ≤
        Qα * Real.exp (-(2 / g)) * Real.exp (6 * T) :=
      mul_le_mul_of_nonneg_right hα (Real.exp_pos _).le
    have h5 : Qα * Real.exp (-(2 / g)) * Real.exp (6 * T) ≤ Qα * F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hQα0
    have hπ : (0 : ℝ) ≤ 1024 * π := by positivity
    calc 1024 * π * Drop.alphaC K Cf g b csep ^ 2 * Real.exp (6 * T)
        = 1024 * π * (Drop.alphaC K Cf g b csep ^ 2 * Real.exp (6 * T)) := by ring
      _ ≤ 1024 * π * (Qα * F) := mul_le_mul_of_nonneg_left (h4.trans h5) hπ
      _ = 1024 * π * Qα * F := by ring
  have h3 : 32 * π * N * (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 / lam' ≤
      Cθ * F := by
    have hM0 : 0 ≤ √K + Cm * √Drop.unitArea := by positivity
    have h6 : √K * ρ + Cm * ρ * √Drop.unitArea ≤ (√K + Cm * √Drop.unitArea) * Real.exp T := by
      have e : √K * ρ + Cm * ρ * √Drop.unitArea = (√K + Cm * √Drop.unitArea) * ρ := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hρE hM0
    have h60 : 0 ≤ √K * ρ + Cm * ρ * √Drop.unitArea := by positivity
    have h7 : (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 ≤
        Real.exp (-(2 / g)) * ((√K + Cm * √Drop.unitArea) ^ 2 * Real.exp (2 * T)) := by
      have e1 : (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 =
          Real.exp (-(2 / g)) * (√K * ρ + Cm * ρ * √Drop.unitArea) ^ 2 := by
        rw [mul_pow, exp_sq]
        ring_nf
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h8 := pow_le_pow_left₀ h60 h6 2
      rwa [mul_pow, exp_sq] at h8
    have h8 : Real.exp (2 * T) * Real.exp (2 * T) * Real.exp (6 * T) ≤ Real.exp (10 * T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hA : 0 ≤ (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 := sq_nonneg _
    have h9 : N * (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 ≤
        ((2 / csep + 1) ^ 2 * Real.exp (2 * T)) *
          (Real.exp (-(2 / g)) * ((√K + Cm * √Drop.unitArea) ^ 2 * Real.exp (2 * T))) :=
      mul_le_mul hN h7 hA (by positivity)
    have hπ : (0 : ℝ) ≤ 32 * π := by positivity
    rw [div_eq_mul_one_div, hinv]
    calc 32 * π * N * (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 *
          Real.exp (6 * T)
        = 32 * π * (N * (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2) *
          Real.exp (6 * T) := by ring
      _ ≤ 32 * π * (((2 / csep + 1) ^ 2 * Real.exp (2 * T)) *
            (Real.exp (-(2 / g)) * ((√K + Cm * √Drop.unitArea) ^ 2 * Real.exp (2 * T)))) *
          Real.exp (6 * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 hπ) (Real.exp_pos _).le
      _ = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cm * √Drop.unitArea) ^ 2 * Real.exp (-(2 / g)) *
            (Real.exp (2 * T) * Real.exp (2 * T) * Real.exp (6 * T)) := by ring
      _ ≤ 32 * π * (2 / csep + 1) ^ 2 * (√K + Cm * √Drop.unitArea) ^ 2 * Real.exp (-(2 / g)) *
            Real.exp (10 * T) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = Cθ * F := by rw [hCθ, hF]; ring
  have hE10' : (64 * π * Qα + 1024 * π * Qα + Cθ) * F ≤ 1 / 2 := by
    rw [hF, ← mul_assoc]
    exact hE10
  have e : (64 * π * Qα + 1024 * π * Qα + Cθ) * F =
      64 * π * Qα * F + 1024 * π * Qα * F + Cθ * F := by ring
  linarith

/-- The added potentials of the rule on `S`, with the price weight `2 e^{-2/g}` (`λ = e^{-6T}`). -/
theorem uS_le_weak {Cf g b csep T lam' m₀ Qβ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hT0 : 0 ≤ T)
    (hm₀1 : m₀ ≤ 1) (hm₀b : m₀ ≤ b) (hinv : 1 / lam' = Real.exp (6 * T))
    (hQβ : Qβ = (Cf / (csep / 4) ^ 2) ^ 2) :
    2 * Real.exp (-2 / g) + (Drop.uC Cf g b csep + 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam') ≤
      (2 + 64 * π * Qβ + 1024 * π * Qβ) * (Real.exp (6 * T) * Real.exp (-(2 * m₀ / g))) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp (6 * T) * Real.exp (-(2 * m₀ / g)) := ⟨_, rfl⟩
  have hF1 : Real.exp (-(2 * m₀ / g)) ≤ F := by
    rw [hF]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by linarith))
  have hQβ0 : 0 ≤ Qβ := by rw [hQβ]; positivity
  have hβ := betaC_sq_le (Cf := Cf) (csep := csep) hg hm₀b
  rw [← hQβ] at hβ
  have hβ0 : 0 ≤ Drop.betaC Cf g b csep ^ 2 := sq_nonneg _
  have h1 : Real.exp (-2 / g) ≤ F := by
    refine le_trans (Real.exp_le_exp.2 ?_) hF1
    have h : m₀ / g ≤ 1 / g := div_le_div_of_nonneg_right hm₀1 hg.le
    have e1 : -2 / g = -(2 * (1 / g)) := by ring
    have e2 : -(2 * m₀ / g) = -(2 * (m₀ / g)) := by ring
    rw [e1, e2]
    linarith
  have h2 : Drop.uC Cf g b csep ≤ 64 * π * Qβ * F := by
    have e : Drop.uC Cf g b csep = 64 * π * (g * Drop.betaC Cf g b csep ^ 2) := by
      unfold Drop.uC
      ring
    have h : g * Drop.betaC Cf g b csep ^ 2 ≤ 1 * (Qβ * Real.exp (-(2 * m₀ / g))) :=
      mul_le_mul hg1 hβ hβ0 zero_le_one
    have h' : Qβ * Real.exp (-(2 * m₀ / g)) ≤ Qβ * F := mul_le_mul_of_nonneg_left hF1 hQβ0
    have hπ : (0 : ℝ) ≤ 64 * π := by positivity
    calc Drop.uC Cf g b csep = 64 * π * (g * Drop.betaC Cf g b csep ^ 2) := e
      _ ≤ 64 * π * (Qβ * F) := mul_le_mul_of_nonneg_left (by linarith) hπ
      _ = 64 * π * Qβ * F := by ring
  have h3 : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ 1024 * π * Qβ * F := by
    rw [div_eq_mul_one_div, hinv]
    have h5 : Drop.betaC Cf g b csep ^ 2 * Real.exp (6 * T) ≤
        Qβ * Real.exp (-(2 * m₀ / g)) * Real.exp (6 * T) :=
      mul_le_mul_of_nonneg_right hβ (Real.exp_pos _).le
    have e6 : Qβ * Real.exp (-(2 * m₀ / g)) * Real.exp (6 * T) = Qβ * F := by rw [hF]; ring
    have hπ : (0 : ℝ) ≤ 1024 * π := by positivity
    calc 1024 * π * Drop.betaC Cf g b csep ^ 2 * Real.exp (6 * T)
        = 1024 * π * (Drop.betaC Cf g b csep ^ 2 * Real.exp (6 * T)) := by ring
      _ ≤ 1024 * π * (Qβ * F) := mul_le_mul_of_nonneg_left (h5.trans e6.le) hπ
      _ = 1024 * π * Qβ * F := by ring
  have e : (2 + 64 * π * Qβ + 1024 * π * Qβ) * F = 2 * F + 64 * π * Qβ * F + 1024 * π * Qβ * F := by
    ring
  rw [← hF]
  linarith

/-- The added potential of the rule on `D` (`λ = e^{-6T}`, `ε' ≤ 2e^{-48T}`, `ρ ≥ 1`). -/
theorem uD_le_weak {Cm csep T lam' ρ N ε' Cu : ℝ} (hcsep : 0 < csep) (hT0 : 0 ≤ T)
    (hinv : 1 / lam' = Real.exp (6 * T)) (hρ : 1 ≤ ρ) (hε'0 : 0 ≤ ε')
    (hε' : ε' ≤ 2 * Real.exp (-(48 * T)))
    (hN : N ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * T))
    (hCu : Cu = 128 * π * (2 / csep + 1) ^ 2 * Cm ^ 2) :
    32 * π * N * (Cm / ρ * ε') ^ 2 / lam' ≤ Cu * Real.exp (-(3 * T)) := by
  have hβ : (Cm / ρ * ε') ^ 2 ≤ Cm ^ 2 * (4 * Real.exp (-(96 * T))) := by
    have e1 : (Cm / ρ * ε') ^ 2 = Cm ^ 2 * ε' ^ 2 / ρ ^ 2 := by ring
    have h2 : Cm ^ 2 * ε' ^ 2 / ρ ^ 2 ≤ Cm ^ 2 * ε' ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ hρ)
    have h3 : ε' ^ 2 ≤ (2 * Real.exp (-(48 * T))) ^ 2 := pow_le_pow_left₀ hε'0 hε' 2
    have e4 : (2 * Real.exp (-(48 * T))) ^ 2 = 4 * Real.exp (-(96 * T)) := by
      rw [mul_pow, exp_sq]
      ring_nf
    rw [e1]
    calc Cm ^ 2 * ε' ^ 2 / ρ ^ 2 ≤ Cm ^ 2 * ε' ^ 2 := h2
      _ ≤ Cm ^ 2 * (4 * Real.exp (-(96 * T))) := by
          rw [← e4]
          exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h5 : Real.exp (2 * T) * Real.exp (-(96 * T)) * Real.exp (6 * T) ≤
      Real.exp (-(3 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hB0 : 0 ≤ (Cm / ρ * ε') ^ 2 := sq_nonneg _
  have h6 : N * (Cm / ρ * ε') ^ 2 ≤ ((2 / csep + 1) ^ 2 * Real.exp (2 * T)) *
      (Cm ^ 2 * (4 * Real.exp (-(96 * T)))) := mul_le_mul hN hβ hB0 (by positivity)
  have hπ : (0 : ℝ) ≤ 32 * π := by positivity
  have hCu0 : 0 ≤ Cu := by rw [hCu]; positivity
  rw [div_eq_mul_one_div, hinv]
  calc 32 * π * N * (Cm / ρ * ε') ^ 2 * Real.exp (6 * T)
      = 32 * π * (N * (Cm / ρ * ε') ^ 2) * Real.exp (6 * T) := by ring
    _ ≤ 32 * π * (((2 / csep + 1) ^ 2 * Real.exp (2 * T)) *
          (Cm ^ 2 * (4 * Real.exp (-(96 * T))))) * Real.exp (6 * T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hπ) (Real.exp_pos _).le
    _ = Cu * (Real.exp (2 * T) * Real.exp (-(96 * T)) * Real.exp (6 * T)) := by rw [hCu]; ring
    _ ≤ Cu * Real.exp (-(3 * T)) := mul_le_mul_of_nonneg_left h5 hCu0

/-- The error of (point)(iii) is below `g λ / 4` (`λ = e^{-6T}`). -/
theorem e₀_le_weak {g csep d T lam' N : ℝ} (hg : 0 < g) (hcsep : 0 < csep) (hd0 : 0 ≤ d)
    (hT0 : 0 ≤ T) (hlam' : 0 < lam') (hinv : 1 / lam' = Real.exp (6 * T))
    (hN : N ≤ Real.exp (5 * T)) (hE9 : 1024 * (1 + 1 / csep) * Real.exp (11 * T) * d ≤ 1) :
    256 * g * d * (1 + N / csep) ≤ g * lam' / 4 := by
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = (1 + 1 / csep) * Real.exp (5 * T) := ⟨_, rfl⟩
  have hA : 1 + N / csep ≤ A := by
    have h1 : 1 ≤ Real.exp (5 * T) := Real.one_le_exp (by linarith)
    have h2 : N / csep ≤ Real.exp (5 * T) / csep := div_le_div_of_nonneg_right hN hcsep.le
    have e : A = Real.exp (5 * T) + Real.exp (5 * T) / csep := by rw [hA_def]; ring
    linarith
  have hkey : 1024 * d * A * Real.exp (6 * T) ≤ 1 := by
    have h1 : Real.exp (5 * T) * Real.exp (6 * T) ≤ Real.exp (11 * T) :=
      exp_mul_exp_le (by linarith)
    have h3 : 0 ≤ 1024 * (1 + 1 / csep) * d := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have e : 1024 * d * A * Real.exp (6 * T) =
        1024 * (1 + 1 / csep) * d * (Real.exp (5 * T) * Real.exp (6 * T)) := by
      rw [hA_def]
      ring
    have e' : 1024 * (1 + 1 / csep) * d * Real.exp (11 * T) =
        1024 * (1 + 1 / csep) * Real.exp (11 * T) * d := by ring
    linarith
  have e1 : lam' * Real.exp (6 * T) = 1 := by
    rw [← hinv]
    field_simp
  have h5 : 1024 * d * A ≤ lam' := by
    have h6 := mul_le_mul_of_nonneg_left hkey hlam'.le
    have e2 : lam' * (1024 * d * A * Real.exp (6 * T)) =
        1024 * d * A * (lam' * Real.exp (6 * T)) := by ring
    rw [e2, e1] at h6
    linarith
  have h7 : 256 * g * d * (1 + N / csep) ≤ 256 * g * d * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h8 := mul_le_mul_of_nonneg_left h5 hg.le
  have e3 : 256 * g * d * A = g * (1024 * d * A) / 4 := by ring
  linarith

end Scalars

set_option maxHeartbeats 1600000 in
/-- **Deletion at a fixed coupling**, when some site lies within `u = 4R'` of `c`. -/
theorem weak_fixed {K Cf Cm : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) (hCm0 : 0 < Cm) (hCm : FarModeBound Cm) {CL Clam η : ℝ}
    (hClam0 : 0 < Clam) (hg : 0 < g) (hg4 : g < 1 / 4) (hb : 0 < b) (hcsep : 0 < csep)
    (H : Hyp g ν b csep n Cs lam ε Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 8)
    (hlam : lam + ε ≤ 1 + Clam * g * Real.log (1 / g)) (hL : L1 g ≤ CL / g)
    {Qα Qβ Cθ Cu V₀ Pβ : ℝ}
    (hQα : Qα = (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2)
    (hQβ : Qβ = (Cf / (csep / 4) ^ 2) ^ 2)
    (hCθ : Cθ = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cm * √Drop.unitArea) ^ 2)
    (hCu : Cu = 128 * π * (2 / csep + 1) ^ 2 * Cm ^ 2)
    (hV₀ : V₀ = ((4 / csep + 1) ^ 2 * (csep / 4) ^ 2 + 1) * Drop.unitArea)
    (hPβ : Pβ = 2 + 64 * π * Qβ + 1024 * π * Qβ)
    (hE1 : (4 / csep + 1) ^ 2 * Real.exp (2 * Scales.T g) ≤ Real.exp (5 * Scales.T g))
    (hE2 : 2 * Real.exp (Scales.T g) ≤ Real.exp (2 * Scales.T g))
    (hE3 : 2 * Real.exp (Scales.T g) ≤ Real.exp (100 * Scales.T g))
    (hE4 : csep / 2 ≤ Real.exp (100 * Scales.T g))
    (hE7 : 16 / csep * Real.exp (-(b / g)) ≤ 1)
    (hE8 : 64 / csep * g * Real.exp (5 * Scales.T g) * Real.exp (-(b / g)) ≤ 1)
    (hE9 : 1024 * (1 + 1 / csep) * Real.exp (11 * Scales.T g) * Real.exp (-(b / g)) ≤ 1)
    (hE10 : (64 * π * Qα + 1024 * π * Qα + Cθ) * Real.exp (10 * Scales.T g) *
      Real.exp (-(2 / g)) ≤ 1 / 2)
    (hE11 : Pβ * Real.exp (6 * Scales.T g) * Real.exp (-(2 * min 1 b / g)) ≤ 1 / 2)
    (hE12 : Cu * Real.exp (-(3 * Scales.T g)) ≤ 1 / 2)
    (hE13 : (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * Real.exp (8 * Scales.T g) *
      Real.exp (-(2 * min 1 b / g)) ≤ η / 2)
    (hE14 : (1 + Clam) * CL * V₀ * Cu * g⁻¹ * Real.exp (-Scales.T g) ≤ η / 2)
    {c : Plane} {R R' : ℝ} {B : Matrix (Fin m) (Fin m) ℝ} {W : Submodule ℝ (Fin m → ℝ)}
    {J : Finset (Fin m)}
    (hR0 : 0 < R) (hR2 : R ≤ Real.exp (Scales.T g)) (hR' : 1 ≤ R')
    (h40 : 40 ≤ Real.log (R / R')) (hB : B.PosSemidef)
    (hBsupp : ∀ i j, B i j ≠ 0 → dist (x i) c ≤ 4 * R' ∧ dist (x j) c ≤ 4 * R')
    (hW : W ≤ zeroSumOn (sitesNear x c (4 * R')))
    (hquot : ∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
      -(Real.exp (-(6 * Scales.T g)) * (v ⬝ᵥ v)))
    (hJ1 : sitesNear x c R ⊆ J) (hJ2 : J ⊆ sitesNear x c (2 * R)) {i₀ : Fin m}
    (hi₀ : dist (x i₀) c ≤ 4 * R') :
    ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
      ((J.card : ℝ) - Module.finrank ℝ W) * Real.exp (-(25 * Scales.T g)) ^ r g +
        204 * (Scales.T g / Real.log (R / R')) +
        penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
        dkr (r g) (dropPen g b Z x J 0) (Real.exp (-(25 * Scales.T g))) 1 + η := by
  set T := Scales.T g with hT_def
  set d' := Real.log (R / R') with hd'_def
  have hT0 : 0 < T := Scales.T_pos hg
  have hg1 : g ≤ 1 := by linarith
  have hZ : IsPot g Z := H.local_problem.admissible.isPot
  have huA : 0 ≤ Drop.unitArea := Drop.unitArea_nonneg
  have hexpT : 0 < Real.exp T := Real.exp_pos T
  -- the scales: `1024 R' ≤ R` and `d' ≤ T`
  have hR'0 : 0 < R' := by linarith
  have hd'0 : 0 < d' := by linarith
  have hRR : R / R' = Real.exp d' := (Real.exp_log (div_pos hR0 hR'0)).symm
  have h1024 : 1024 * R' ≤ R := by
    have h5 : Real.exp 10 ≤ R / R' := by
      rw [hRR]
      exact Real.exp_le_exp.2 (by linarith)
    rw [le_div_iff₀ hR'0] at h5
    have h6 := mul_le_mul_of_nonneg_right le_exp_ten hR'0.le
    linarith
  have hd'T : d' ≤ T := by
    have h1 : R / R' ≤ Real.exp T := (div_le_self hR0.le hR').trans hR2
    calc d' = Real.log (R / R') := rfl
      _ ≤ Real.log (Real.exp T) := Real.log_le_log (div_pos hR0 hR'0) h1
      _ = T := Real.log_exp T
  -- the core radius
  have hd0 : 0 < Disks.coreRad b g := Disks.coreRad_pos b g
  have hdexp : Disks.coreRad b g = Real.exp (-(b / g)) := by rw [Disks.coreRad, neg_div]
  have hd1 : Disks.coreRad b g ≤ 1 := by
    rw [hdexp]
    exact Real.exp_le_one_iff.2 (by have := div_pos hb hg; linarith)
  have hd16 : 16 * Disks.coreRad b g ≤ csep := by
    have h := mul_le_mul_of_nonneg_left hE7 hcsep.le
    rw [← hdexp] at h
    have e : csep * (16 / csep * Disks.coreRad b g) = 16 * Disks.coreRad b g := by field_simp
    linarith
  have hd4 : 4 * Disks.coreRad b g ≤ csep := by linarith
  have hρT : csep / 4 < Real.exp (100 * T) := by linarith
  -- packing
  have hcardJ : (J.card : ℝ) ≤ (4 / csep + 1) ^ 2 * Real.exp (2 * T) := by
    have h := card_le_exp H.cores hcsep (J := J) (c := c) (ρ := 2 * R) (a := 2) (S := T) hT0.le
      (by linarith) (by linarith) fun i hi => (Finset.mem_filter.1 (hJ2 hi)).2
    have e : 2 * 2 / csep + 1 = 4 / csep + 1 := by ring
    rwa [e] at h
  have hJ5 : (J.card : ℝ) ≤ Real.exp (5 * T) := hcardJ.trans hE1
  have hJc : 16 * g * Disks.coreRad b g * J.card / csep ≤ 1 / 4 := by
    have h1 : 16 * g * Disks.coreRad b g * J.card ≤
        16 * g * Disks.coreRad b g * Real.exp (5 * T) :=
      mul_le_mul_of_nonneg_left hJ5 (by positivity)
    rw [div_le_iff₀ hcsep]
    have h2 := mul_le_mul_of_nonneg_left hE8 hcsep.le
    rw [← hdexp] at h2
    have e : csep * (64 / csep * g * Real.exp (5 * T) * Disks.coreRad b g) =
        64 * g * Disks.coreRad b g * Real.exp (5 * T) := by field_simp
    linarith
  -- the site near the centre and the disk `D = B(c, ρ)`
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 4 * R' := ⟨_, rfl⟩
  rw [← hu_def] at hBsupp hW hi₀
  have hu0 : 0 ≤ u := dist_nonneg.trans hi₀
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = R / 4 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ_def]; positivity
  have hu64 : 64 * u ≤ ρ := by rw [hu_def, hρ_def]; linarith
  have hρ1 : 1 ≤ ρ := by rw [hρ_def]; linarith
  have hρE : ρ ≤ Real.exp T := by rw [hρ_def]; linarith
  have huE : u ≤ Real.exp T := by linarith
  have hρd : ρ + Disks.coreRad b g ≤ R := by rw [hρ_def]; linarith
  have hi₀T : dist (x i₀) c + ρ ≤ Real.exp (100 * T) := by linarith
  have hYD := indicator_compl_le_ball H.cores hJ1 hρd i₀ hi₀T
  -- the sites near the centre
  obtain ⟨I, hI_def⟩ : ∃ I : Finset (Fin m), I = sitesNear x c u := ⟨_, rfl⟩
  rw [← hI_def] at hW
  have hmemI : ∀ i, i ∈ I ↔ dist (x i) c ≤ u := fun i => by simp [hI_def, sitesNear]
  have hIJ : I ⊆ J := fun i hi => hJ1 (by
    simp only [sitesNear, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith [(hmemI i).1 hi])
  have hcardI : (I.card : ℝ) ≤ (2 / csep + 1) ^ 2 * Real.exp (2 * T) := by
    have h := card_le_exp H.cores hcsep (J := I) (c := c) (ρ := u) (a := 1) (S := T)
      hT0.le hu0 (by rw [one_mul]; exact huE) fun i hi => (hmemI i).1 hi
    rwa [mul_one] at h
  have hBJ : ∀ i j, B i j ≠ 0 → i ∈ J ∧ j ∈ J := fun i j hij =>
    ⟨hIJ ((hmemI i).2 (hBsupp i j hij).1), hIJ ((hmemI j).2 (hBsupp i j hij).2)⟩
  have hWI : ∀ v ∈ W, (∀ i, i ∉ I → v i = 0) ∧ ∑ i, v i = 0 := fun v hv => hW hv
  -- the moment subspace
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = ⌈100 * T / d'⌉₊ := ⟨_, rfl⟩
  have hVW : momentSpace W x c L ≤ W := momentSpace_le W x c L
  have hVI : ∀ v ∈ momentSpace W x c L, (∀ i, i ∉ I → v i = 0) ∧
      ∀ l ≤ L, ∑ i, (v i : ℂ) * cplx (x i - c) ^ l = 0 := fun v hv =>
    ⟨(hWI v (hVW hv)).1, fun l hl => sum_mul_cplx_pow_eq_zero hv hl⟩
  have hVJ : momentSpace W x c L ≤ supportedOn J := fun v hv =>
    mem_supportedOn.2 fun i hi => (hVI v hv).1 i fun hiI => hi (hIJ hiI)
  have hVsum : ∀ v ∈ momentSpace W x c L, ∑ i, v i = 0 := fun v hv => (hWI v (hVW hv)).2
  -- the parameters of the low frequency count
  obtain ⟨lam', hlam'_def⟩ : ∃ l : ℝ, l = Real.exp (-(6 * T)) := ⟨_, rfl⟩
  rw [← hlam'_def] at hquot
  have hquotV : ∀ v ∈ momentSpace W x c L,
      v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤ -(lam' * (v ⬝ᵥ v)) :=
    fun v hv => hquot v (hVW hv)
  have hlam' : 0 < lam' := by rw [hlam'_def]; exact Real.exp_pos _
  have hlam'1 : lam' ≤ 1 := by rw [hlam'_def]; exact Real.exp_le_one_iff.2 (by linarith)
  have hinv : 1 / lam' = Real.exp (6 * T) := by
    rw [hlam'_def, one_div, ← Real.exp_neg, neg_neg]
  have hgl : g * lam' ≤ 1 / 4 := by
    calc g * lam' ≤ 1 / 4 * 1 := mul_le_mul hg4.le hlam'1 hlam'.le (by norm_num)
      _ = 1 / 4 := by norm_num
  have he₀ : 256 * g * Disks.coreRad b g * (1 + (J.card : ℝ) / csep) ≤ g * lam' / 4 :=
    e₀_le_weak hg hcsep hd0.le hT0.le hlam' hinv hJ5 (by rw [hdexp]; exact hE9)
  have he₀' : 256 * g * Disks.coreRad b g * (1 + (J.card : ℝ) / csep) ≤ 1 / 8 := by linarith
  obtain ⟨k₀, hk₀_def⟩ : ∃ k : ℝ, k = Real.exp (-(25 * T)) := ⟨_, rfl⟩
  rw [← hk₀_def]
  have hk₀ : 0 < k₀ := by rw [hk₀_def]; exact Real.exp_pos _
  have hk₀1 : k₀ < 1 := by rw [hk₀_def]; exact Real.exp_lt_one_iff.2 (by linarith)
  -- the rule data
  have hYD' : ∀ᵐ y, y ∈ ball c ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ Real.exp (-1 / g) ^ 2 := by
    have e : Real.exp (-1 / g) ^ 2 = Real.exp (-2 / g) := by
      rw [exp_sq]
      ring_nf
    rw [e]
    exact hYD
  obtain ⟨ε', hε'_def⟩ : ∃ e : ℝ, e = 2 * Real.exp (-(48 * T)) := ⟨_, rfl⟩
  obtain ⟨θS, hθS_def⟩ : ∃ t : ℝ, t = Drop.thetaC K Cf g b csep +
      1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' := ⟨_, rfl⟩
  obtain ⟨uS, huS_def⟩ : ∃ t : ℝ, t = Drop.uC Cf g b csep +
      1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' := ⟨_, rfl⟩
  obtain ⟨θD, hθD_def⟩ : ∃ t : ℝ, t = 32 * π * I.card *
      (Real.exp (-1 / g) * (√K * ρ + Cm * ρ * √Drop.unitArea)) ^ 2 / lam' := ⟨_, rfl⟩
  obtain ⟨uD, huD_def⟩ : ∃ t : ℝ, t = 32 * π * I.card * (Cm / ρ * ε') ^ 2 / lam' :=
    ⟨_, rfl⟩
  have hθS₂ : 1024 * π * Drop.alphaC K Cf g b csep ^ 2 / lam' ≤ θS := by
    rw [hθS_def]
    exact le_add_of_nonneg_left (by unfold Drop.thetaC; positivity)
  have hθS₁ : Drop.thetaC K Cf g b csep ≤ θS := by
    rw [hθS_def]
    exact le_add_of_nonneg_right (by positivity)
  have huS₂ : 1024 * π * Drop.betaC Cf g b csep ^ 2 / lam' ≤ uS := by
    rw [huS_def]
    exact le_add_of_nonneg_left (by unfold Drop.uC; positivity)
  have huS₁ : Drop.uC Cf g b csep ≤ uS := by
    rw [huS_def]
    exact le_add_of_nonneg_right (by positivity)
  have hπI : (0 : ℝ) ≤ 32 * π * I.card :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Nat.cast_nonneg _)
  have hθD0 : 0 ≤ θD := by
    rw [hθD_def]
    exact div_nonneg (mul_nonneg hπI (sq_nonneg _)) hlam'.le
  have huD0 : 0 ≤ uD := by
    rw [huD_def]
    exact div_nonneg (mul_nonneg hπI (sq_nonneg _)) hlam'.le
  have hθ : θS + θD ≤ 1 / 2 := by
    rw [hθS_def, hθD_def]
    exact theta_le_weak hg1 hCf0 hCm0 hcsep hd1 hT0.le hinv hρ0.le hρE hcardI hQα hCθ hE10
  have hq : 2 * Real.exp (-2 / g) + uS + uD ≤
      Pβ * (Real.exp (6 * T) * Real.exp (-(2 * min 1 b / g))) + Cu * Real.exp (-(3 * T)) := by
    have h1 := uS_le_weak (Cf := Cf) (b := b) (csep := csep) (lam' := lam') hg hg1 hT0.le
      (min_le_left 1 b) (min_le_right 1 b) hinv hQβ
    have h2 := uD_le_weak (Cm := Cm) (ρ := ρ) (N := (I.card : ℝ)) (ε' := ε') hcsep hT0.le hinv
      hρ1 (by rw [hε'_def]; positivity) hε'_def.le hcardI hCu
    rw [← huS_def, ← hPβ] at h1
    rw [← huD_def] at h2
    linarith
  have he₁ : 2 * Real.exp (-2 / g) + uS + uD ≤ 1 := by
    have h3 : Pβ * (Real.exp (6 * T) * Real.exp (-(2 * min 1 b / g))) ≤ 1 / 2 := by
      rw [← mul_assoc]
      exact hE11
    linarith
  -- the low frequency bound
  have hLF : ∀ k, 0 < k → k ≤ k₀ → ∀ f : L2, chargeOn g b Z x J f ∈ momentSpace W x c L →
      2 * √(4 * π * g) * (∑ i ∈ J, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
          restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) (x i) *
          chargeOn g b Z x J f i) ≤
        g * lam' / 4 * (chargeOn g b Z x J f ⬝ᵥ chargeOn g b Z x J f) +
          (θD * (∫ y in ball c ρ,
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f y ^ 2) +
            uD * ∫ y in ball c ρ, srcPot k (fun z => √((coreSet g b x J)ᶜ.indicator Z z) *
              restr (coreSet g b x J)ᶜ (measurableSet_coreSet g b x J).compl f z) y ^ 2) := by
    intro k hk hkk₀ f hf
    have hkρ : k * ρ ≤ Real.exp (-(24 * T)) := by
      calc k * ρ ≤ k₀ * Real.exp T := mul_le_mul hkk₀ hρE hρ0.le hk₀.le
        _ = Real.exp (-(24 * T)) := by
            rw [hk₀_def, ← Real.exp_add]
            ring_nf
    have hkρ1 : k * ρ ≤ 1 := hkρ.trans (Real.exp_le_one_iff.2 (by linarith))
    have hε' : (k * ρ) ^ 2 + (64 * u / ρ) ^ (L + 1) ≤ ε' := by
      have h1 : (k * ρ) ^ 2 ≤ Real.exp (-(48 * T)) := by
        have h := pow_le_pow_left₀ (mul_nonneg hk.le hρ0.le) hkρ 2
        rw [exp_sq] at h
        have e : 2 * -(24 * T) = -(48 * T) := by ring
        rwa [e] at h
      have h2 : (64 * u / ρ) ^ (L + 1) ≤ Real.exp (-(50 * T)) := by
        rw [hu_def, hρ_def, hL_def]
        exact ratio_pow_le hR0 hR'0 h40
      have h3 : Real.exp (-(50 * T)) ≤ Real.exp (-(48 * T)) := Real.exp_le_exp.2 (by linarith)
      rw [hε'_def]
      linarith
    exact lowFreq_of_modes hK0 hK hCm0 hCm hg hZ J I hIJ hVI hρ0 hu64 (Real.exp_pos (-1 / g)).le
      (fun i hi => (hmemI i).1 hi) hYD' hlam' hk hkρ1 hε' hθD_def.symm.le huD_def.symm.le f hf
  have hiii : ∀ k, 0 < k → k ≤ k₀ →
      ∀ v : L2, restr (coreSet g b x J) (measurableSet_coreSet g b x J) v = v →
      ∑ i, chargeCoord g b Z x v i = 0 →
      ⟪bsMul Z k v, v⟫ - ‖v‖ ^ 2 ≤
        2 * g * (chargeCoord g b Z x v ⬝ᵥ
            (staticMat (markAt g b Z x) x *ᵥ chargeCoord g b Z x v)) -
          neutralGap g b Z x J v +
          256 * g * Disks.coreRad b g * (1 + (J.card : ℝ) / csep) *
            (chargeCoord g b Z x v ⬝ᵥ chargeCoord g b Z x v + neutralSq g b Z x J v) :=
    fun k hk hkk₀ v hv hsum =>
      form_le_static_of hg hZ H.cores hν0 (by linarith) hcsep hd4 J hk (by linarith) hv hsum
  have hJy : ∀ i ∈ J, dist (x i) c ≤ Real.exp (2 * T) := fun i hi => by
    have := (Finset.mem_filter.1 (hJ2 hi)).2
    linarith
  -- the price
  have hlamΛ : lam + ε ≤ 1 + Clam := by
    have hlog : g * Real.log (1 / g) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.2 hg)) hg.le
      rw [mul_sub, mul_one_div_cancel hg.ne', mul_one] at h
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlog hClam0.le
    have e : Clam * g * Real.log (1 / g) = Clam * (g * Real.log (1 / g)) := by ring
    linarith
  have hΛ : (0 : ℝ) ≤ 1 + Clam := by linarith
  have hmain := extra_le_of_lowFreq hK0 hK hCf0 hCf hg hg1 H hν hcsep hd16 hρT J hJc hJy hB hBJ
    hVJ hVsum hlam' hquotV he₀ he₀' hgl hk₀ hk₀1 hiii
    (fun v => neutralGap_ge_of hg hZ H.cores (by linarith) J v)
    (fun v hv => norm_sq_le_coords_of hg hZ H.cores hν0 (by linarith) hd4 J hv)
    hθS₁ hθS₂ huS₁ huS₂ hθD0 huD0 hθ he₁ hYD hLF hΛ hlamΛ
  have hvol : volume.real (Drop.bigSet x J (csep / 4) ∪ ball c ρ) ≤ V₀ * Real.exp (2 * T) := by
    have h1 := measureReal_union_le (μ := volume) (Drop.bigSet x J (csep / 4)) (ball c ρ)
    have h2 := Drop.volume_real_bigSet_le x J (by positivity : (0 : ℝ) ≤ csep / 4)
    rw [Drop.volume_real_ball c hρ0.le] at h1
    have h3 : (J.card : ℝ) * ((csep / 4) ^ 2 * Drop.unitArea) ≤
        (4 / csep + 1) ^ 2 * Real.exp (2 * T) * ((csep / 4) ^ 2 * Drop.unitArea) :=
      mul_le_mul_of_nonneg_right hcardJ (by positivity)
    have h4 : ρ ^ 2 * Drop.unitArea ≤ Real.exp (2 * T) * Drop.unitArea := by
      refine mul_le_mul_of_nonneg_right ?_ huA
      rw [← exp_sq]
      exact pow_le_pow_left₀ hρ0.le hρE 2
    have e : V₀ * Real.exp (2 * T) = (4 / csep + 1) ^ 2 * Real.exp (2 * T) *
        ((csep / 4) ^ 2 * Drop.unitArea) + Real.exp (2 * T) * Drop.unitArea := by
      rw [hV₀]
      ring
    linarith
  have hprice : (1 + Clam) * (L1 g * ((2 * Real.exp (-2 / g) + uS + uD) *
      volume.real (Drop.bigSet x J (csep / 4) ∪ ball c ρ))) ≤ η := by
    have hq0 : 0 ≤ 2 * Real.exp (-2 / g) + uS + uD := by
      have h1 : 0 ≤ uS := le_trans (by unfold Drop.uC; positivity) huS₁
      have h2 := Real.exp_pos (-2 / g)
      linarith
    have hPβ0 : 0 ≤ Pβ := by rw [hPβ, hQβ]; positivity
    have hCu0 : 0 ≤ Cu := by rw [hCu]; positivity
    have e3 : Real.exp (2 * T) * Real.exp (6 * T) = Real.exp (8 * T) := by
      rw [← Real.exp_add]
      ring_nf
    have hE13' : (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * Real.exp (2 * T) *
        (Real.exp (6 * T) * Real.exp (-(2 * min 1 b / g))) ≤ η / 2 := by
      have e : (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * Real.exp (2 * T) *
          (Real.exp (6 * T) * Real.exp (-(2 * min 1 b / g))) =
          (1 + Clam) * CL * V₀ * Pβ * g⁻¹ * (Real.exp (2 * T) * Real.exp (6 * T)) *
            Real.exp (-(2 * min 1 b / g)) := by ring
      rw [e, e3]
      exact hE13
    exact price_le hΛ (L1_nonneg g) hL hq0 hq measureReal_nonneg hvol hPβ0 (by positivity) hCu0
      hE13' hE14
  -- the count
  have hVfin : Module.finrank ℝ (momentSpace W x c L) ≤ J.card :=
    (Submodule.finrank_mono hVJ).trans (finrank_supportedOn_le J)
  have hWV := finrank_le_finrank_momentSpace W x c L
  rw [Nat.cast_sub hVfin] at hmain
  have hcount : ((2 * (L + 1) : ℕ) : ℝ) ≤ 204 * (T / d') := by
    rw [hL_def]
    exact two_mul_ceil_le hd'0 hd'T
  have hk0r0 : 0 ≤ k₀ ^ r g := Real.rpow_nonneg hk₀.le _
  have hk0r1 : k₀ ^ r g ≤ 1 := Real.rpow_le_one hk₀.le hk₀1.le (LTFixedRank.Exps.r_pos hg).le
  have hWV' : (J.card : ℝ) - Module.finrank ℝ (momentSpace W x c L) ≤
      (J.card : ℝ) - Module.finrank ℝ W + ((2 * (L + 1) : ℕ) : ℝ) := by
    have h : (Module.finrank ℝ W : ℝ) ≤
        Module.finrank ℝ (momentSpace W x c L) + ((2 * (L + 1) : ℕ) : ℝ) := by
      exact_mod_cast hWV
    linarith
  have h1 : ((J.card : ℝ) - Module.finrank ℝ (momentSpace W x c L)) * k₀ ^ r g ≤
      ((J.card : ℝ) - Module.finrank ℝ W) * k₀ ^ r g + ((2 * (L + 1) : ℕ) : ℝ) * k₀ ^ r g := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hWV' hk0r0
  have h2 : ((2 * (L + 1) : ℕ) : ℝ) * k₀ ^ r g ≤ ((2 * (L + 1) : ℕ) : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hk0r1
  linarith

/-- **Deletion with a low-frequency subspace** (paper, lines 743–777 and 785–788), from the field
mode estimate. -/
theorem deletion_lowFreq_of_farModes (hfm : ∃ C : ℝ, 0 < C ∧ FarModeBound C) :
    ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C : ℝ, 0 < ν₀ ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R R' : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (W : Submodule ℝ (Fin m → ℝ))
          (J : Finset (Fin m)),
          0 < R → R ≤ Real.exp (Scales.T g) → 1 ≤ R' → 40 ≤ Real.log (R / R') → B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) c ≤ 4 * R' ∧ dist (x j) c ≤ 4 * R') →
          W ≤ zeroSumOn (sitesNear x c (4 * R')) →
          (∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(6 * Scales.T g)) * (v ⬝ᵥ v))) →
          sitesNear x c R ⊆ J → J ⊆ sitesNear x c (2 * R) →
          ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
            ((J.card : ℝ) - Module.finrank ℝ W) * Real.exp (-(25 * Scales.T g)) ^ r g +
              C * (Scales.T g / Real.log (R / R')) * (if Module.finrank ℝ W = 0 then 0 else 1) +
              penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
              dkr (r g) (dropPen g b Z x J 0) (Real.exp (-(25 * Scales.T g))) 1 + η := by
  obtain ⟨Cm, hCm0, hCm⟩ := hfm
  intro b csep hb hcsep
  obtain ⟨ν₄, c₄, hν₄, hc₄, hdrop⟩ := Drop.drop_main b csep hb hcsep
  obtain ⟨K, hK0, hK⟩ := lintegral_freeKernel_sub_sq_le
  obtain ⟨Cf, hCf0, hCf⟩ := far_lipschitz
  obtain ⟨Clam, hClam0, hlamC⟩ := Disks.lam_add_eps_le
  obtain ⟨CL, hCL0, hL⟩ := LTFixedRank.L1_upper
  refine ⟨min ν₄ (1 / 8), 204, lt_min hν₄ (by norm_num), by norm_num,
    fun ν hν hνν₀ η hη => ?_⟩
  have hν4 : ν ≤ ν₄ := hνν₀.trans (min_le_left _ _)
  have hν8 : ν ≤ 1 / 8 := hνν₀.trans (min_le_right _ _)
  obtain ⟨Qα, hQα⟩ : ∃ Q : ℝ, Q = (√K * (csep / 4) + Cf * √Drop.unitArea) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Qβ, hQβ⟩ : ∃ Q : ℝ, Q = (Cf / (csep / 4) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cθ, hCθ⟩ : ∃ C : ℝ, C = 32 * π * (2 / csep + 1) ^ 2 * (√K + Cm * √Drop.unitArea) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ C : ℝ, C = 128 * π * (2 / csep + 1) ^ 2 * Cm ^ 2 := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V : ℝ, V = ((4 / csep + 1) ^ 2 * (csep / 4) ^ 2 + 1) * Drop.unitArea :=
    ⟨_, rfl⟩
  obtain ⟨Pβ, hPβ⟩ : ∃ P : ℝ, P = 2 + 64 * π * Qβ + 1024 * π * Qβ := ⟨_, rfl⟩
  have hm₀ : 0 < 2 * min 1 b := mul_pos two_pos (lt_min one_pos hb)
  filter_upwards [hdrop ν hν hν4, hlamC, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_mul_exp_T_le ((4 / csep + 1) ^ 2) (show (2 : ℝ) < 5 by norm_num),
    eventually_mul_exp_T_le 2 (show (1 : ℝ) < 2 by norm_num),
    eventually_mul_exp_T_le 2 (show (1 : ℝ) < 100 by norm_num),
    eventually_mul_exp_T_le (csep / 2) (show (0 : ℝ) < 100 by norm_num),
    eventually_mul_exp_T_mul_exp_neg_le (16 / csep) 0 0 hb one_pos,
    eventually_mul_exp_T_mul_exp_neg_le (64 / csep) (-1) 5 hb one_pos,
    eventually_mul_exp_T_mul_exp_neg_le (1024 * (1 + 1 / csep)) 0 11 hb one_pos,
    eventually_mul_exp_T_mul_exp_neg_le (64 * π * Qα + 1024 * π * Qα + Cθ) 0 10 two_pos
      (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_exp_T_mul_exp_neg_le Pβ 0 6 hm₀ (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_exp_neg_T_le Cu 0 (show (0 : ℝ) < 3 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_exp_T_mul_exp_neg_le ((1 + Clam) * CL * V₀ * Pβ) 1 8 hm₀ (half_pos hη),
    eventually_mul_exp_neg_T_le ((1 + Clam) * CL * V₀ * Cu) 1 one_pos (half_pos hη),
    eventually_mul_exp_T_mul_exp_neg_le 1 0 0 hc₄ hη]
    with g hdropg hlamg hg01 hE1 hE2 hE3 hE4 hE7 hE8 hE9 hE10 hE11 hE12 hE13 hE14 hE15
  intro n Cs lam ε Z m x H c R R' B W J hR0 hR2 hR' h40 hB hBsupp hW hquot hJ1 hJ2
  obtain ⟨hg, hg4⟩ := hg01
  simp only [neg_zero, Real.rpow_zero, mul_one, zero_mul, Real.exp_zero, one_mul, neg_neg,
    Real.rpow_one, Real.rpow_neg_one] at hE2 hE3 hE4 hE7 hE8 hE9 hE10 hE11 hE12 hE13 hE14 hE15
  have hT0 := Scales.T_pos hg
  by_cases hW0 : Module.finrank ℝ W = 0
  · rw [ite_eq_left hW0, mul_zero, add_zero]
    have hcardJ := card_le_exp H.cores hcsep (J := J) (c := c) (ρ := 2 * R) (a := 2)
      (S := Scales.T g) hT0.le (by linarith) (by linarith) fun i hi =>
        (Finset.mem_filter.1 (hJ2 hi)).2
    have e : 2 * 2 / csep + 1 = 4 / csep + 1 := by ring
    rw [e] at hcardJ
    have hJy : ∀ i ∈ J, dist (x i) c ≤ Real.exp (2 * Scales.T g) := fun i hi => by
      have := (Finset.mem_filter.1 (hJ2 hi)).2
      linarith
    have hd := hdropg n Cs lam ε Z m x H.local_problem H.eps_le H.cores J (hcardJ.trans hE1)
    have hk₀1 : Real.exp (-(25 * Scales.T g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h := extra_le_of_drop hg H J hJy hd (Real.exp_pos _) hk₀1
    have hpen := penCost_nonneg hg H hB (Real.exp (-(25 * Scales.T g)))
    rw [hW0, Nat.cast_zero, sub_zero]
    linarith
  · rw [ite_eq_right hW0, mul_one]
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => hW0 (Submodule.finrank_eq_zero.2 h))
    have hvI : (∀ i, i ∉ sitesNear x c (4 * R') → v i = 0) ∧ ∑ i, v i = 0 := hW hvW
    obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      exact hv0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    have hi₀u : dist (x i₀) c ≤ 4 * R' := by
      by_contra h
      exact hi₀ (hvI.1 i₀ (by simp [sitesNear, h]))
    have hL' : L1 g ≤ CL / g := hL g hg (by linarith)
    have hlam := hlamg n Cs lam ε Z H.local_problem H.eps_le
    exact weak_fixed hK0 hK hCf0 hCf hCm0 hCm hClam0 hg hg4 hb hcsep H hν.le hν8 hlam hL' hQα hQβ
      hCθ hCu hV₀ hPβ hE1 hE2 hE3 hE4 hE7 hE8 hE9 hE10 hE11 hE12 hE13 hE14 hR0 hR2 hR' h40 hB
      hBsupp hW hquot hJ1 hJ2 hi₀u

end Deletion

end LTSmallExp.Local
