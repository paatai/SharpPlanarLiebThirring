import LTSmallExp.Local.Matrix.Deletion.Count

/-!
# The exterior field in a disk with a small potential (paper, lines 760–770 and 789–790)

Let `Y ≤ η²` a.e. on `D = B(c, ρ)`, `w ∈ L²`, `s = √Y w` and `ψ = G_k s`.

* `abs_field_sub_le`: for `|y - c| ≤ u < ρ/4`,
  `|ψ(y) - κ| ≤ η (√K ρ + C_f |B_1|^{1/2} u) ‖w‖_{L²(D)} + C_f u ρ^{-2} ‖ψ‖_{L²(D)}`, with the
  constant `κ = (2π)⁻¹ K₀(kρ) ∫_D s + G_k(s 1_{Dᶜ})(c)`: the near field by
  `Drop.abs_srcPot_sub_le`, the far field by its Lipschitz bound.
* `two_mul_sum_le_of_osc`: for charges `a` of zero sum supported on `I ⊆ J` and values within
  `M` of a constant on `I`, `2q Σ_J ψ_i a_i ≤ δ |a|² + q² |I| M² / δ`.
* `lowFreq_of_disk`: the low frequency bound required by `posDim_sub_penalty_le_negCount` when
  the charges are supported on sites within `u` of `c`; this is the bound of the stronger form
  (lines 789–790), where no angular condition is needed since `u ρ^{-2}` is small.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul freeKernel besselK0)

namespace Deletion

open Point Matrix

/-! ### Charges against a nearly constant field -/

theorem two_mul_sum_le_of_osc {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ⊆ J) {a ψv : Fin m → ℝ}
    (ha0 : ∀ i, i ∉ I → a i = 0) (hsum : ∑ i, a i = 0) {κ M : ℝ}
    (hosc : ∀ i ∈ I, |ψv i - κ| ≤ M) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) :
    2 * q * ∑ i ∈ J, ψv i * a i ≤ δ * (a ⬝ᵥ a) + q ^ 2 * I.card * M ^ 2 / δ := by
  have hJI : ∑ i ∈ J, ψv i * a i = ∑ i ∈ I, ψv i * a i :=
    (Finset.sum_subset hIJ fun i _ hi => by rw [ha0 i hi, mul_zero]).symm
  have hIsum : ∑ i ∈ I, a i = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ha0 i hi
  have hshift : ∑ i ∈ I, ψv i * a i = ∑ i ∈ I, (ψv i - κ) * a i := by
    have e : ∑ i ∈ I, (ψv i - κ) * a i = ∑ i ∈ I, ψv i * a i - κ * ∑ i ∈ I, a i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hIsum, mul_zero, sub_zero]
  set S₁ := ∑ i ∈ I, |a i|
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have habs : ∑ i ∈ I, (ψv i - κ) * a i ≤ |M| * S₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    calc (ψv i - κ) * a i ≤ |(ψv i - κ) * a i| := le_abs_self _
      _ = |ψv i - κ| * |a i| := abs_mul _ _
      _ ≤ |M| * |a i| :=
          mul_le_mul_of_nonneg_right ((hosc i hi).trans (le_abs_self M)) (abs_nonneg _)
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
  rw [hJI, hshift]
  have hM2 : M ^ 2 = |M| ^ 2 := (sq_abs M).symm
  rcases Nat.eq_zero_or_pos I.card with hN | hN
  · have hS0 : S₁ = 0 := by
      rw [Finset.card_eq_zero] at hN
      simp [S₁, hN]
    rw [hS0, mul_zero] at habs
    have : 0 ≤ q ^ 2 * (I.card : ℝ) * M ^ 2 / δ := by positivity
    nlinarith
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
    have h3 : 2 * q * ∑ i ∈ I, (ψv i - κ) * a i ≤ 2 * q * (|M| * S₁) :=
      mul_le_mul_of_nonneg_left habs (by linarith)
    rw [hM2]
    linarith

/-! ### The field in a disk with a small potential -/

/-- **The oscillation of the exterior field** in a disk `D = B(c, ρ)` on which `Y ≤ η²`. -/
theorem abs_field_sub_le {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hY : IsPot γ Y) (w : L2) {k : ℝ}
    (hk : 0 < k) {c : Plane} {ρ u η : ℝ} (hρ : 0 < ρ) (huρ : u < ρ / 4) (hη : 0 ≤ η)
    (hYD : ∀ᵐ y, y ∈ ball c ρ → Y y ≤ η ^ 2) {y : Plane} (hy : dist y c ≤ u) :
    |srcPot k (fun z => √(Y z) * w z) y -
        ((2 * π)⁻¹ * besselK0 (k * ρ) * (∫ z in ball c ρ, √(Y z) * w z) +
          srcPot k ((ball c ρ)ᶜ.indicator fun z => √(Y z) * w z) c)| ≤
      η * (√K * ρ + Cf * √Drop.unitArea * u) * √(∫ z in ball c ρ, w z ^ 2) +
        Cf * u / ρ ^ 2 * √(∫ z in ball c ρ, srcPot k (fun z => √(Y z) * w z) z ^ 2) := by
  set s : Plane → ℝ := fun z => √(Y z) * w z
  set r := 2 * (1 + γ) / (2 + γ)
  have hr : 1 < r := Drop.one_lt_exponent hγ
  have hs : MemLp s (ENNReal.ofReal r) := Drop.memLp_sqrt_mul hγ hY w
  have hu : 0 ≤ u := dist_nonneg.trans hy
  set a := √(∫ z in ball c ρ, w z ^ 2)
  set bb := √(∫ z in ball c ρ, srcPot k s z ^ 2)
  have hw2 : Integrable fun y => w y ^ 2 := (Lp.memLp w).integrable_sq
  have hs2le : ∀ᵐ y ∂(volume.restrict (ball c ρ)), s y ^ 2 ≤ η ^ 2 * w y ^ 2 := by
    rw [ae_restrict_iff' measurableSet_ball]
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
  have hints2 : ∫ y in ball c ρ, s y ^ 2 ≤ η ^ 2 * ∫ y in ball c ρ, w y ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono_ae hs2 (hw2.integrableOn.const_mul (η ^ 2)) hs2le
  have hsqs : √(∫ y in ball c ρ, s y ^ 2) ≤ η * a := by
    calc √(∫ y in ball c ρ, s y ^ 2) ≤ √(η ^ 2 * ∫ y in ball c ρ, w y ^ 2) :=
          Real.sqrt_le_sqrt hints2
      _ = η * a := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη]
  have habs : ∫ y in ball c ρ, |s y| ≤ ρ * √Drop.unitArea * (η * a) := by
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
      _ ≤ ρ * √Drop.unitArea * (η * a) :=
          mul_le_mul_of_nonneg_left hsqs (mul_nonneg hρ.le (Real.sqrt_nonneg _))
  have hy4 : y ∈ ball c (ρ / 4) := mem_ball.2 (lt_of_le_of_lt hy huρ)
  have h := Drop.abs_srcPot_sub_le hK0 hK hCf hk hρ hr hs hs2 hy4
  refine h.trans ?_
  have hCρ : 0 ≤ Cf / ρ := div_nonneg hCf0.le hρ.le
  have hCρ2 : 0 ≤ Cf / ρ ^ 2 := div_nonneg hCf0.le (sq_nonneg _)
  calc √K * ρ * √(∫ z in ball c ρ, s z ^ 2) +
        (Cf / ρ ^ 2 * bb + Cf / ρ * ∫ z in ball c ρ, |s z|) * dist y c
      ≤ √K * ρ * (η * a) + (Cf / ρ ^ 2 * bb + Cf / ρ * (ρ * √Drop.unitArea * (η * a))) * u := by
        have hbb : 0 ≤ bb := Real.sqrt_nonneg _
        have hint0 : 0 ≤ ∫ z in ball c ρ, |s z| := integral_nonneg fun _ => abs_nonneg _
        gcongr
    _ = η * (√K * ρ + Cf * √Drop.unitArea * u) * a + Cf * u / ρ ^ 2 * bb := by
        field_simp
        ring

/-! ### The low frequency bound for charges near the centre -/

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- **The low frequency bound** of `posDim_sub_penalty_le_negCount` for charges in `V` supported
on sites `I ⊆ J` within `u < ρ/4` of `c`, with zero sum, when the exterior potential is `≤ η²`
on `B(c, ρ)`: one may take `θ_D ≥ 32π|I| α²/λ` and `u_D ≥ 32π|I| β²/λ`, with
`α = η(√K ρ + C_f |B_1|^{1/2} u)` and `β = C_f u ρ^{-2}`. -/
theorem lowFreq_of_disk {K Cf : ℝ} (hK0 : 0 < K) (hK : NearBound K) (hCf0 : 0 < Cf)
    (hCf : FarBound Cf) (hg : 0 < g) (hZ : IsPot g Z) (J I : Finset (Fin m)) (hIJ : I ⊆ J)
    {V : Submodule ℝ (Fin m → ℝ)} (hVI : ∀ v ∈ V, (∀ i, i ∉ I → v i = 0) ∧ ∑ i, v i = 0)
    {c : Plane} {ρ u η : ℝ} (hρ : 0 < ρ) (huρ : u < ρ / 4) (hη : 0 ≤ η)
    (hI : ∀ i ∈ I, dist (x i) c ≤ u)
    (hYD : ∀ᵐ y, y ∈ ball c ρ → (coreSet g b x J)ᶜ.indicator Z y ≤ η ^ 2)
    {lam' θD uD : ℝ} (hlam' : 0 < lam')
    (hθD : 32 * π * I.card * (η * (√K * ρ + Cf * √Drop.unitArea * u)) ^ 2 / lam' ≤ θD)
    (huD : 32 * π * I.card * (Cf * u / ρ ^ 2) ^ 2 / lam' ≤ uD) {k : ℝ} (hk : 0 < k) (f : L2)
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
  set ψ := srcPot k (fun z => √(Y z) * w z)
  set â := chargeOn g b Z x J f
  set α := η * (√K * ρ + Cf * √Drop.unitArea * u)
  set β := Cf * u / ρ ^ 2
  set X := ∫ y in ball c ρ, w y ^ 2
  set P := ∫ y in ball c ρ, ψ y ^ 2
  have hX : 0 ≤ X := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hδ : 0 < g * lam' / 4 := by positivity
  have hosc : ∀ i ∈ I, |ψ (x i) - ((2 * π)⁻¹ * besselK0 (k * ρ) *
      (∫ z in ball c ρ, √(Y z) * w z) +
        srcPot k ((ball c ρ)ᶜ.indicator fun z => √(Y z) * w z) c)| ≤ α * √X + β * √P :=
    fun i hi => abs_field_sub_le hK0 hK hCf0 hCf hg hY w hk hρ huρ hη hYD (hI i hi)
  have hmain := two_mul_sum_le_of_osc (ψv := fun i => ψ (x i)) hIJ (hVI _ hf).1 (hVI _ hf).2
    hosc (Real.sqrt_nonneg (4 * π * g)) hδ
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

end Deletion

end LTSmallExp.Local
