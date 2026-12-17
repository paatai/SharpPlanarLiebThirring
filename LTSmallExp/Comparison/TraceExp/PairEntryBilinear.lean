import LTSmallExp.Comparison.TraceExp.PairEntryKernel

/-!
# Pair entries: the bilinear approximation (paper, lines 1738–1745)

For two sources `u, v` about centers `c, c'` at distance `D` and a radial kernel `𝒦`, the coupling
`∬ u(y) 𝒦(|y − w|) v(w) dy dw` is `(∫u)(∫v) 𝒦(D)` up to an error controlled by the first
absolute displacement moments with exponential weight, `m(u) = ∫ |u(y)| kδ e^{kδ}`,
`δ = |y − c|`, and by the kernel integrals of the sources outside the discs of radius `D/8` about
their centers (paper, lines 1741–1745: the mean value theorem for displacements at most `D/4`,
the tails beyond).

For `y, w` within `D/8` of their centers, `||y − w| − D| ≤ δ + δ' ≤ D/4`, and the hypothesis
`|𝒦(ρ) − 𝒦(D)| ≤ E kδ e^{kδ}` with `k(δ + δ') e^{k(δ + δ')} = kδ e^{kδ} e^{kδ'} + e^{kδ} kδ' e^{kδ'}`
and `e^{kδ} ≤ 1 + kδ e^{kδ}` gives the term `E (m(u)(‖v‖₁ + m(v)) + (‖u‖₁ + m(u)) m(v))`. The mass
outside the discs is at most `16 m(·)` when `kD ≥ 1/2`; the remaining kernel integrals are bounded
by the tail hypotheses, for `y` far from `c` after exchanging the order of integration.

The statement is over `ℝ` and `ℂ` alike (`RCLike`): it serves the real entries on the segment
between two marks (kernels `K₀(k·)` and `P(k·)`) and the complex entries (kernel `K₀(e^z ·)`).
-/

open MeasureTheory Set Filter Metric

noncomputable section

namespace LTSmallExp.Comparison

namespace PairEntry

/-- The weight `kδ e^{kδ}`, `δ = |y − c|`, of the first absolute displacement moment. -/
def momWt (k : ℝ) (c y : Plane) : ℝ := k * dist y c * Real.exp (k * dist y c)

lemma momWt_nonneg {k : ℝ} (hk : 0 ≤ k) (c y : Plane) : 0 ≤ momWt k c y := by
  unfold momWt; positivity

lemma measurable_momWt (k : ℝ) (c : Plane) : Measurable (momWt k c) := by
  unfold momWt; fun_prop

/-- `e^{kδ} ≤ 1 + kδ e^{kδ}`. -/
lemma exp_le_one_add_momWt {k : ℝ} (hk : 0 ≤ k) (c y : Plane) :
    Real.exp (k * dist y c) ≤ 1 + momWt k c y := by
  unfold momWt
  have hs : 0 ≤ k * dist y c := by positivity
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k * dist y c)))
    (Real.exp_pos (k * dist y c)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith

/-- Outside the disc of radius `R` with `kR ≥ 1/16`, the mass is at most `16` times the
first moment. -/
lemma setIntegral_compl_ball_le {f : Plane → ℝ} {k R : ℝ} {c : Plane} (hk : 0 < k)
    (hR : 1 / 16 ≤ k * R) (hf0 : ∀ y, 0 ≤ f y) (hfi : Integrable f)
    (hfm : Integrable fun y => f y * momWt k c y) :
    ∫ y in (ball c R)ᶜ, f y ≤ 16 * ∫ y, f y * momWt k c y := by
  have hpt : ∀ y ∈ (ball c R)ᶜ, f y ≤ 16 * (f y * momWt k c y) := by
    intro y hy
    have hy' : R ≤ dist y c := not_lt.1 hy
    have h1 : 1 ≤ 16 * (k * dist y c) := by nlinarith
    have h2 : 1 ≤ Real.exp (k * dist y c) := Real.one_le_exp (by positivity)
    have h3 : 1 ≤ 16 * momWt k c y := by
      unfold momWt; nlinarith
    nlinarith [hf0 y]
  calc ∫ y in (ball c R)ᶜ, f y ≤ ∫ y in (ball c R)ᶜ, 16 * (f y * momWt k c y) :=
        setIntegral_mono_on hfi.integrableOn (hfm.const_mul 16).integrableOn
          measurableSet_ball.compl hpt
    _ ≤ ∫ y, 16 * (f y * momWt k c y) :=
        setIntegral_le_integral (hfm.const_mul 16)
          (Eventually.of_forall fun y => mul_nonneg (by norm_num)
            (mul_nonneg (hf0 y) (momWt_nonneg hk.le c y)))
    _ = 16 * ∫ y, f y * momWt k c y := integral_const_mul _ _

lemma integrable_mul_exp {f : Plane → ℝ} {k : ℝ} {c : Plane} (hk : 0 ≤ k) (hfm' : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (hfi : Integrable f) (hfm : Integrable fun y => f y * momWt k c y) :
    Integrable fun y => f y * Real.exp (k * dist y c) := by
  refine (hfi.add hfm).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 y) (Real.exp_pos _).le)]
  have := mul_le_mul_of_nonneg_left (exp_le_one_add_momWt hk c y) (hf0 y)
  simp only [Pi.add_apply]; linarith

/-- `∫ f e^{kδ} ≤ ∫ f + m(f)`. -/
lemma integral_mul_exp_le {f : Plane → ℝ} {k : ℝ} {c : Plane} (hk : 0 ≤ k) (hfm' : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (hfi : Integrable f) (hfm : Integrable fun y => f y * momWt k c y) :
    ∫ y, f y * Real.exp (k * dist y c) ≤ (∫ y, f y) + ∫ y, f y * momWt k c y := by
  rw [← integral_add hfi hfm]
  refine integral_mono (integrable_mul_exp hk hfm' hf0 hfi hfm) (hfi.add hfm) fun y => ?_
  have := mul_le_mul_of_nonneg_left (exp_le_one_add_momWt hk c y) (hf0 y)
  linarith

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The inner integral for `y` near its center: the mean value part on the disc about `c'` and
the tail part outside. -/
lemma norm_inner_near_le {v : Plane → 𝕜} {𝒦 : ℝ → 𝕜} {c c' y : Plane} {k E τ' : ℝ}
    (hk : 0 < k) (hkD : 1 / 2 ≤ k * dist c c') (hE : 0 ≤ E) (hv : Measurable v)
    (hvi : Integrable v) (hvm : Integrable fun w => ‖v w‖ * momWt k c' w)
    (hnear : ∀ ρ δ, |ρ - dist c c'| ≤ δ → δ ≤ dist c c' / 4 →
      ‖𝒦 ρ - 𝒦 (dist c c')‖ ≤ E * (k * δ * Real.exp (k * δ)))
    (hKv : Integrable fun w => 𝒦 (dist y w) * v w)
    (hpot : Integrable fun w => ‖𝒦 (dist y w)‖ * ‖v w‖)
    (hτ' : ∫ w in (ball c' (dist c c' / 8))ᶜ, ‖𝒦 (dist y w)‖ * ‖v w‖ ≤ τ')
    (hy : y ∈ ball c (dist c c' / 8)) :
    ‖∫ w, (𝒦 (dist y w) - 𝒦 (dist c c')) * v w‖ ≤
      E * (momWt k c y * ((∫ w, ‖v w‖) + ∫ w, ‖v w‖ * momWt k c' w) +
        Real.exp (k * dist y c) * ∫ w, ‖v w‖ * momWt k c' w) + τ' +
        16 * ‖𝒦 (dist c c')‖ * ∫ w, ‖v w‖ * momWt k c' w := by
  set D := dist c c'
  set N' := ball c' (D / 8)
  set KD := 𝒦 D
  have hvn : Measurable fun w => ‖v w‖ := hv.norm
  have hint : Integrable fun w => (𝒦 (dist y w) - KD) * v w := by
    have : (fun w => (𝒦 (dist y w) - KD) * v w) = fun w => 𝒦 (dist y w) * v w - KD * v w := by
      funext w; ring
    rw [this]; exact hKv.sub (hvi.const_mul KD)
  have hexp := integrable_mul_exp hk.le hvn (fun w => norm_nonneg _) hvi.norm hvm
  set g : Plane → ℝ := fun w => E * (momWt k c y * (‖v w‖ * Real.exp (k * dist w c')) +
    Real.exp (k * dist y c) * (‖v w‖ * momWt k c' w)) with hg
  have hgi : Integrable g :=
    ((hexp.const_mul _).add (hvm.const_mul _)).const_mul E
  have hg0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg hE (add_nonneg
    (mul_nonneg (momWt_nonneg hk.le c y) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (momWt_nonneg hk.le c' w))))
  have hy' : dist y c < D / 8 := hy
  -- the mean value part
  have hnearpt : ∀ w ∈ N', ‖(𝒦 (dist y w) - KD) * v w‖ ≤ g w := by
    intro w hw
    have hw' : dist w c' < D / 8 := hw
    have hd : |dist y w - D| ≤ dist y c + dist w c' := by
      have := dist_dist_dist_le y w c c'
      rwa [Real.dist_eq] at this
    have hK := hnear (dist y w) (dist y c + dist w c') hd (by linarith)
    rw [norm_mul]
    have he : k * (dist y c + dist w c') * Real.exp (k * (dist y c + dist w c')) =
        momWt k c y * Real.exp (k * dist w c') + Real.exp (k * dist y c) * momWt k c' w := by
      unfold momWt; rw [mul_add, Real.exp_add]; ring
    calc ‖𝒦 (dist y w) - KD‖ * ‖v w‖ ≤
          E * (k * (dist y c + dist w c') * Real.exp (k * (dist y c + dist w c'))) * ‖v w‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
      _ = g w := by rw [he, hg]; ring
  have hA : ‖∫ w in N', (𝒦 (dist y w) - KD) * v w‖ ≤
      E * (momWt k c y * ((∫ w, ‖v w‖) + ∫ w, ‖v w‖ * momWt k c' w) +
        Real.exp (k * dist y c) * ∫ w, ‖v w‖ * momWt k c' w) := by
    calc ‖∫ w in N', (𝒦 (dist y w) - KD) * v w‖ ≤ ∫ w in N', ‖(𝒦 (dist y w) - KD) * v w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in N', g w :=
          setIntegral_mono_on hint.norm.integrableOn hgi.integrableOn measurableSet_ball hnearpt
      _ ≤ ∫ w, g w := setIntegral_le_integral hgi (Eventually.of_forall hg0)
      _ = E * (momWt k c y * (∫ w, ‖v w‖ * Real.exp (k * dist w c')) +
            Real.exp (k * dist y c) * ∫ w, ‖v w‖ * momWt k c' w) := by
          simp only [hg]
          rw [integral_const_mul, integral_add (hexp.const_mul _) (hvm.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ?_
            (momWt_nonneg hk.le c y)) _) hE
          exact integral_mul_exp_le hk.le hvn (fun w => norm_nonneg _) hvi.norm hvm
  -- the tail part
  have hB : ‖∫ w in N'ᶜ, (𝒦 (dist y w) - KD) * v w‖ ≤
      τ' + 16 * ‖KD‖ * ∫ w, ‖v w‖ * momWt k c' w := by
    have h16 : ∫ w in N'ᶜ, ‖v w‖ ≤ 16 * ∫ w, ‖v w‖ * momWt k c' w :=
      setIntegral_compl_ball_le hk (by rw [mul_div_assoc']; linarith) (fun w => norm_nonneg _)
        hvi.norm hvm
    calc ‖∫ w in N'ᶜ, (𝒦 (dist y w) - KD) * v w‖ ≤ ∫ w in N'ᶜ, ‖(𝒦 (dist y w) - KD) * v w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in N'ᶜ, (‖𝒦 (dist y w)‖ * ‖v w‖ + ‖KD‖ * ‖v w‖) := by
          refine setIntegral_mono_on hint.norm.integrableOn
            (hpot.add (hvi.norm.const_mul _)).integrableOn measurableSet_ball.compl
            fun w _ => ?_
          rw [norm_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ = (∫ w in N'ᶜ, ‖𝒦 (dist y w)‖ * ‖v w‖) + ‖KD‖ * ∫ w in N'ᶜ, ‖v w‖ := by
          rw [integral_add hpot.integrableOn (hvi.norm.const_mul _).integrableOn,
            integral_const_mul]
      _ ≤ τ' + ‖KD‖ * (16 * ∫ w, ‖v w‖ * momWt k c' w) := by
          gcongr
      _ = τ' + 16 * ‖KD‖ * ∫ w, ‖v w‖ * momWt k c' w := by ring
  rw [← integral_add_compl measurableSet_ball hint]
  calc ‖(∫ w in N', (𝒦 (dist y w) - KD) * v w) + ∫ w in N'ᶜ, (𝒦 (dist y w) - KD) * v w‖
      ≤ ‖∫ w in N', (𝒦 (dist y w) - KD) * v w‖ + ‖∫ w in N'ᶜ, (𝒦 (dist y w) - KD) * v w‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith [hA, hB]

/-- The inner integral, crude bound. -/
lemma norm_inner_le {v : Plane → 𝕜} {𝒦 : ℝ → 𝕜} {y : Plane} {KD : 𝕜} (hvi : Integrable v)
    (hKv : Integrable fun w => 𝒦 (dist y w) * v w)
    (hpot : Integrable fun w => ‖𝒦 (dist y w)‖ * ‖v w‖) :
    ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ ≤ (∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖) + ‖KD‖ * ∫ w, ‖v w‖ := by
  have hint : Integrable fun w => (𝒦 (dist y w) - KD) * v w := by
    have : (fun w => (𝒦 (dist y w) - KD) * v w) = fun w => 𝒦 (dist y w) * v w - KD * v w := by
      funext w; ring
    rw [this]; exact hKv.sub (hvi.const_mul KD)
  calc ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ ≤ ∫ w, ‖(𝒦 (dist y w) - KD) * v w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w, (‖𝒦 (dist y w)‖ * ‖v w‖ + ‖KD‖ * ‖v w‖) := by
        refine integral_mono hint.norm (hpot.add (hvi.norm.const_mul _)) fun w => ?_
        rw [norm_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by rw [integral_add hpot (hvi.norm.const_mul _), integral_const_mul]

/-- The far part of the outer integral, by exchanging the order of integration. -/
lemma setIntegral_far_le {u v : Plane → 𝕜} {𝒦 : ℝ → 𝕜} {S : Set Plane} {τ : ℝ}
    (hS : MeasurableSet S) (hu : Measurable u) (hv : Measurable v) (h𝒦 : Measurable 𝒦)
    (hvi : Integrable v)
    (hτ : ∀ w, IntegrableOn (fun y => ‖u y‖ * ‖𝒦 (dist y w)‖) S ∧
      ∫ y in S, ‖u y‖ * ‖𝒦 (dist y w)‖ ≤ τ) :
    ∫ y in S, ‖u y‖ * ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖ ≤ τ * ∫ w, ‖v w‖ := by
  set f : Plane → Plane → ℝ := fun y w => ‖u y‖ * ‖𝒦 (dist y w)‖ * ‖v w‖ with hf
  have hfm : Measurable (Function.uncurry f) :=
    ((hu.comp measurable_fst).norm.mul (h𝒦.comp (measurable_fst.dist measurable_snd)).norm).mul
      (hv.comp measurable_snd).norm
  have hG : Measurable fun w => ∫ y in S, ‖u y‖ * ‖𝒦 (dist y w)‖ := by
    have : Measurable (Function.uncurry fun (w y : Plane) => ‖u y‖ * ‖𝒦 (dist y w)‖) :=
      (hu.comp measurable_snd).norm.mul (h𝒦.comp (measurable_snd.dist measurable_fst)).norm
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable
  have hτ0 : ∀ w, 0 ≤ ∫ y in S, ‖u y‖ * ‖𝒦 (dist y w)‖ := fun w =>
    setIntegral_nonneg hS fun y _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hprod : Integrable (Function.uncurry f) ((volume.restrict S).prod volume) := by
    refine (integrable_prod_iff' hfm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun w => (hτ w).1.mul_const ‖v w‖, ?_⟩
    refine (hvi.norm.const_mul τ).mono'
      (hfm.norm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict S)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have e : ∫ y in S, ‖Function.uncurry f (y, w)‖ =
        (∫ y in S, ‖u y‖ * ‖𝒦 (dist y w)‖) * ‖v w‖ := by
      rw [← integral_mul_const]
      congr 1; funext y
      simp only [Function.uncurry_apply_pair, hf, norm_mul, norm_norm]
    rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτ0 w) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hτ w).2 (norm_nonneg _)
  have hGi : Integrable fun w => (∫ y in S, ‖u y‖ * ‖𝒦 (dist y w)‖) * ‖v w‖ := by
    refine (hvi.norm.const_mul τ).mono' (hG.mul hv.norm).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτ0 w) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hτ w).2 (norm_nonneg _)
  calc ∫ y in S, ‖u y‖ * ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖ = ∫ y in S, ∫ w, f y w := by
        congr 1; funext y
        rw [← integral_const_mul]
        congr 1; funext w
        simp only [hf]; ring
    _ = ∫ w, ∫ y in S, f y w := integral_integral_swap hprod
    _ = ∫ w, (∫ y in S, ‖u y‖ * ‖𝒦 (dist y w)‖) * ‖v w‖ := by
        congr 1; funext w
        rw [← integral_mul_const]
    _ ≤ ∫ w, τ * ‖v w‖ :=
        integral_mono hGi (hvi.norm.const_mul τ)
          fun w => mul_le_mul_of_nonneg_right (hτ w).2 (norm_nonneg _)
    _ = τ * ∫ w, ‖v w‖ := integral_const_mul _ _

/-- **The bilinear approximation** (paper, lines 1738–1745). Let `u, v` be integrable sources
about centers `c, c'` at distance `D`, and `𝒦` a radial kernel with
`|𝒦(ρ) − 𝒦(D)| ≤ E kδ e^{kδ}` for `|ρ − D| ≤ δ ≤ D/4`, where `kD ≥ 1/2`. Write
`m(u) = ∫ |u(y)| kδ e^{kδ}`, `δ = |y − c|`, for the first absolute displacement moment with
exponential weight, and let `τ, τ'` bound the kernel integrals of `|u|, |v|` outside the discs of
radius `D/8` about the centers, and `B` the kernel potential of `|v|`. Then
`|∬ u(y) 𝒦(|y − w|) v(w) − (∫u)(∫v) 𝒦(D)| ≤ E (m(u)(‖v‖₁ + m(v)) + (‖u‖₁ + m(u)) m(v))
+ ‖u‖₁ τ' + ‖v‖₁ τ + 16 |𝒦(D)| (‖u‖₁ m(v) + ‖v‖₁ m(u))`. -/
theorem norm_coupling_sub_le {u v : Plane → 𝕜} {𝒦 : ℝ → 𝕜} {c c' : Plane} {k E B τ τ' : ℝ}
    (hk : 0 < k) (hkD : 1 / 2 ≤ k * dist c c') (hE : 0 ≤ E)
    (hu : Measurable u) (hv : Measurable v) (h𝒦 : Measurable 𝒦)
    (hui : Integrable u) (hvi : Integrable v)
    (hum : Integrable fun y => ‖u y‖ * momWt k c y)
    (hvm : Integrable fun w => ‖v w‖ * momWt k c' w)
    (hnear : ∀ ρ δ, |ρ - dist c c'| ≤ δ → δ ≤ dist c c' / 4 →
      ‖𝒦 ρ - 𝒦 (dist c c')‖ ≤ E * (k * δ * Real.exp (k * δ)))
    (hpot : ∀ y, Integrable fun w => ‖𝒦 (dist y w)‖ * ‖v w‖)
    (hpotB : ∀ y, ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖ ≤ B)
    (hτ : ∀ w, IntegrableOn (fun y => ‖u y‖ * ‖𝒦 (dist y w)‖) (ball c (dist c c' / 8))ᶜ ∧
      ∫ y in (ball c (dist c c' / 8))ᶜ, ‖u y‖ * ‖𝒦 (dist y w)‖ ≤ τ)
    (hτ' : ∀ y, ∫ w in (ball c' (dist c c' / 8))ᶜ, ‖𝒦 (dist y w)‖ * ‖v w‖ ≤ τ') :
    ‖(∫ y, u y * ∫ w, 𝒦 (dist y w) * v w) - (∫ y, u y) * (∫ w, v w) * 𝒦 (dist c c')‖ ≤
      E * ((∫ y, ‖u y‖ * momWt k c y) * ((∫ w, ‖v w‖) + ∫ w, ‖v w‖ * momWt k c' w) +
        ((∫ y, ‖u y‖) + ∫ y, ‖u y‖ * momWt k c y) * ∫ w, ‖v w‖ * momWt k c' w) +
      (∫ y, ‖u y‖) * τ' + (∫ w, ‖v w‖) * τ +
      16 * ‖𝒦 (dist c c')‖ * ((∫ y, ‖u y‖) * (∫ w, ‖v w‖ * momWt k c' w) +
        (∫ w, ‖v w‖) * ∫ y, ‖u y‖ * momWt k c y) := by
  set D := dist c c' with hD
  set KD := 𝒦 D
  set N := ball c (D / 8)
  set nu := ∫ y, ‖u y‖
  set nv := ∫ w, ‖v w‖
  set mu := ∫ y, ‖u y‖ * momWt k c y
  set mv := ∫ w, ‖v w‖ * momWt k c' w
  have hKv : ∀ y, Integrable fun w => 𝒦 (dist y w) * v w := fun y =>
    (hpot y).mono' ((h𝒦.comp (measurable_const.dist measurable_id)).mul hv).aestronglyMeasurable
      (Eventually.of_forall fun w => le_of_eq (norm_mul _ _))
  have hF : Measurable (Function.uncurry fun (y w : Plane) => 𝒦 (dist y w) * v w) :=
    (h𝒦.comp (measurable_fst.dist measurable_snd)).mul (hv.comp measurable_snd)
  have hFI : Measurable (Function.uncurry fun (y w : Plane) => (𝒦 (dist y w) - KD) * v w) :=
    ((h𝒦.comp (measurable_fst.dist measurable_snd)).sub measurable_const).mul
      (hv.comp measurable_snd)
  have hPm : Measurable fun y => ∫ w, 𝒦 (dist y w) * v w :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hIm : Measurable fun y => ∫ w, (𝒦 (dist y w) - KD) * v w :=
    (hFI.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hUP : Integrable fun y => u y * ∫ w, 𝒦 (dist y w) * v w := by
    refine (hui.norm.mul_const B).mono' (hu.mul hPm).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (le_of_eq_of_le (by simp only [norm_mul]) (hpotB y))) (norm_nonneg _)
  have hIeq : ∀ y, (∫ w, 𝒦 (dist y w) * v w) - (∫ w, v w) * KD =
      ∫ w, (𝒦 (dist y w) - KD) * v w := by
    intro y
    have : (fun w => (𝒦 (dist y w) - KD) * v w) = fun w => 𝒦 (dist y w) * v w - KD * v w := by
      funext w; ring
    rw [this, integral_sub (hKv y) (hvi.const_mul KD), integral_const_mul, mul_comm KD]
  have heq : (∫ y, u y * ∫ w, 𝒦 (dist y w) * v w) - (∫ y, u y) * (∫ w, v w) * KD =
      ∫ y, u y * ∫ w, (𝒦 (dist y w) - KD) * v w := by
    rw [mul_assoc, ← integral_mul_const, ← integral_sub hUP (hui.mul_const _)]
    congr 1; funext y
    rw [← mul_sub, hIeq]
  -- the inner integral is bounded
  have hIb : ∀ y, ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ ≤ B + ‖KD‖ * nv := fun y =>
    (norm_inner_le hvi (hKv y) (hpot y)).trans (by linarith [hpotB y])
  have hJi : Integrable fun y => ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ := by
    refine (hui.norm.mul_const (B + ‖KD‖ * nv)).mono' (hu.norm.mul hIm.norm).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hIb y) (norm_nonneg _)
  -- the near part of the outer integral
  have hexp := integrable_mul_exp hk.le hu.norm (fun y => norm_nonneg _) hui.norm hum
  set G : Plane → ℝ := fun y => ‖u y‖ * (E * (momWt k c y * (nv + mv) +
    Real.exp (k * dist y c) * mv) + τ' + 16 * ‖KD‖ * mv) with hG
  have hGi : Integrable G := by
    have : G = fun y => E * ((nv + mv) * (‖u y‖ * momWt k c y) +
        mv * (‖u y‖ * Real.exp (k * dist y c))) + (τ' + 16 * ‖KD‖ * mv) * ‖u y‖ := by
      funext y; simp only [hG]; ring
    rw [this]
    exact (((hum.const_mul _).add (hexp.const_mul _)).const_mul E).add (hui.norm.const_mul _)
  have hmv0 : 0 ≤ mv := integral_nonneg fun w => mul_nonneg (norm_nonneg _)
    (momWt_nonneg hk.le c' w)
  have hnv0 : 0 ≤ nv := integral_nonneg fun w => norm_nonneg _
  have hτ'0 : 0 ≤ τ' := le_trans (setIntegral_nonneg measurableSet_ball.compl fun w _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hτ' c)
  have hG0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (norm_nonneg _) (by
    have := momWt_nonneg hk.le c y
    have := Real.exp_pos (k * dist y c)
    positivity)
  have hnear' : ∫ y in N, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ ≤
      E * (mu * (nv + mv) + (nu + mu) * mv) + nu * τ' + 16 * ‖KD‖ * (nu * mv) := by
    calc ∫ y in N, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ ≤ ∫ y in N, G y :=
          setIntegral_mono_on hJi.integrableOn hGi.integrableOn measurableSet_ball
            fun y hy => mul_le_mul_of_nonneg_left (norm_inner_near_le hk hkD hE hv hvi hvm hnear
              (hKv y) (hpot y) (hτ' y) hy) (norm_nonneg _)
      _ ≤ ∫ y, G y := setIntegral_le_integral hGi (Eventually.of_forall hG0)
      _ = E * ((nv + mv) * mu + mv * ∫ y, ‖u y‖ * Real.exp (k * dist y c)) +
            (τ' + 16 * ‖KD‖ * mv) * nu := by
          have i1 : Integrable fun y => (nv + mv) * (‖u y‖ * momWt k c y) := hum.const_mul _
          have i2 : Integrable fun y => mv * (‖u y‖ * Real.exp (k * dist y c)) :=
            hexp.const_mul _
          have i12 : Integrable fun y => (nv + mv) * (‖u y‖ * momWt k c y) +
              mv * (‖u y‖ * Real.exp (k * dist y c)) := i1.add i2
          have i3 : Integrable fun y => E * ((nv + mv) * (‖u y‖ * momWt k c y) +
              mv * (‖u y‖ * Real.exp (k * dist y c))) := i12.const_mul E
          have i4 : Integrable fun y => (τ' + 16 * ‖KD‖ * mv) * ‖u y‖ := hui.norm.const_mul _
          calc ∫ y, G y = ∫ y, (E * ((nv + mv) * (‖u y‖ * momWt k c y) +
                mv * (‖u y‖ * Real.exp (k * dist y c))) + (τ' + 16 * ‖KD‖ * mv) * ‖u y‖) := by
                congr 1; funext y; simp only [hG]; ring
            _ = _ := by
                rw [integral_add i3 i4, integral_const_mul, integral_add i1 i2,
                  integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ E * ((nv + mv) * mu + mv * (nu + mu)) + (τ' + 16 * ‖KD‖ * mv) * nu := by
          gcongr
          exact integral_mul_exp_le hk.le hu.norm (fun y => norm_nonneg _) hui.norm hum
      _ = E * (mu * (nv + mv) + (nu + mu) * mv) + nu * τ' + 16 * ‖KD‖ * (nu * mv) := by ring
  -- the far part of the outer integral
  have hfar : ∫ y in Nᶜ, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ ≤
      nv * τ + 16 * ‖KD‖ * (nv * mu) := by
    have hPn : Integrable fun y => ‖u y‖ * ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖ := by
      have hm : Measurable fun y => ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖ := by
        have : Measurable (Function.uncurry fun (y w : Plane) => ‖𝒦 (dist y w)‖ * ‖v w‖) :=
          (h𝒦.comp (measurable_fst.dist measurable_snd)).norm.mul (hv.comp measurable_snd).norm
        exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      refine (hui.norm.mul_const B).mono' (hu.norm.mul hm).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (hpotB y) (norm_nonneg _)
    have h16 : ∫ y in Nᶜ, ‖u y‖ ≤ 16 * mu :=
      setIntegral_compl_ball_le hk (by rw [mul_div_assoc']; linarith) (fun y => norm_nonneg _)
        hui.norm hum
    calc ∫ y in Nᶜ, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖
        ≤ ∫ y in Nᶜ, (‖u y‖ * ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖) + ‖KD‖ * nv * ‖u y‖ :=
          setIntegral_mono_on hJi.integrableOn (hPn.add (hui.norm.const_mul _)).integrableOn
            measurableSet_ball.compl fun y _ => by
              have := mul_le_mul_of_nonneg_left (norm_inner_le (KD := KD) hvi (hKv y) (hpot y))
                (norm_nonneg (u y))
              linarith
      _ = (∫ y in Nᶜ, ‖u y‖ * ∫ w, ‖𝒦 (dist y w)‖ * ‖v w‖) + ‖KD‖ * nv * ∫ y in Nᶜ, ‖u y‖ := by
          rw [integral_add hPn.integrableOn (hui.norm.const_mul _).integrableOn,
            integral_const_mul]
      _ ≤ τ * nv + ‖KD‖ * nv * (16 * mu) := by
          gcongr
          exact setIntegral_far_le measurableSet_ball.compl hu hv h𝒦 hvi hτ
      _ = nv * τ + 16 * ‖KD‖ * (nv * mu) := by ring
  rw [heq]
  calc ‖∫ y, u y * ∫ w, (𝒦 (dist y w) - KD) * v w‖
      ≤ ∫ y, ‖u y * ∫ w, (𝒦 (dist y w) - KD) * v w‖ := norm_integral_le_integral_norm _
    _ = ∫ y, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ := by simp only [norm_mul]
    _ = (∫ y in N, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖) +
          ∫ y in Nᶜ, ‖u y‖ * ‖∫ w, (𝒦 (dist y w) - KD) * v w‖ :=
        (integral_add_compl measurableSet_ball hJi).symm
    _ ≤ _ := by linarith [hnear', hfar]

end PairEntry

end LTSmallExp.Comparison
