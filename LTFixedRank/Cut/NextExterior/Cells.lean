import LTFixedRank.Cut.NextExterior.Defs

/-!
# The cells of the next stage

`poleCells_extend`: the background cells of the next stage. The old poles keep their seeds and
receive the additions `Z` (Minkowski for the `Lᵖ` bound, additivity for the logarithmic moment);
the new poles have seeds `Y` (whose seed fields are the hypotheses) and additions `Z`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace PoleCellsExt

theorem rescale_add (s : ℝ) (x₀ : Plane) (f g : Plane → ℝ) :
    rescale s x₀ (f + g) = rescale s x₀ f + rescale s x₀ g := by
  funext x; simp only [rescale, Pi.add_apply]; ring

theorem rescale_zero_add (s : ℝ) (x₀ : Plane) (g : Plane → ℝ) :
    rescale s x₀ ((0 : Plane → ℝ) + g) = rescale s x₀ g := by
  rw [zero_add]

theorem measurable_rescale {f : Plane → ℝ} (hf : Measurable f) (s : ℝ) (x₀ : Plane) :
    Measurable (rescale s x₀ f) :=
  measurable_const.mul (hf.comp (measurable_const.add (measurable_const_smul _)))

theorem rescale_nonneg {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℝ) (x₀ : Plane) (x : Plane) :
    0 ≤ rescale s x₀ f x :=
  mul_nonneg (sq_nonneg _) (hf _)

theorem lpNorm_eq_toReal {γ : ℝ} (hγ : 0 < γ) {f : Plane → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : MemLp f (ENNReal.ofReal (1 + γ))) :
    lpNorm γ f = (eLpNorm f (ENNReal.ofReal (1 + γ))).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp; linarith) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _),
    ENNReal.toReal_ofReal (by linarith)]
  simp only [lpNorm, potInt, Measure.restrict_univ, Exps.p, one_div]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp [Real.norm_eq_abs, abs_of_nonneg (hf0 x)])

/-- Minkowski for `lpNorm` of nonnegative measurable functions (no integrability needed: a
non-`Lᵖ` sum has `lpNorm = 0`). -/
theorem lpNorm_add_le {γ : ℝ} (hγ : 0 < γ) {f g : Plane → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    lpNorm γ (f + g) ≤ lpNorm γ f + lpNorm γ g := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + γ) := ENNReal.one_le_ofReal.2 (by linarith)
  have hnn : ∀ h : Plane → ℝ, (∀ x, 0 ≤ h x) → 0 ≤ lpNorm γ h := fun h hh =>
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hh x) _) _
  have hfg0 : ∀ x, 0 ≤ (f + g) x := fun x => add_nonneg (hf0 x) (hg0 x)
  by_cases hfg : MemLp (f + g) (ENNReal.ofReal (1 + γ))
  · have hf : MemLp f (ENNReal.ofReal (1 + γ)) :=
      hfg.of_le hfm.aestronglyMeasurable (Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 x), abs_of_nonneg (hfg0 x)]
        exact le_add_of_nonneg_right (hg0 x))
    have hg : MemLp g (ENNReal.ofReal (1 + γ)) :=
      hfg.of_le hgm.aestronglyMeasurable (Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (hg0 x), abs_of_nonneg (hfg0 x)]
        exact le_add_of_nonneg_left (hf0 x))
    rw [lpNorm_eq_toReal hγ hfg0 hfg, lpNorm_eq_toReal hγ hf0 hf, lpNorm_eq_toReal hγ hg0 hg,
      ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hp1)
  · have hni : ¬ Integrable fun x => (f + g) x ^ Exps.p γ := by
      intro hi
      apply hfg
      rw [← integrable_norm_rpow_iff (hfm.add hgm).aestronglyMeasurable (by simp; linarith)
        ENNReal.ofReal_ne_top]
      refine hi.congr (Eventually.of_forall fun x => ?_)
      simp [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hf0 x) (hg0 x)), Exps.p,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)]
    have h0 : lpNorm γ (f + g) = 0 := by
      simp only [lpNorm, potInt, Measure.restrict_univ]
      rw [integral_undef hni, Real.zero_rpow (by have := Exps.p_pos hγ; positivity)]
    rw [h0]
    exact add_nonneg (hnn f hf0) (hnn g hg0)

end PoleCellsExt

open PoleCellsExt in
theorem poleCells_extend {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) {W₀ W : ℕ → Plane → ℝ} {npole d : ℕ}
    {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ} (P₀ : PoleCells γ W₀ npole X s)
    (Xn : ℕ → Fin d → Plane) (sn : ℕ → Fin d → ℝ) (hsn : ∀ n l, 0 < sn n l)
    (Y : ℕ → Fin d → Plane → ℝ) (ρn : ℕ → Fin d → ℝ) (hρn : ∀ n l, 0 < ρn n l)
    (hYm : ∀ n l, Measurable (Y n l)) (hY0 : ∀ n l x, 0 ≤ Y n l x)
    (hYp : ∀ n l, MemLp (Y n l) (ENNReal.ofReal (1 + γ n))) (hYi : ∀ n l, Integrable (Y n l))
    (hYmass : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      ENNReal.ofReal (c * γ n) ≤ ∫⁻ x, ENNReal.ofReal (Y n l x) ∧
      ∫⁻ x, ENNReal.ofReal (Y n l x) ≤ ENNReal.ofReal (C * γ n))
    (hYprice : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l,
      price (γ n) (rescale (sn n l) (Xn n l) (Y n l)) Set.univ ≤ C)
    (hYsupp : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, Y n l x ≠ 0 →
      γ n * Real.log (2 + sn n l * ‖x - Xn n l‖) ≤ C)
    (hYpair : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y n l x * Y n l y *
      Real.log (sn n l * ‖x - y‖ / ρn n l) ^ 2) ≤ ENNReal.ofReal ε)
    (hρlog : ∃ C : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, γ n * |Real.log (ρn n l)| ≤ C)
    (Z : ℕ → Fin (npole + d) → Plane → ℝ) (hZm : ∀ n i, Measurable (Z n i)) (hZ0 : ∀ n i x, 0 ≤ Z n i x)
    (hZp : ∀ n i, MemLp (Z n i) (ENNReal.ofReal (1 + γ n))) (hZi : ∀ n i, Integrable (Z n i))
    (hZlp : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, lpNorm (γ n)
      (rescale (Fin.append (s n) (sn n) i) (Fin.append (X n) (Xn n) i) (Z n i)) ≤ ε * γ n)
    (hZlog : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫⁻ x, ENNReal.ofReal (Z n i x *
      (1 + γ n * Real.log (2 + Fin.append (s n) (sn n) i * ‖x - Fin.append (X n) (Xn n) i‖)) ^ 2) ≤
      ENNReal.ofReal (ε * γ n))
    (hsum : ∀ n, W n = W₀ n + ∑ l, Y n l + ∑ i, Z n i)
    (hdisj : ∀ n, Pairwise fun i i' => Disjoint
      (Function.support (Fin.append (fun l => P₀.seed n l + P₀.add n l) (Y n) i + Z n i))
      (Function.support (Fin.append (fun l => P₀.seed n l + P₀.add n l) (Y n) i' + Z n i')))
    (hseedZ : ∀ n i, Disjoint (Function.support (Fin.append (P₀.seed n) (Y n) i))
      (Function.support (Fin.append (P₀.add n) (fun _ => 0) i + Z n i))) :
    ∃ P : PoleCells γ W (npole + d) (fun n => Fin.append (X n) (Xn n))
      (fun n => Fin.append (s n) (sn n)),
      (∀ n i, P.seed n i = Fin.append (P₀.seed n) (Y n) i) ∧
      (∀ n i, P.add n i = Fin.append (P₀.add n) (fun _ => 0) i + Z n i) := by
  obtain ⟨c₀, C₀, hc₀, hm₀⟩ := P₀.seed_mass
  obtain ⟨c₁, C₁, hc₁, hm₁⟩ := hYmass
  obtain ⟨Cp₀, hp₀⟩ := P₀.seed_price
  obtain ⟨Cp₁, hp₁⟩ := hYprice
  obtain ⟨Cs₀, hs₀⟩ := P₀.seed_support
  obtain ⟨Cs₁, hs₁⟩ := hYsupp
  obtain ⟨Cr₀, hr₀⟩ := P₀.ρ_log
  obtain ⟨Cr₁, hr₁⟩ := hρlog
  have hsum' : ∀ n i, Fin.append (P₀.seed n) (Y n) i + (Fin.append (P₀.add n) (fun _ => 0) i + Z n i) =
      Fin.append (fun l => P₀.seed n l + P₀.add n l) (Y n) i + Z n i := by
    intro n i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [Fin.append_left]; abel
    · simp only [Fin.append_right]; abel
  refine ⟨{
    seed := fun n => Fin.append (P₀.seed n) (Y n)
    add := fun n i => Fin.append (P₀.add n) (fun _ => 0) i + Z n i
    ρ := fun n => Fin.append (P₀.ρ n) (ρn n)
    ρ_pos := fun n i => Fin.addCases (fun l => by simpa using P₀.ρ_pos n l)
      (fun l => by simpa using hρn n l) i
    seed_measurable := fun n i => Fin.addCases (fun l => by simpa using P₀.seed_measurable n l)
      (fun l => by simpa using hYm n l) i
    add_measurable := fun n i => Fin.addCases
      (fun l => by simpa using (P₀.add_measurable n l).add (hZm n _))
      (fun l => by simpa using hZm n _) i
    seed_nonneg := fun n i => Fin.addCases (fun l => by simpa using P₀.seed_nonneg n l)
      (fun l => by simpa using hY0 n l) i
    add_nonneg := fun n i => Fin.addCases
      (fun l x => by simpa using add_nonneg (P₀.add_nonneg n l x) (hZ0 n _ x))
      (fun l x => by simpa using hZ0 n _ x) i
    seed_memLp := fun n i => Fin.addCases (fun l => by simpa using P₀.seed_memLp n l)
      (fun l => by simpa using hYp n l) i
    add_memLp := fun n i => Fin.addCases
      (fun l => by simpa using (P₀.add_memLp n l).add (hZp n _))
      (fun l => by simpa using hZp n _) i
    seed_integrable := fun n i => Fin.addCases (fun l => by simpa using P₀.seed_integrable n l)
      (fun l => by simpa using hYi n l) i
    add_integrable := fun n i => Fin.addCases
      (fun l => by simpa using (P₀.add_integrable n l).add (hZi n _))
      (fun l => by simpa using hZi n _) i
    sum := fun n => by
      rw [hsum n, P₀.sum n]
      simp only [hsum', Finset.sum_add_distrib, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
    seed_add_disjoint := fun n i => hseedZ n i
    disjoint := fun n i i' hii' => by
      simp only [hsum']
      exact hdisj n hii'
    seed_mass := ⟨min c₀ c₁, max C₀ C₁, lt_min hc₀ hc₁, by
      filter_upwards [hm₀, hm₁] with n h0 h1
      intro i
      have hγn := (hγ n).le
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Fin.append_left]
        refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) (h0 l).1,
          (h0 l).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hγn
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hγn
      · simp only [Fin.append_right]
        refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) (h1 l).1,
          (h1 l).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hγn
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hγn⟩
    seed_price := ⟨max Cp₀ Cp₁, by
      filter_upwards [hp₀, hp₁] with n h0 h1
      intro i
      exact Fin.addCases (fun l => by simpa using (h0 l).trans (le_max_left _ _))
        (fun l => by simpa using (h1 l).trans (le_max_right _ _)) i⟩
    seed_support := ⟨max Cs₀ Cs₁, by
      filter_upwards [hs₀, hs₁] with n h0 h1
      intro i
      exact Fin.addCases
        (fun l x hx => by
          simp only [Fin.append_left] at hx ⊢
          exact (h0 l x hx).trans (le_max_left _ _))
        (fun l x hx => by
          simp only [Fin.append_right] at hx ⊢
          exact (h1 l x hx).trans (le_max_right _ _)) i⟩
    seed_pair := fun ε hε => by
      filter_upwards [P₀.seed_pair ε hε, hYpair ε hε] with n h0 h1
      intro i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simpa using h0 l
      · simpa using h1 l
    ρ_log := ⟨max Cr₀ Cr₁, by
      filter_upwards [hr₀, hr₁] with n h0 h1
      intro i
      exact Fin.addCases (fun l => by simpa using (h0 l).trans (le_max_left _ _))
        (fun l => by simpa using (h1 l).trans (le_max_right _ _)) i⟩
    add_lp := fun ε hε => by
      filter_upwards [P₀.add_lp (ε / 2) (half_pos hε), hZlp (ε / 2) (half_pos hε)] with n h0 h1
      intro i
      have hγn := hγ n
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · have h1l := h1 (Fin.castAdd d l)
        simp only [Fin.append_left] at h1l ⊢
        rw [rescale_add]
        refine (lpNorm_add_le hγn (measurable_rescale (P₀.add_measurable n l) _ _)
          (measurable_rescale (hZm n _) _ _) (rescale_nonneg (P₀.add_nonneg n l) _ _)
          (rescale_nonneg (hZ0 n _) _ _)).trans ?_
        linarith [h0 l]
      · have h1l := h1 (Fin.natAdd npole l)
        simp only [Fin.append_right] at h1l ⊢
        rw [rescale_zero_add]
        nlinarith
    add_log := fun ε hε => by
      filter_upwards [P₀.add_log (ε / 2) (half_pos hε), hZlog (ε / 2) (half_pos hε)] with n h0 h1
      intro i
      have hγn := hγ n
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · have h1l := h1 (Fin.castAdd d l)
        simp only [Fin.append_left, Pi.add_apply] at h1l ⊢
        set w : Plane → ℝ := fun x => (1 + γ n * Real.log (2 + s n l * ‖x - X n l‖)) ^ 2
        have hsplit : ∀ x, ENNReal.ofReal ((P₀.add n l x + Z n (Fin.castAdd d l) x) * w x) =
            ENNReal.ofReal (P₀.add n l x * w x) +
              ENNReal.ofReal (Z n (Fin.castAdd d l) x * w x) := by
          intro x
          rw [← ENNReal.ofReal_add (mul_nonneg (P₀.add_nonneg n l x) (sq_nonneg _))
            (mul_nonneg (hZ0 n _ x) (sq_nonneg _)), add_mul]
        have hwm : Measurable w := by
          simp only [w]
          exact (measurable_const.add (measurable_const.mul (Real.measurable_log.comp
            (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const).norm))))).pow_const 2
        have hm : Measurable fun a => ENNReal.ofReal (P₀.add n l a * w a) :=
          ((P₀.add_measurable n l).mul hwm).ennreal_ofReal
        rw [lintegral_congr hsplit, lintegral_add_left hm]
        calc _ ≤ ENNReal.ofReal (ε / 2 * γ n) + ENNReal.ofReal (ε / 2 * γ n) := add_le_add (h0 l) h1l
          _ = ENNReal.ofReal (ε * γ n) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      · have h1l := h1 (Fin.natAdd npole l)
        simp only [Fin.append_right, Pi.add_apply, Pi.zero_apply, zero_add] at h1l ⊢
        exact h1l.trans (ENNReal.ofReal_le_ofReal (by nlinarith)) }, fun n i => rfl,
    fun n i => rfl⟩

end LTFixedRank
