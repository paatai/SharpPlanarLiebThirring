import LTFixedRank.Spectral.Resolvent.Extensions
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The strip continuation in `log u`: analyticity, strip bounds, Cauchy bounds

For the resolvent `R = R_u` at a base momentum `u > 0` with `u² ‖R‖ ≤ C₀`, and bounded `L, Rr`
with `u ‖L R‖ ≤ K₁`, `u ‖R Rr‖ ≤ K₂` (for `L = √Y`, `Rr = √Y` these are the Gram bounds
`‖u R √Y‖ ≤ C √γ`, so `K₁ K₂ = C γ`), the matrix elements
`logEntry τ = ⟪g, L R_{u e^τ} Rr h⟫`, continued through `stripEntry` with `s = u² e^{2τ}`, are:

* complex-analytic on the disc `|τ| < ρ₁ = min (1/2) (1/(16 C₀))` (`logEntry_differentiableOn`),
  which contains the strip piece `t + i y` around the real point;
* within `8 K₁ K₂ ‖g‖ ‖h‖ |τ|` of their value at `τ = 0` (`norm_logEntry_sub_le`);
* equal to `⟪g, L R_{u e^t} Rr h⟫` for real `t` (`logEntry_ofReal`);
* hence (Cauchy) `|dⁿ/dtⁿ ⟪g, L R_{u e^t} Rr h⟫|_{t=0}| ≤ 8 K₁ K₂ ‖g‖ ‖h‖ n! ρ^{1-n}` for `n ≥ 1`,
  `ρ = ρ₁ / 2` (`norm_iteratedDeriv_resolventEntry_le`). The blocks' `‖A'‖ + ‖A''‖ ≤ C γ` is
  `n = 1, 2`, at every base point of the window.
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The continued matrix element `⟪g, L R_{u e^τ} Rr h⟫` in the variable `τ = log(v/u)`. -/
def logEntry (R L Rr : L2 →L[ℝ] L2) (u : ℝ) (g h : L2) (τ : ℂ) : ℂ :=
  stripEntry R L (R ∘L Rr) (u ^ 2) g h (((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * τ))

/-- The analyticity radius `min (1/2) (1/(16 C₀))`. -/
def stripRadius (C₀ : ℝ) : ℝ := min (1 / 2) (1 / (16 * C₀))

variable {R L Rr : L2 →L[ℝ] L2} {u C₀ K₁ K₂ : ℝ}

lemma stripRadius_pos (hC₀ : 0 < C₀) : 0 < stripRadius C₀ := by
  unfold stripRadius; positivity

lemma norm_exp_two_sub_one_le {τ : ℂ} (hτ : ‖τ‖ ≤ 1 / 2) :
    ‖Complex.exp (2 * τ) - 1‖ ≤ 4 * ‖τ‖ := by
  have h : ‖2 * τ‖ ≤ 1 := by rw [norm_mul]; norm_num; linarith
  calc ‖Complex.exp (2 * τ) - 1‖ ≤ 2 * ‖2 * τ‖ := Complex.norm_exp_sub_one_le h
    _ = 4 * ‖τ‖ := by rw [norm_mul]; norm_num; ring

lemma norm_shiftParam_le {τ : ℂ} (hτ : ‖τ‖ < stripRadius C₀) (hu : 0 < u) :
    ‖((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * τ) - ((u ^ 2 : ℝ) : ℂ)‖ ≤ u ^ 2 * (4 * ‖τ‖) := by
  have h12 : ‖τ‖ ≤ 1 / 2 := hτ.le.trans (min_le_left _ _)
  rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  gcongr
  exact norm_exp_two_sub_one_le h12

lemma C₀_mul_four_mul_le (hC₀ : 0 < C₀) {τ : ℂ} (hτ : ‖τ‖ < stripRadius C₀) :
    C₀ * (4 * ‖τ‖) ≤ 1 / 4 := by
  have : ‖τ‖ ≤ 1 / (16 * C₀) := hτ.le.trans (min_le_right _ _)
  have h2 : C₀ * ‖τ‖ ≤ 1 / 16 := by
    calc C₀ * ‖τ‖ ≤ C₀ * (1 / (16 * C₀)) := by gcongr
      _ = 1 / 16 := by field_simp
  nlinarith

lemma norm_R_le (hu : 0 < u) (hR : u ^ 2 * ‖R‖ ≤ C₀) : ‖R‖ ≤ C₀ / u ^ 2 := by
  rw [le_div_iff₀ (by positivity)]; linarith

/-- **Analyticity on the disc.** -/
theorem logEntry_differentiableOn (hu : 0 < u) (hC₀ : 0 < C₀) (hR : u ^ 2 * ‖R‖ ≤ C₀)
    (g h : L2) :
    DifferentiableOn ℂ (logEntry R L Rr u g h) (ball 0 (stripRadius C₀)) := by
  have hr : ‖R‖ * (u ^ 2 / (2 * C₀)) < 1 := by
    calc ‖R‖ * (u ^ 2 / (2 * C₀)) ≤ C₀ / u ^ 2 * (u ^ 2 / (2 * C₀)) := by
          gcongr; exact norm_R_le hu hR
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hs := stripEntry_differentiableOn_proof R L (R ∘L Rr) (u ^ 2) g h hr
  refine hs.comp ((differentiable_const _).mul ((differentiable_const _).mul
    differentiable_id).cexp).differentiableOn fun τ hτ => ?_
  rw [mem_ball, dist_zero_right] at hτ
  rw [mem_ball, dist_eq_norm]
  calc ‖((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * τ) - ((u ^ 2 : ℝ) : ℂ)‖ ≤ u ^ 2 * (4 * ‖τ‖) :=
        norm_shiftParam_le hτ hu
    _ ≤ u ^ 2 * (1 / (4 * C₀)) := by
        gcongr
        have := C₀_mul_four_mul_le hC₀ hτ
        rw [le_div_iff₀ (by positivity)]; linarith
    _ < u ^ 2 / (2 * C₀) := by
        rw [mul_one_div]
        exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

lemma logEntry_zero (g h : L2) :
    logEntry R L Rr u g h 0 = ((⟪g, (L ∘L R ∘L Rr) h⟫_ℝ : ℝ) : ℂ) := by
  unfold logEntry stripEntry
  rw [mul_zero, Complex.exp_zero, mul_one, sub_self, neg_zero, tsum_eq_single 0]
  · simp only [pow_zero, one_mul]
    rfl
  · intro n hn
    rw [zero_pow hn, zero_mul]

/-- **The strip bound.** -/
theorem norm_logEntry_sub_le (hu : 0 < u) (hC₀ : 0 < C₀) (hR : u ^ 2 * ‖R‖ ≤ C₀)
    (hLR : u * ‖L ∘L R‖ ≤ K₁) (hRR : u * ‖R ∘L Rr‖ ≤ K₂) (g h : L2) {τ : ℂ}
    (hτ : ‖τ‖ < stripRadius C₀) :
    ‖logEntry R L Rr u g h τ - logEntry R L Rr u g h 0‖ ≤ 8 * K₁ * K₂ * ‖g‖ * ‖h‖ * ‖τ‖ := by
  set s : ℂ := ((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * τ) - ((u ^ 2 : ℝ) : ℂ)
  set w := 4 * ‖τ‖
  have hs : ‖s‖ ≤ u ^ 2 * w := norm_shiftParam_le hτ hu
  have hCw : C₀ * w ≤ 1 / 4 := C₀_mul_four_mul_le hC₀ hτ
  have hK₁ : 0 ≤ K₁ := (by positivity : (0 : ℝ) ≤ u * ‖L ∘L R‖).trans hLR
  have hK₂ : 0 ≤ K₂ := (by positivity : (0 : ℝ) ≤ u * ‖R ∘L Rr‖).trans hRR
  have hRn := norm_R_le hu hR
  set e : ℕ → ℝ := fun n => ⟪g, (L ∘L (R ^ n) ∘L (R ∘L Rr)) h⟫_ℝ
  -- bound on the terms with `n ≥ 1`
  have he : ∀ m : ℕ, |e (m + 1)| ≤ ‖g‖ * ‖h‖ * (K₁ / u) * (C₀ / u ^ 2) ^ m * (K₂ / u) := by
    intro m
    have hop : (L ∘L (R ^ (m + 1)) ∘L (R ∘L Rr)) h = (L ∘L R) ((R ^ m) ((R ∘L Rr) h)) := by
      rw [pow_succ']; rfl
    have h1 : ‖L ∘L R‖ ≤ K₁ / u := by rw [le_div_iff₀ hu]; linarith
    have h2 : ‖R ∘L Rr‖ ≤ K₂ / u := by rw [le_div_iff₀ hu]; linarith
    calc |e (m + 1)| ≤ ‖g‖ * ‖(L ∘L (R ^ (m + 1)) ∘L (R ∘L Rr)) h‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖L ∘L R‖ * (‖R‖ ^ m * (‖R ∘L Rr‖ * ‖h‖))) := by
          rw [hop]
          gcongr
          refine ((L ∘L R).le_opNorm _).trans ?_
          gcongr
          refine (norm_pow_apply_le R m _).trans ?_
          gcongr
          exact (R ∘L Rr).le_opNorm h
      _ ≤ ‖g‖ * ((K₁ / u) * ((C₀ / u ^ 2) ^ m * ((K₂ / u) * ‖h‖))) := by gcongr
      _ = _ := by ring
  have hterm : ∀ m : ℕ, ‖(-s) ^ (m + 1) * ((e (m + 1) : ℝ) : ℂ)‖ ≤
      K₁ * K₂ * ‖g‖ * ‖h‖ * w * (C₀ * w) ^ m := by
    intro m
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖s‖ ^ (m + 1) * |e (m + 1)|
        ≤ (u ^ 2 * w) ^ (m + 1) * (‖g‖ * ‖h‖ * (K₁ / u) * (C₀ / u ^ 2) ^ m * (K₂ / u)) := by
          gcongr; exact he m
      _ = K₁ * K₂ * ‖g‖ * ‖h‖ * w * (C₀ * w) ^ m *
            (((u ^ 2) ^ m * ((u ^ 2) ^ m)⁻¹) * (u ^ 2 * (u ^ 2)⁻¹)) := by
          rw [div_pow]; ring
      _ = K₁ * K₂ * ‖g‖ * ‖h‖ * w * (C₀ * w) ^ m := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), mul_inv_cancel₀ (by positivity)]
          ring
  have hw0 : 0 ≤ C₀ * w := by positivity
  have hgeom := (hasSum_geometric_of_lt_one hw0 (by linarith)).mul_left
    (K₁ * K₂ * ‖g‖ * ‖h‖ * w)
  have hsum : Summable fun n : ℕ => (-s) ^ n * ((e n : ℝ) : ℂ) := by
    refine (summable_nat_add_iff 1).1 ?_
    exact Summable.of_norm_bounded hgeom.summable hterm
  have hdiff : logEntry R L Rr u g h τ - logEntry R L Rr u g h 0 =
      ∑' m : ℕ, (-s) ^ (m + 1) * ((e (m + 1) : ℝ) : ℂ) := by
    rw [logEntry_zero]
    unfold logEntry stripEntry
    rw [hsum.tsum_eq_zero_add]
    simp only [pow_zero, one_mul]
    change ((e 0 : ℝ) : ℂ) + _ - _ = _
    have : ((⟪g, (L ∘L R ∘L Rr) h⟫_ℝ : ℝ) : ℂ) = ((e 0 : ℝ) : ℂ) := by
      simp only [e, pow_zero]; rfl
    rw [this]; ring
  rw [hdiff]
  calc ‖∑' m : ℕ, (-s) ^ (m + 1) * ((e (m + 1) : ℝ) : ℂ)‖
      ≤ K₁ * K₂ * ‖g‖ * ‖h‖ * w * (1 - C₀ * w)⁻¹ := tsum_of_norm_bounded hgeom hterm
    _ ≤ K₁ * K₂ * ‖g‖ * ‖h‖ * w * 2 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    _ = 8 * K₁ * K₂ * ‖g‖ * ‖h‖ * ‖τ‖ := by simp only [w]; ring

/-- **Cauchy bounds** at the centre: for `n ≥ 1`, with `ρ = stripRadius C₀ / 2`,
`‖dⁿ logEntry(0)‖ ≤ n! (8 K₁ K₂ ‖g‖ ‖h‖ ρ) / ρⁿ`. -/
theorem norm_iteratedDeriv_logEntry_le (hu : 0 < u) (hC₀ : 0 < C₀) (hR : u ^ 2 * ‖R‖ ≤ C₀)
    (hLR : u * ‖L ∘L R‖ ≤ K₁) (hRR : u * ‖R ∘L Rr‖ ≤ K₂) (g h : L2) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n (logEntry R L Rr u g h) 0‖ ≤
      n.factorial * (8 * K₁ * K₂ * ‖g‖ * ‖h‖ * (stripRadius C₀ / 2)) /
        (stripRadius C₀ / 2) ^ n := by
  set ρ := stripRadius C₀ / 2
  have hρ0 : 0 < ρ := by have := stripRadius_pos hC₀; positivity
  set F := logEntry R L Rr u g h
  set G : ℂ → ℂ := fun τ => -F 0 + F τ
  have hG : iteratedDeriv n G 0 = iteratedDeriv n F 0 := iteratedDeriv_const_add (by omega) _
  rw [← hG]
  have hdiff : DifferentiableOn ℂ G (ball 0 (stripRadius C₀)) :=
    (differentiableOn_const _).add (logEntry_differentiableOn hu hC₀ hR g h)
  have hcl : DiffContOnCl ℂ G (ball 0 ρ) := by
    refine (hdiff.mono ?_).diffContOnCl
    rw [closure_ball _ hρ0.ne']
    exact closedBall_subset_ball (by simp only [ρ]; linarith [stripRadius_pos hC₀])
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0 hcl fun τ hτ => ?_
  rw [mem_sphere_iff_norm, sub_zero] at hτ
  have hlt : ‖τ‖ < stripRadius C₀ := by rw [hτ]; simp only [ρ]; linarith [stripRadius_pos hC₀]
  have := norm_logEntry_sub_le hu hC₀ hR hLR hRR g h hlt
  simp only [G]
  rw [neg_add_eq_sub, ← hτ]
  exact this

/-- Real and complex iterated derivatives agree for a holomorphic extension. -/
theorem ofReal_iteratedDeriv_eq {F : ℂ → ℂ} {φ : ℝ → ℝ} {ρ : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hφ : ∀ t : ℝ, |t| < ρ → F t = φ t) :
    ∀ n : ℕ, ∀ t : ℝ, |t| < ρ → ((iteratedDeriv n φ t : ℝ) : ℂ) = iteratedDeriv n F t := by
  intro n
  induction n with
  | zero => intro t ht; simp [hφ t ht]
  | succ n ih =>
    intro t ht
    set ψ := iteratedDeriv n φ
    set Fn := iteratedDeriv n F
    have hball : ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
    have hFn : AnalyticOnNhd ℂ Fn (ball 0 ρ) := by
      simp only [Fn, iteratedDeriv_eq_iterate]
      exact (hF.analyticOnNhd isOpen_ball).iterated_deriv n
    have hd : HasDerivAt (fun s : ℝ => Fn s) (deriv Fn t) t :=
      ((hFn _ hball).differentiableAt.hasDerivAt).comp_ofReal
    have hopen : IsOpen {s : ℝ | |s| < ρ} := isOpen_lt continuous_abs continuous_const
    have hev : (fun s : ℝ => Fn s) =ᶠ[nhds t] fun s : ℝ => ((ψ s : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact (ih s hs).symm
    have hd' : HasDerivAt (fun s : ℝ => ((ψ s : ℝ) : ℂ)) (deriv Fn t) t := hd.congr_of_eventuallyEq
      hev.symm
    have hre : HasDerivAt ψ (deriv Fn t).re t := by
      have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd')
      have e : (⇑Complex.reCLM ∘ fun s : ℝ => ((ψ s : ℝ) : ℂ)) = ψ :=
        funext fun s => by simp
      rw [e, Complex.reCLM_apply] at this
      exact this
    have hd'' := hre.ofReal_comp
    have huniq : deriv Fn t = (((deriv Fn t).re : ℝ) : ℂ) := hd'.unique hd''
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hre.deriv]
    exact huniq.symm

/-- The real iterated derivatives of a function with a holomorphic extension are differentiable,
with the next iterated derivative as derivative. -/
theorem hasDerivAt_iteratedDeriv_of_ofReal {F : ℂ → ℂ} {φ : ℝ → ℝ} {ρ : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hφ : ∀ t : ℝ, |t| < ρ → F t = φ t) (n : ℕ) {t : ℝ}
    (ht : |t| < ρ) : HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n + 1) φ t) t := by
  set ψ := iteratedDeriv n φ
  set Fn := iteratedDeriv n F
  have hball : ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hFn : AnalyticOnNhd ℂ Fn (ball 0 ρ) := by
    simp only [Fn, iteratedDeriv_eq_iterate]
    exact (hF.analyticOnNhd isOpen_ball).iterated_deriv n
  have hd : HasDerivAt (fun s : ℝ => Fn s) (deriv Fn t) t :=
    ((hFn _ hball).differentiableAt.hasDerivAt).comp_ofReal
  have hopen : IsOpen {s : ℝ | |s| < ρ} := isOpen_lt continuous_abs continuous_const
  have hev : (fun s : ℝ => Fn s) =ᶠ[nhds t] fun s : ℝ => ((ψ s : ℝ) : ℂ) := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact (ofReal_iteratedDeriv_eq hF hφ n s hs).symm
  have hd' : HasDerivAt (fun s : ℝ => ((ψ s : ℝ) : ℂ)) (deriv Fn t) t :=
    hd.congr_of_eventuallyEq hev.symm
  have hre : HasDerivAt ψ (deriv Fn t).re t := by
    have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd')
    have e : (⇑Complex.reCLM ∘ fun s : ℝ => ((ψ s : ℝ) : ℂ)) = ψ :=
      funext fun s => by simp
    rw [e, Complex.reCLM_apply] at this
    exact this
  rw [iteratedDeriv_succ, hre.deriv]
  exact hre

/-- On the real axis the continuation is the resolvent entry. -/
theorem logEntry_ofReal {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hspec : SolvesWeak W u (resolvent W u)) (hu : 0 < u) (hC₀ : 0 < C₀)
    (hR : u ^ 2 * ‖resolvent W u‖ ≤ C₀) (L Rr : L2 →L[ℝ] L2) (g h : L2) {t : ℝ}
    (ht : |t| < stripRadius C₀) :
    logEntry (resolvent W u) L Rr u g h t =
      ((⟪g, (L ∘L resolvent W (u * Real.exp t) ∘L Rr) h⟫_ℝ : ℝ) : ℂ) := by
  have htC : ‖((t : ℝ) : ℂ)‖ < stripRadius C₀ := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hv2 : ((((u * Real.exp t) ^ 2 : ℝ)) : ℂ) = ((u ^ 2 : ℝ) : ℂ) * Complex.exp (2 * t) := by
    push_cast
    rw [mul_pow, ← Complex.exp_nat_mul]
    norm_num
  have hsh := norm_shiftParam_le (C₀ := C₀) htC hu
  rw [← hv2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hsh
  have huv : ‖resolvent W u‖ * |(u * Real.exp t) ^ 2 - u ^ 2| < 1 := by
    calc ‖resolvent W u‖ * |(u * Real.exp t) ^ 2 - u ^ 2|
        ≤ C₀ / u ^ 2 * (u ^ 2 * (4 * ‖((t : ℝ) : ℂ)‖)) := by
          gcongr; exact norm_R_le hu hR
      _ = C₀ * (4 * ‖((t : ℝ) : ℂ)‖) := by field_simp
      _ ≤ 1 / 4 := C₀_mul_four_mul_le hC₀ htC
      _ < 1 := by norm_num
  have := (stripEntry_resolvent_proof hγ hW hWm hW0 hspec (by positivity) huv L Rr g h).2
  unfold logEntry
  rw [← hv2]
  exact this

/-- **Real-variable Cauchy bounds** for the resolvent entries in `t = log(v/u)`: for `n ≥ 1`,
`|dⁿ/dtⁿ ⟪g, L R_{u e^t} Rr h⟫ at t = 0| ≤ n! (8 K₁ K₂ ‖g‖ ‖h‖ ρ) / ρⁿ`, `ρ = stripRadius C₀ / 2`. -/
theorem abs_iteratedDeriv_resolventEntry_le {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hspec : SolvesWeak W u (resolvent W u)) (hu : 0 < u) (hC₀ : 0 < C₀)
    (hR : u ^ 2 * ‖resolvent W u‖ ≤ C₀) (hLR : u * ‖L ∘L resolvent W u‖ ≤ K₁)
    (hRR : u * ‖resolvent W u ∘L Rr‖ ≤ K₂) (g h : L2) {n : ℕ} (hn : 1 ≤ n) :
    |iteratedDeriv n (fun t : ℝ => ⟪g, (L ∘L resolvent W (u * Real.exp t) ∘L Rr) h⟫_ℝ) 0| ≤
      n.factorial * (8 * K₁ * K₂ * ‖g‖ * ‖h‖ * (stripRadius C₀ / 2)) /
        (stripRadius C₀ / 2) ^ n := by
  have htr := ofReal_iteratedDeriv_eq (logEntry_differentiableOn hu hC₀ hR (L := L) (Rr := Rr) g h)
    (fun t ht => logEntry_ofReal hγ hW hWm hW0 hspec hu hC₀ hR L Rr g h ht) n 0
    (by rw [abs_zero]; exact stripRadius_pos hC₀)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, htr]
  simpa using norm_iteratedDeriv_logEntry_le hu hC₀ hR hLR hRR g h hn

end LTFixedRank
