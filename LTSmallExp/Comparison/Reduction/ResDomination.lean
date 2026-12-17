import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Comparison.TraceExp.ElimColBS

/-!
# Section 9: domination of the complex free resolvent by the real one

At real momentum `σ > 0` the free resolvent `G(σ) = (−Δ + σ)⁻¹` on `L²(ℝ²; ℂ)` is convolution
with the free kernel `G_{√σ} ≥ 0` (`freeResC_ofReal_ae_eq`). In the sector `|Im s| < Re s` the
free resolvent at complex `s` is dominated pointwise by the real one at `Re s − |Im s|`:
`|G(s)H| ≤ G(Re s − |Im s|)|H|` a.e. (`ofReal_norm_freeResC_le`).

Write `σ = Re s` and `ε = |Im s| < σ`. The first resolvent identity gives the Neumann series
`G(s) = Σ_{m ≥ 0} (σ − s)^m G(σ)^{m+1}` and `G(σ − ε) = Σ_{m ≥ 0} ε^m G(σ)^{m+1}`, convergent in
operator norm since `‖G(σ)‖ ≤ 1/σ` and `|σ − s| = ε` (`ResDom.tendsto_neumann`). As `G(σ)` has a
nonnegative kernel, `|G(σ)^{m+1}H| ≤ Re G(σ)^{m+1}F` a.e. whenever `|H| ≤ Re F` a.e.
(`ResDom.norm_pow_freeResC_ofReal_le_re`); with `F = |H|` the partial sums of the first series are
dominated by those of the second, which increase. Along a subsequence both series converge a.e.

## Main statements
* `freeResC_ofReal_ae_eq`: `G(σ)H = G_{√σ} * H` for real `σ > 0`.
* `ofReal_norm_freeResC_le`: `|G(s)H| ≤ G_{√(Re s − |Im s|)} * h` a.e. whenever `|H| ≤ h` a.e.
* `ofReal_norm_inner_freeResC_le`: `|⟪F, G(s)H⟫| ≤ ∫ f (G_{√(Re s − |Im s|)} * h)` whenever
  `|F| ≤ f` and `|H| ≤ h` a.e.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C complexL2 freeKernel)

namespace ResDom

/-! ### The kernel of the free resolvent at real momentum -/

/-- For a.e. `x` the integrand `y ↦ G_u(x − y) F(y)` of the convolution is integrable. -/
theorem ae_integrable_freeKernel_mul {u : ℝ} (hu : 0 < u) (F : L2C) :
    ∀ᵐ x, Integrable (fun y => (freeKernel u (x - y) : ℂ) * (F : Plane → ℂ) y) := by
  filter_upwards [LTFixedRank.ae_integrable_kernel
    (LTFixedRank.isBoundedKernel_freeKernel hu).aestronglyMeasurable
    (LTFixedRank.kernelBound_freeKernel hu) (Lp.memLp F).norm] with x hx
  refine Integrable.mono' hx ?_ (Eventually.of_forall fun y => ?_)
  · exact (Complex.measurable_ofReal.comp ((LTFixedRank.measurable_freeKernel u).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (LTFixedRank.freeKernel_nonneg _ _)]

end ResDom

open ResDom

/-- At real positive momentum the free resolvent is convolution with the free kernel. -/
theorem freeResC_ofReal_ae_eq {σ : ℝ} (hσ : 0 < σ) (H : L2C) :
    (freeResC (σ : ℂ) H : Plane → ℂ) =ᵐ[volume]
      fun x => ∫ y, (freeKernel (Real.sqrt σ) (x - y) : ℂ) * (H : Plane → ℂ) y := by
  set u := Real.sqrt σ with hu_def
  have hu : 0 < u := Real.sqrt_pos.2 hσ
  have hσu : (σ : ℂ) = ((u ^ 2 : ℝ) : ℂ) := by rw [hu_def, Real.sq_sqrt hσ.le]
  set a := reL2 H
  set b := reL2 (-(Complex.I • H))
  have hab : ∀ᵐ y, (H : Plane → ℂ) y = (a y : ℂ) + Complex.I * (b y : ℂ) := by
    filter_upwards [ElimReal.coeFn_reL2 H, ElimReal.coeFn_reL2 (-(Complex.I • H)),
      Lp.coeFn_neg (Complex.I • H), Lp.coeFn_smul Complex.I H] with y h1 h2 h3 h4
    rw [h1, h2, h3, Pi.neg_apply, h4, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp
  have hk := (LTFixedRank.isBoundedKernel_freeKernel hu).aestronglyMeasurable
  have hkb := LTFixedRank.kernelBound_freeKernel hu
  rw [hσu, ElimReal.apply_eq_of_complexL2 (freeResC_complexL2_of_pos hu) H]
  filter_upwards [Lp.coeFn_add (complexL2 (LTFixedRank.resolvent 0 u a))
      (Complex.I • complexL2 (LTFixedRank.resolvent 0 u b)),
    Lp.coeFn_smul Complex.I (complexL2 (LTFixedRank.resolvent 0 u b)),
    LTFixedRank.coeFn_complexL2 (LTFixedRank.resolvent 0 u a),
    LTFixedRank.coeFn_complexL2 (LTFixedRank.resolvent 0 u b),
    resolvent_zero_ae_eq hu a, resolvent_zero_ae_eq hu b,
    LTFixedRank.ae_integrable_kernel hk hkb (Lp.memLp a),
    LTFixedRank.ae_integrable_kernel hk hkb (Lp.memLp b)] with x h1 h2 h3 h4 h5 h6 ia ib
  have ia' : Integrable fun y => freeKernel u (x - y) * a y := ia
  have ib' : Integrable fun y => freeKernel u (x - y) * b y := ib
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul]
  have e : ∫ y, (freeKernel u (x - y) : ℂ) * (H : Plane → ℂ) y =
      ∫ y, (((freeKernel u (x - y) * a y : ℝ) : ℂ) +
        Complex.I * ((freeKernel u (x - y) * b y : ℝ) : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hab] with y hy
    rw [hy]
    push_cast
    ring
  have ia'' : Integrable fun y => ((freeKernel u (x - y) * a y : ℝ) : ℂ) := ia'.ofReal
  have ib'' : Integrable fun y => Complex.I * ((freeKernel u (x - y) * b y : ℝ) : ℂ) :=
    (ib'.ofReal (𝕜 := ℂ)).const_mul Complex.I
  rw [e, integral_add ia'' ib'', integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]

namespace ResDom

/-- At real momentum `|H| ≤ Re F` a.e. gives `|G(σ)H| ≤ Re G(σ)F` a.e. -/
theorem norm_freeResC_ofReal_le_re {σ : ℝ} (hσ : 0 < σ) {H F : L2C}
    (hHF : ∀ᵐ y, ‖(H : Plane → ℂ) y‖ ≤ ((F : Plane → ℂ) y).re) :
    ∀ᵐ x, ‖(freeResC (σ : ℂ) H : Plane → ℂ) x‖ ≤ ((freeResC (σ : ℂ) F : Plane → ℂ) x).re := by
  filter_upwards [freeResC_ofReal_ae_eq hσ H, freeResC_ofReal_ae_eq hσ F,
    ae_integrable_freeKernel_mul (Real.sqrt_pos.2 hσ) F] with x h1 h2 hint
  rw [h1, h2]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hre
  rw [← hre]
  refine norm_integral_le_of_norm_le ?_ ?_
  · have h := hint.re
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact h
  · filter_upwards [hHF] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (LTFixedRank.freeKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hy (LTFixedRank.freeKernel_nonneg _ _)

/-- The iterates: `|H| ≤ Re F` a.e. gives `|G(σ)^m H| ≤ Re G(σ)^m F` a.e. -/
theorem norm_pow_freeResC_ofReal_le_re {σ : ℝ} (hσ : 0 < σ) {H F : L2C}
    (hHF : ∀ᵐ y, ‖(H : Plane → ℂ) y‖ ≤ ((F : Plane → ℂ) y).re) (m : ℕ) :
    ∀ᵐ x, ‖((freeResC (σ : ℂ) ^ m) H : Plane → ℂ) x‖ ≤
      (((freeResC (σ : ℂ) ^ m) F : Plane → ℂ) x).re := by
  induction m with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hHF
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact norm_freeResC_ofReal_le_re hσ ih

/-! ### Neumann series -/

/-- If `B = A + c B A`, then `B = Σ_{m < n} c^m A^{m+1} + c^n B A^n`. -/
theorem eq_sum_add_of_eq {A B : L2C →L[ℂ] L2C} {c : ℂ} (hAB : B = A + c • (B * A)) (n : ℕ) :
    B = ∑ m ∈ Finset.range n, c ^ m • A ^ (m + 1) + c ^ n • (B * A ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : c ^ n • (B * A ^ n) = c ^ n • A ^ (n + 1) + c ^ (n + 1) • (B * A ^ (n + 1)) := by
      conv_lhs => rw [hAB]
      rw [add_mul, smul_mul_assoc, mul_assoc, ← pow_succ', smul_add, smul_smul, ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc, ← e]
    exact ih

theorem norm_pow_apply_le (A : L2C →L[ℂ] L2C) (x : L2C) (n : ℕ) :
    ‖(A ^ n) x‖ ≤ ‖A‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖A ((A ^ n) x)‖ ≤ ‖A‖ * ‖(A ^ n) x‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (‖A‖ ^ n * ‖x‖) := by gcongr
      _ = ‖A‖ ^ (n + 1) * ‖x‖ := by ring

/-- If `B = A + c B A` and `‖c‖ ‖A‖ < 1`, then `B = Σ_{m ≥ 0} c^m A^{m+1}` strongly. -/
theorem tendsto_neumann {A B : L2C →L[ℂ] L2C} {c : ℂ} (hAB : B = A + c • (B * A))
    (h : ‖c‖ * ‖A‖ < 1) (x : L2C) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, c ^ m • (A ^ (m + 1)) x) atTop (𝓝 (B x)) := by
  have key : ∀ n, B x - ∑ m ∈ Finset.range n, c ^ m • (A ^ (m + 1)) x =
      c ^ n • B ((A ^ n) x) := by
    intro n
    have e := congrArg (fun T : L2C →L[ℂ] L2C => T x) (eq_sum_add_of_eq hAB n)
    simp only [add_apply, sum_apply, smul_apply, mul_apply_eq_comp] at e
    rw [sub_eq_iff_eq_add']
    exact e
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n, ‖∑ m ∈ Finset.range n, c ^ m • (A ^ (m + 1)) x - B x‖ ≤
      (‖c‖ * ‖A‖) ^ n * (‖B‖ * ‖x‖) := by
    intro n
    rw [norm_sub_rev, key, norm_smul, norm_pow]
    calc ‖c‖ ^ n * ‖B ((A ^ n) x)‖ ≤ ‖c‖ ^ n * (‖B‖ * (‖A‖ ^ n * ‖x‖)) := by
          gcongr
          exact (B.le_opNorm _).trans (by gcongr; exact norm_pow_apply_le A x n)
      _ = (‖c‖ * ‖A‖) ^ n * (‖B‖ * ‖x‖) := by ring
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).mul_const (‖B‖ * ‖x‖)
  simpa using this

/-! ### Limits in `L²` -/

/-- A pointwise closed condition satisfied a.e. along a sequence converging in `L²` holds a.e. for
the limit. -/
theorem ae_of_tendsto {F : ℕ → L2C} {G : L2C} (hF : Tendsto F atTop (𝓝 G))
    {p : Plane → ℂ → Prop} (hp : ∀ x, IsClosed {z | p x z})
    (h : ∀ n, ∀ᵐ x, p x ((F n : Plane → ℂ) x)) : ∀ᵐ x, p x ((G : Plane → ℂ) x) := by
  have hm : TendstoInMeasure volume (fun n => (F n : Plane → ℂ)) atTop (G : Plane → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 hF)
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 h] with x hx1 hx2
  exact (hp x).mem_of_tendsto hx1 (Eventually.of_forall fun k => hx2 (ns k))

end ResDom

-- The hypotheses `Measurable h` and `0 ≤ h` belong to the interface; the proof does not need
-- them.
set_option linter.unusedVariables false in
/-- **Domination**: in the sector `|Im s| < Re s`, `|G(s)H| ≤ G(Re s − |Im s|) h` a.e. whenever
`|H| ≤ h` a.e. -/
theorem ofReal_norm_freeResC_le {s : ℂ} (hs : |s.im| < s.re) (H : L2C) {h : Plane → ℝ}
    (hhm : Measurable h) (hh0 : ∀ y, 0 ≤ h y) (hH : ∀ᵐ y, ‖(H : Plane → ℂ) y‖ ≤ h y) :
    ∀ᵐ x, ENNReal.ofReal ‖(freeResC s H : Plane → ℂ) x‖ ≤
      ∫⁻ y, ENNReal.ofReal (freeKernel (Real.sqrt (s.re - |s.im|)) (x - y) * h y) := by
  set σ := s.re with hσ_def
  set ε := |s.im|
  have hε0 : 0 ≤ ε := abs_nonneg _
  have hσ : 0 < σ := lt_of_le_of_lt hε0 hs
  have hτ : 0 < σ - ε := sub_pos.2 hs
  have hσ' : 0 < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  have hτ' : 0 < ((σ - ε : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hτ
  -- the dominating function `|H|`, as an element of `L²(ℝ²; ℂ)`
  have hFm : MemLp (fun y => ((‖(H : Plane → ℂ) y‖ : ℝ) : ℂ)) 2 volume :=
    (Lp.memLp H).norm.ofReal
  set F : L2C := hFm.toLp _
  have hF : ∀ᵐ y, (F : Plane → ℂ) y = ((‖(H : Plane → ℂ) y‖ : ℝ) : ℂ) := hFm.coeFn_toLp
  have hHF : ∀ᵐ y, ‖(H : Plane → ℂ) y‖ ≤ ((F : Plane → ℂ) y).re := by
    filter_upwards [hF] with y hy
    rw [hy, Complex.ofReal_re]
  -- the two Neumann series
  have hA : ‖freeResC (σ : ℂ)‖ ≤ 1 / σ := by
    have := ElimCol.norm_freeResC_le hσ'
    rwa [Complex.ofReal_re] at this
  have hσs : ‖(σ : ℂ) - s‖ = ε := by
    have e : (σ : ℂ) - s = ((-s.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hσ_def]
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hεA : ε * ‖freeResC (σ : ℂ)‖ < 1 := by
    calc ε * ‖freeResC (σ : ℂ)‖ ≤ ε * (1 / σ) := mul_le_mul_of_nonneg_left hA hε0
      _ < 1 := by rw [mul_one_div, div_lt_one hσ]; exact hs
  have hB : freeResC s = freeResC (σ : ℂ) + ((σ : ℂ) - s) • (freeResC s * freeResC (σ : ℂ)) := by
    have := ElimCol.freeResC_sub_freeResC (lt_of_lt_of_eq hσ hσ_def) hσ'
    rw [sub_eq_iff_eq_add'] at this
    exact this
  have hC : freeResC ((σ - ε : ℝ) : ℂ) = freeResC (σ : ℂ) +
      ((ε : ℝ) : ℂ) • (freeResC ((σ - ε : ℝ) : ℂ) * freeResC (σ : ℂ)) := by
    have := ElimCol.freeResC_sub_freeResC hτ' hσ'
    have e : (σ : ℂ) - ((σ - ε : ℝ) : ℂ) = ((ε : ℝ) : ℂ) := by push_cast; ring
    rw [sub_eq_iff_eq_add', e] at this
    exact this
  have hS := tendsto_neumann hB (by rw [hσs]; exact hεA) H
  have hT := tendsto_neumann hC (by rw [Complex.norm_real, Real.norm_of_nonneg hε0]; exact hεA) F
  set S : ℕ → L2C := fun n =>
    ∑ m ∈ Finset.range n, ((σ : ℂ) - s) ^ m • (freeResC (σ : ℂ) ^ (m + 1)) H
  set T : ℕ → L2C := fun n =>
    ∑ m ∈ Finset.range n, ((ε : ℝ) : ℂ) ^ m • (freeResC (σ : ℂ) ^ (m + 1)) F
  have hpow := norm_pow_freeResC_ofReal_le_re hσ hHF
  -- the partial sums: `|S_n| ≤ Re T_n`, and `Re T_n` increases
  have hST : ∀ n, ∀ᵐ x, ‖(S n : Plane → ℂ) x‖ ≤ ((T n : Plane → ℂ) x).re := by
    intro n
    induction n with
    | zero =>
      have e1 : S 0 = 0 := Finset.sum_range_zero _
      have e2 : T 0 = 0 := Finset.sum_range_zero _
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
      rw [e1, e2, hx, Pi.zero_apply, norm_zero, Complex.zero_re]
    | succ n ih =>
      have eS : S (n + 1) = S n + ((σ : ℂ) - s) ^ n • (freeResC (σ : ℂ) ^ (n + 1)) H :=
        Finset.sum_range_succ _ _
      have eT : T (n + 1) = T n + ((ε : ℝ) : ℂ) ^ n • (freeResC (σ : ℂ) ^ (n + 1)) F :=
        Finset.sum_range_succ _ _
      filter_upwards [ih, hpow (n + 1),
        Lp.coeFn_add (S n) (((σ : ℂ) - s) ^ n • (freeResC (σ : ℂ) ^ (n + 1)) H),
        Lp.coeFn_add (T n) (((ε : ℝ) : ℂ) ^ n • (freeResC (σ : ℂ) ^ (n + 1)) F),
        Lp.coeFn_smul (((σ : ℂ) - s) ^ n) ((freeResC (σ : ℂ) ^ (n + 1)) H),
        Lp.coeFn_smul (((ε : ℝ) : ℂ) ^ n) ((freeResC (σ : ℂ) ^ (n + 1)) F)]
        with x h1 h2 h3 h4 h5 h6
      rw [eS, eT, h3, h4, Pi.add_apply, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      calc ‖(S n : Plane → ℂ) x + ((σ : ℂ) - s) ^ n *
            ((freeResC (σ : ℂ) ^ (n + 1)) H : Plane → ℂ) x‖
          ≤ ‖(S n : Plane → ℂ) x‖ +
            ‖(σ : ℂ) - s‖ ^ n * ‖((freeResC (σ : ℂ) ^ (n + 1)) H : Plane → ℂ) x‖ := by
            rw [← norm_pow, ← norm_mul]
            exact norm_add_le _ _
        _ ≤ ((T n : Plane → ℂ) x).re +
            ε ^ n * (((freeResC (σ : ℂ) ^ (n + 1)) F : Plane → ℂ) x).re := by
            rw [hσs]
            gcongr
  have hmono : ∀ᵐ x, Monotone fun n => ((T n : Plane → ℂ) x).re := by
    have h1 : ∀ n, ∀ᵐ x, ((T n : Plane → ℂ) x).re ≤ ((T (n + 1) : Plane → ℂ) x).re := by
      intro n
      have eT : T (n + 1) = T n + ((ε : ℝ) : ℂ) ^ n • (freeResC (σ : ℂ) ^ (n + 1)) F :=
        Finset.sum_range_succ _ _
      filter_upwards [hpow (n + 1),
        Lp.coeFn_add (T n) (((ε : ℝ) : ℂ) ^ n • (freeResC (σ : ℂ) ^ (n + 1)) F),
        Lp.coeFn_smul (((ε : ℝ) : ℂ) ^ n) ((freeResC (σ : ℂ) ^ (n + 1)) F)] with x h1 h2 h3
      rw [eT, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, Complex.add_re,
        ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have : 0 ≤ ε ^ n * (((freeResC (σ : ℂ) ^ (n + 1)) F : Plane → ℂ) x).re :=
        mul_nonneg (pow_nonneg hε0 n) ((norm_nonneg _).trans h1)
      linarith
    filter_upwards [ae_all_iff.2 h1] with x hx
    exact monotone_nat_of_le_succ hx
  -- passing to the limits
  have hTle : ∀ n, ∀ᵐ x, ((T n : Plane → ℂ) x).re ≤
      ((freeResC ((σ - ε : ℝ) : ℂ) F : Plane → ℂ) x).re := by
    intro n
    refine ae_of_tendsto ((tendsto_add_atTop_iff_nat n).2 hT)
      (p := fun x z => ((T n : Plane → ℂ) x).re ≤ z.re)
      (fun x => isClosed_le continuous_const Complex.continuous_re) (fun k => ?_)
    filter_upwards [hmono] with x hx
    exact hx (Nat.le_add_left n k)
  have hBH : ∀ᵐ x, ‖(freeResC s H : Plane → ℂ) x‖ ≤
      ((freeResC ((σ - ε : ℝ) : ℂ) F : Plane → ℂ) x).re := by
    refine ae_of_tendsto hS
      (p := fun x z => ‖z‖ ≤ ((freeResC ((σ - ε : ℝ) : ℂ) F : Plane → ℂ) x).re)
      (fun x => isClosed_le continuous_norm continuous_const) (fun n => ?_)
    filter_upwards [hST n, hTle n] with x h1 h2
    exact h1.trans h2
  -- the real resolvent of `|H|` and the kernel bound
  have hCF : ∀ᵐ x, ENNReal.ofReal ‖(freeResC ((σ - ε : ℝ) : ℂ) F : Plane → ℂ) x‖ ≤
      ∫⁻ y, ENNReal.ofReal (freeKernel (Real.sqrt (σ - ε)) (x - y) * h y) := by
    filter_upwards [freeResC_ofReal_ae_eq hτ F] with x hx
    rw [hx, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hF, hH] with y hy1 hy2
    rw [← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (LTFixedRank.freeKernel_nonneg _ _), hy1, Complex.norm_real, norm_norm]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hy2 (LTFixedRank.freeKernel_nonneg _ _))
  filter_upwards [hBH, hCF] with x h1 h2
  exact (ENNReal.ofReal_le_ofReal (h1.trans (Complex.re_le_norm _))).trans h2

-- The hypotheses `Measurable f` and `0 ≤ f` belong to the interface; the proof does not need
-- them.
set_option linter.unusedVariables false in
/-- The pairing form: `|⟪F, G(s)H⟫| ≤ ∫ f G(Re s − |Im s|) h` whenever `|F| ≤ f` and `|H| ≤ h`
a.e. -/
theorem ofReal_norm_inner_freeResC_le {s : ℂ} (hs : |s.im| < s.re) (F H : L2C)
    {f h : Plane → ℝ} (hfm : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hF : ∀ᵐ y, ‖(F : Plane → ℂ) y‖ ≤ f y) (hhm : Measurable h) (hh0 : ∀ y, 0 ≤ h y)
    (hH : ∀ᵐ y, ‖(H : Plane → ℂ) y‖ ≤ h y) :
    ENNReal.ofReal ‖⟪F, freeResC s H⟫_ℂ‖ ≤
      ∫⁻ x, ENNReal.ofReal (f x) *
        ∫⁻ y, ENNReal.ofReal (freeKernel (Real.sqrt (s.re - |s.im|)) (x - y) * h y) := by
  rw [L2.inner_def, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hF, ofReal_norm_freeResC_le hs H hhm hh0 hH] with x h1 h2
  calc ‖⟪(F : Plane → ℂ) x, (freeResC s H : Plane → ℂ) x⟫_ℂ‖ₑ
      ≤ ENNReal.ofReal ‖(F : Plane → ℂ) x‖ *
          ENNReal.ofReal ‖(freeResC s H : Plane → ℂ) x‖ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal h1) h2

end LTSmallExp.Comparison
