import LTSmallExp.Local.Separation.ResForm.Operator

/-!
# Compactness of the Birman–Schwinger operators at complex momenta

`B_Z(k)` is compact for `Re k > 0` (`isCompactOperator_bsOpC`): its real and imaginary parts are
the kernel operators `√Z h(x - y) √Z` for `h = Re G_k, Im G_k`, with `|h| ≤ G_{Re k}`. For such
kernels the proof of `isCompactOperator_bs` goes through unchanged (`isCompactOperator_dom`):
the truncations `√(min(Z, n) 1_{|x| ≤ n})` give Hilbert–Schmidt kernels, and the tails are small
by the two-sided Young bound, both by domination by `G_u`.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (freeKernel freeKernel_nonneg KernelBound kernelOp IsBoundedKernel BSData norm2p
  normGQ truncY kernelBound_two norm_kernelOp_le kernelOp_add isCompactOperator_of_approx
  isCompactOperator_kernelOp memLp_bs_truncY norm2p_mono norm2p_sqrt_ne_top normGQ_ne_top
  tendsto_norm2p_sqrt_sub_truncY measurable_truncY truncY_le)

variable {γ : ℝ} {Z : Plane → ℝ} {u : ℝ} {h : Plane → ℝ}

theorem aestronglyMeasurable_dom {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hh : Measurable h) :
    AEStronglyMeasurable (Function.uncurry fun x y ↦ a x * h (x - y) * b y)
      ((volume : Measure Plane).prod volume) :=
  (((ha.comp measurable_fst).mul (hh.comp measurable_sub)).mul
    (hb.comp measurable_snd)).aestronglyMeasurable

theorem abs_dom_le (hle : ∀ v, |h v| ≤ freeKernel u v) (a b : Plane → ℝ) (x y : Plane) :
    |a x * h (x - y) * b y| ≤ |a x * freeKernel u (x - y) * b y| := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (freeKernel_nonneg u _)]
  gcongr
  exact hle _

theorem kernelBound_dom (hγ : 0 < γ) (hu : 0 < u) (hle : ∀ v, |h v| ≤ freeKernel u v)
    {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) (ha' : norm2p γ a ≠ ∞)
    (hb' : norm2p γ b ≠ ∞) :
    KernelBound volume (fun x y ↦ a x * h (x - y) * b y)
      (normGQ γ u * norm2p γ a * norm2p γ b).toNNReal :=
  (kernelBound_two hγ hu ha hb ha' hb').mono (abs_dom_le hle a b)

theorem isBoundedKernel_dom (hγ : 0 < γ) (hu : 0 < u) (hh : Measurable h)
    (hle : ∀ v, |h v| ≤ freeKernel u v) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha' : norm2p γ a ≠ ∞) (hb' : norm2p γ b ≠ ∞) :
    IsBoundedKernel volume (fun x y ↦ a x * h (x - y) * b y) :=
  ⟨aestronglyMeasurable_dom ha hb hh, _, kernelBound_dom hγ hu hle ha hb ha' hb'⟩

theorem norm_kernelOp_dom_le (hγ : 0 < γ) (hu : 0 < u) (hh : Measurable h)
    (hle : ∀ v, |h v| ≤ freeKernel u v) {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha' : norm2p γ a ≠ ∞) (hb' : norm2p γ b ≠ ∞) :
    ‖kernelOp volume (fun x y ↦ a x * h (x - y) * b y)‖ ≤
      (normGQ γ u * norm2p γ a * norm2p γ b).toReal := by
  have := norm_kernelOp_le (aestronglyMeasurable_dom ha hb hh)
    (kernelBound_dom hγ hu hle ha hb ha' hb')
  rwa [ENNReal.coe_toNNReal_eq_toReal] at this

/-- Compactness of `√Z h(x - y) √Z` for `|h| ≤ G_u`. -/
theorem isCompactOperator_dom (hγ : 0 < γ) (hZ : BSData γ Z) (hu : 0 < u) (hh : Measurable h)
    (hle : ∀ v, |h v| ≤ freeKernel u v) :
    IsCompactOperator (kernelOp volume
      (fun x y ↦ Real.sqrt (Z x) * h (x - y) * Real.sqrt (Z y))) := by
  obtain ⟨hY, hY0, hYp⟩ := hZ
  set sY : Plane → ℝ := fun x ↦ Real.sqrt (Z x)
  set sW : ℕ → Plane → ℝ := fun n x ↦ Real.sqrt (truncY Z n x)
  set d : ℕ → Plane → ℝ := fun n x ↦ sY x - sW n x
  have hsY : Measurable sY := hY.sqrt
  have hsW : ∀ n, Measurable (sW n) := fun n ↦ (measurable_truncY hY n).sqrt
  have hd : ∀ n, Measurable (d n) := fun n ↦ hsY.sub (hsW n)
  have hNY := norm2p_sqrt_ne_top hγ hY0 hYp
  have hsWle : ∀ n, norm2p γ (sW n) ≤ norm2p γ sY := fun n ↦ norm2p_mono (fun x ↦ by
    simp only [sW, sY, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (truncY_le hY0 n x)) hγ
  have hNW : ∀ n, norm2p γ (sW n) ≠ ∞ := fun n ↦ ne_top_of_le_ne_top hNY (hsWle n)
  have hdle : ∀ n, norm2p γ (d n) ≤ norm2p γ sY := fun n ↦ norm2p_mono (fun x ↦ by
    have h1 := Real.sqrt_le_sqrt (truncY_le hY0 n x)
    have h2 := Real.sqrt_nonneg (truncY Z n x)
    simp only [d, sW, sY, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (Z x))]
    rw [abs_of_nonneg (by linarith)]; linarith) hγ
  have hNd : ∀ n, norm2p γ (d n) ≠ ∞ := fun n ↦ ne_top_of_le_ne_top hNY (hdle n)
  have hsplit : ∀ n, (fun x y ↦ sY x * h (x - y) * sY y) =
      (fun x y ↦ sW n x * h (x - y) * sW n y) +
      ((fun x y ↦ d n x * h (x - y) * sY y) +
        fun x y ↦ sW n x * h (x - y) * d n y) := fun n ↦ by
    funext x y; simp only [Pi.add_apply, d]; ring
  have hdiff : ∀ n, kernelOp volume (fun x y ↦ sY x * h (x - y) * sY y) -
      kernelOp volume (fun x y ↦ sW n x * h (x - y) * sW n y) =
      kernelOp volume (fun x y ↦ d n x * h (x - y) * sY y) +
        kernelOp volume (fun x y ↦ sW n x * h (x - y) * d n y) := fun n ↦ by
    have h1 := isBoundedKernel_dom hγ hu hh hle (hd n) hsY (hNd n) hNY
    have h2 := isBoundedKernel_dom hγ hu hh hle (hsW n) (hd n) (hNW n) (hNd n)
    have h3 := isBoundedKernel_dom hγ hu hh hle (hsW n) (hsW n) (hNW n) (hNW n)
    have e := kernelOp_add h3 (h1.add h2)
    rw [← hsplit n] at e
    rw [e, kernelOp_add h1 h2]
    abel
  have hHS : ∀ n, MemLp (Function.uncurry fun x y ↦ sW n x * h (x - y) * sW n y) 2
      ((volume : Measure Plane).prod volume) := fun n ↦
    (memLp_bs_truncY hY hY0 hu n).of_le (aestronglyMeasurable_dom (hsW n) (hsW n) hh)
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Function.uncurry, Real.norm_eq_abs]
        exact abs_dom_le hle (sW n) (sW n) z.1 z.2)
  have hGQ := normGQ_ne_top hγ hu
  have hlim : Filter.Tendsto (fun n ↦ 2 * (normGQ γ u * norm2p γ sY * norm2p γ (d n)))
      Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (tendsto_norm2p_sqrt_sub_truncY hγ hY hY0 hYp)
      (Or.inr (ENNReal.mul_ne_top hGQ hNY) : (0 : ℝ≥0∞) ≠ 0 ∨ normGQ γ u * norm2p γ sY ≠ ∞)
    have := ENNReal.Tendsto.const_mul (a := 2) this (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  refine isCompactOperator_of_approx fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨_, isCompactOperator_kernelOp (hHS n), ?_⟩
  change ‖kernelOp volume (fun x y ↦ sY x * h (x - y) * sY y) -
      kernelOp volume (fun x y ↦ sW n x * h (x - y) * sW n y)‖ < ε
  rw [hdiff n]
  have hfin : normGQ γ u * norm2p γ sY * norm2p γ (d n) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hGQ hNY) (hNd n)
  calc _ ≤ ‖kernelOp volume (fun x y ↦ d n x * h (x - y) * sY y)‖ +
        ‖kernelOp volume (fun x y ↦ sW n x * h (x - y) * d n y)‖ := norm_add_le _ _
    _ ≤ (normGQ γ u * norm2p γ (d n) * norm2p γ sY).toReal +
        (normGQ γ u * norm2p γ (sW n) * norm2p γ (d n)).toReal :=
        add_le_add (norm_kernelOp_dom_le hγ hu hh hle (hd n) hsY (hNd n) hNY)
          (norm_kernelOp_dom_le hγ hu hh hle (hsW n) (hd n) (hNW n) (hNd n))
    _ ≤ (normGQ γ u * norm2p γ sY * norm2p γ (d n)).toReal +
        (normGQ γ u * norm2p γ sY * norm2p γ (d n)).toReal := by
        refine add_le_add (ENNReal.toReal_mono hfin (le_of_eq (by ring)))
          (ENNReal.toReal_mono hfin ?_)
        gcongr
        exact hsWle n
    _ = (2 * (normGQ γ u * norm2p γ sY * norm2p γ (d n))).toReal := by
        rw [ENNReal.toReal_mul]; simp; ring
    _ < ε := by
        rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)]
        exact hn

/-- **Compactness** of `B_Z(k)`, `Re k > 0`. -/
theorem isCompactOperator_bsOpC (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re) :
    IsCompactOperator (bsOpC Z k) := by
  have hre : (fun x y ↦ (bsKerC Z k x y).re) =
      fun x y ↦ Real.sqrt (Z x) * (fun v ↦ (greenC k v).re) (x - y) * Real.sqrt (Z y) := by
    funext x y; simp only [bsKerC, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  have him : (fun x y ↦ (bsKerC Z k x y).im) =
      fun x y ↦ Real.sqrt (Z x) * (fun v ↦ (greenC k v).im) (x - y) * Real.sqrt (Z y) := by
    funext x y; simp only [bsKerC, Complex.im_mul_ofReal, Complex.im_ofReal_mul]
  refine isCompactOperator_kernelOpC (isBoundedKernelC_bsKerC hγ hZ hk) ?_ ?_
  · rw [hre]
    exact isCompactOperator_dom hγ hZ hk (h := fun v ↦ (greenC k v).re)
      (Complex.measurable_re.comp (measurable_greenC k))
      fun v ↦ (Complex.abs_re_le_norm _).trans (norm_greenC_le k v)
  · rw [him]
    exact isCompactOperator_dom hγ hZ hk (h := fun v ↦ (greenC k v).im)
      (Complex.measurable_im.comp (measurable_greenC k))
      fun v ↦ (Complex.abs_im_le_norm _).trans (norm_greenC_le k v)

end LTSmallExp.Local.ResForm
