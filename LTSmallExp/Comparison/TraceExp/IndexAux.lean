import LTSmallExp.Comparison.TraceExp.Pompeiu

/-!
# Section 10, the index identity: the almost analytic extension near the real axis

(paper, lines 1799–1801.) Elementary properties of `w̃ = aaExt w d` for a `C⁷` weight `w`
supported in `[−11d/20, 11d/20]`:
* `w̃` vanishes for `|Re z| > 11d/20` and for `|Im z| ≥ 3d/5`, hence so does `∂̄w̃` (for
  `|Im z| > 3d/5`);
* `w̃` is `C¹`, so `∂̄w̃` is continuous; `w̃(x) = w(x)` and `|w̃(x + iε) − w(x)| ≤ Mε`;
* `|∂̄w̃(z)| ≤ K |Im z|⁶` (from (T4a)).
Also Fubini on a closed rectangle of `ℂ`.
-/

open Matrix Complex MeasureTheory Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {w : ℝ → ℝ} {d : ℝ}

theorem aaCut_eq : aaCut = ⇑aaBump := rfl

theorem aaCut_eq_one_of_abs_le {t : ℝ} (h : |t| ≤ 3 / 10) : aaCut t = 1 := by
  rw [aaCut_eq]
  exact aaBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_0_eq_abs]; exact h)

theorem aaCut_eq_zero_of_le_abs {t : ℝ} (h : 3 / 5 ≤ |t|) : aaCut t = 0 := by
  rw [aaCut_eq]
  exact aaBump.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact h)

theorem contDiff_aaCut {n : ℕ∞} : ContDiff ℝ n aaCut := by
  rw [aaCut_eq]
  exact aaBump.contDiff

theorem aaExt_eq_zero_of_le_abs_im (hd : 0 < d) {z : ℂ} (h : 3 / 5 * d ≤ |z.im|) :
    aaExt w d z = 0 := by
  have hc : aaCut (z.im / d) = 0 := by
    refine aaCut_eq_zero_of_le_abs ?_
    rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]
    exact h
  simp [aaExt, hc]

/-- Outside the support of `w`, all derivatives of `w` vanish. -/
theorem iteratedDeriv_eq_zero_of_notMem_Icc
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) (k : ℕ) {x : ℝ}
    (hx : x ∉ Icc (-(11 / 20 * d)) (11 / 20 * d)) : iteratedDeriv k w x = 0 := by
  have h1 : x ∉ tsupport w := fun h => hx (closure_minimal hws isClosed_Icc h)
  have h2 : iteratedFDeriv ℝ k w x = 0 :=
    Function.notMem_support.1 fun h => h1 (support_iteratedFDeriv_subset k h)
  rw [iteratedDeriv_eq_iteratedFDeriv, h2]
  rfl

theorem aaExt_eq_zero_of_lt_abs_re (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {z : ℂ} (h : 11 / 20 * d < |z.re|) : aaExt w d z = 0 := by
  have hx : z.re ∉ Icc (-(11 / 20 * d)) (11 / 20 * d) := fun hx =>
    (abs_le.2 hx).not_gt h
  simp [aaExt, iteratedDeriv_eq_zero_of_notMem_Icc hws _ hx]

theorem contDiff_aaExt (hw : ContDiff ℝ 7 w) : ContDiff ℝ 1 (aaExt w d) := by
  have hk : ∀ k ∈ Finset.range 7, ContDiff ℝ 1 (iteratedDeriv k w) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [iteratedDeriv_eq_iterate]
    refine ContDiff.iterate_deriv' 1 k (hw.of_le ?_)
    exact_mod_cast (by omega : 1 + k ≤ 7)
  have hcut : ContDiff ℝ 1 (fun z : ℂ => ((aaCut (z.im / d) : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_aaCut.comp (imCLM.contDiff.div_const d))
  unfold aaExt
  refine hcut.mul (ContDiff.sum fun k hk' => ?_)
  have h1 : ContDiff ℝ 1 (fun z : ℂ => ((iteratedDeriv k w z.re : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp ((hk k hk').comp reCLM.contDiff)
  have h2 : ContDiff ℝ 1 (fun z : ℂ => (I * (z.im : ℂ)) ^ k) :=
    (contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).pow k
  exact (h1.mul h2).div_const _

/-- The derivatives of order `≤ 7` of `w` are bounded. -/
theorem exists_bound_iteratedDeriv (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) (k : ℕ) :
    ∃ C : ℝ, k ≤ 7 → 0 ≤ C ∧ ∀ x, |iteratedDeriv k w x| ≤ C := by
  by_cases hk : k ≤ 7
  · have hc : Continuous (iteratedDeriv k w) :=
      hw.continuous_iteratedDeriv k (by exact_mod_cast hk)
    have hcs : HasCompactSupport (iteratedDeriv k w) :=
      HasCompactSupport.intro isCompact_Icc fun x hx => iteratedDeriv_eq_zero_of_notMem_Icc hws k hx
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    refine ⟨max C 0, fun _ => ⟨le_max_right _ _, fun x => ?_⟩⟩
    rw [← Real.norm_eq_abs]
    exact (hC x).trans (le_max_left _ _)
  · exact ⟨0, fun h => absurd h hk⟩

/-- Near the real axis `w̃(x + iε) = w(x) + O(ε)` uniformly in `x`. -/
theorem exists_norm_aaExt_sub_le (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ε : ℝ, 0 ≤ ε → ε ≤ 3 / 10 * d → ε ≤ 1 →
      ‖aaExt w d (x + ε * I) - w x‖ ≤ M * ε := by
  choose C hC using exists_bound_iteratedDeriv hw hws
  refine ⟨∑ k ∈ Finset.range 6, C (k + 1), Finset.sum_nonneg fun k hk =>
    (hC (k + 1) (by rw [Finset.mem_range] at hk; omega)).1, ?_⟩
  intro x ε hε0 hεd hε1
  have hre : ((x : ℂ) + ε * I).re = x := by simp
  have him : ((x : ℂ) + ε * I).im = ε := by simp
  have hcut : aaCut (ε / d) = 1 := by
    refine aaCut_eq_one_of_abs_le ?_
    rw [abs_div, abs_of_pos hd, abs_of_nonneg hε0, div_le_iff₀ hd]
    linarith
  rw [aaExt, him, hre, hcut, ofReal_one, one_mul, Finset.sum_range_succ']
  simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hC' := hC (k + 1) (by omega)
  have hf : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hp : ε ^ (k + 1) ≤ ε := pow_le_of_le_one hε0 hε1 (by omega)
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hε0]
  calc |iteratedDeriv (k + 1) w x| * ε ^ (k + 1) / ((k + 1).factorial : ℝ)
      ≤ |iteratedDeriv (k + 1) w x| * ε ^ (k + 1) := div_le_self (by positivity) hf
    _ ≤ C (k + 1) * ε := mul_le_mul (hC'.2 x) hp (by positivity) hC'.1

/-- `|∂̄w̃(z)| ≤ K |Im z|⁶`. -/
theorem exists_norm_dbar_aaExt_le_of_support (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖dbar (aaExt w d) z‖ ≤ K * |z.im| ^ 6 := by
  obtain ⟨K, hK, hT⟩ := norm_dbar_aaExt_le
  choose C hC using exists_bound_iteratedDeriv hw hws
  have hC0 : ∀ j ∈ Finset.range 8, 0 ≤ d ^ j * C j := fun j hj =>
    mul_nonneg (by positivity) (hC j (by rw [Finset.mem_range] at hj; omega)).1
  set W := ∑ k ∈ Finset.range 8, d ^ k * C k
  have hW : ∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W := by
    intro k hk x
    calc d ^ k * |iteratedDeriv k w x| ≤ d ^ k * C k :=
          mul_le_mul_of_nonneg_left ((hC k hk).2 x) (by positivity)
      _ ≤ W := Finset.single_le_sum (f := fun k => d ^ k * C k) hC0
          (by rw [Finset.mem_range]; omega)
  have hW0 : 0 ≤ W := Finset.sum_nonneg hC0
  exact ⟨K * W * (d ^ 7)⁻¹, by positivity, fun z => hT d W w hd hw hW z⟩

/-- Fubini on a closed rectangle of `ℂ`. -/
theorem setIntegral_reProdIm {g : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hg : IntegrableOn g (Icc a₁ a₂ ×ℂ Icc b₁ b₂)) :
    ∫ z in Icc a₁ a₂ ×ℂ Icc b₁ b₂, g z = ∫ x in a₁..a₂, ∫ y in b₁..b₂, g (x + y * I) := by
  set e := Complex.measurableEquivRealProd
  have hS : Icc a₁ a₂ ×ℂ Icc b₁ b₂ = e ⁻¹' (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := by
    ext z
    simp [e, Complex.mem_reProdIm]
    tauto
  have hge : (g ∘ e.symm) ∘ e = g := by
    funext z
    simp
  have hint : IntegrableOn (g ∘ e.symm) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,
      ← Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage e.measurableEmbedding,
      ← hS, hge]
    exact hg
  have h1 : ∫ z in Icc a₁ a₂ ×ℂ Icc b₁ b₂, g z =
      ∫ z in e ⁻¹' (Icc a₁ a₂ ×ˢ Icc b₁ b₂), (g ∘ e.symm) (e z) := by
    rw [hS]
    congr 1
  rw [h1, Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb e.measurableEmbedding,
    Measure.volume_eq_prod, setIntegral_prod _ hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp [e, Complex.mk_eq_add_mul_I]

end LTSmallExp.Comparison
