import LTSmallExp.Comparison.TraceExp.ElimOps

/-!
# Measurability of the index excess

(paper, lines 1791–1809.) Under the hypotheses of the index identity, `x ↦ n_+(D(x) + H(x)) −
n_+(D(x))` is the almost everywhere limit of `π⁻¹ Im f(x + iε)` as `ε → 0⁺`
(`IndexHyp.tendsto_im_traceLog`, off the countable set of poles, marks and real zeros of
`det(D + H)`), hence almost everywhere strongly measurable
(`IndexHyp.aestronglyMeasurable_posIdx_sub`). The hypotheses of the index identity follow from
the trace input (`TraceInput.indexHyp`), as in the proof of `trace_final`.
-/

open Matrix Complex MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- The positive index of an `N × N` matrix is at most `N`. -/
theorem posIdx_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : posIdx A ≤ N := by
  unfold posIdx
  split_ifs
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · exact Nat.zero_le N

/-- The positive index of `D(x) = diag(z_i − x)` is the number of marks above `x`: the
eigenvalues of `D(x)` are the roots `z_i − x` of its characteristic polynomial. -/
theorem posIdx_markDiag_eq_card {N : ℕ} (zm : Fin N → ℝ) (x : ℝ) :
    posIdx (markDiag zm x) = (Finset.univ.filter fun i => x < zm i).card := by
  have hH : (markDiag zm x).IsHermitian := isHermitian_markDiag_ofReal zm x
  rw [posIdx, dite_eq_left hH]
  have h1 := hH.roots_charpoly_eq_eigenvalues
  have h2 : (markDiag zm (x : ℂ)).charpoly.roots =
      Multiset.map (fun i => (zm i : ℂ) - (x : ℂ)) Finset.univ.val := by
    have h := Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map (fun i => (zm i : ℂ) - (x : ℂ)) Finset.univ.val)
    rw [Multiset.map_map] at h
    rw [markDiag, charpoly_diagonal, Finset.prod_eq_multiset_prod]
    exact h
  rw [h2] at h1
  have h3 := congrArg (Multiset.map Complex.re) h1
  simp only [Multiset.map_map, Function.comp_def, Complex.sub_re, Complex.ofReal_re] at h3
  have e1 := Multiset.countP_map hH.eigenvalues Finset.univ.val (fun t : ℝ => 0 < t)
  have e2 := Multiset.countP_map (fun i => zm i - x) Finset.univ.val (fun t : ℝ => 0 < t)
  have h4 : Multiset.map (fun i => zm i - x) Finset.univ.val =
      Multiset.map hH.eigenvalues Finset.univ.val := by
    rw [h3]
    rfl
  rw [h4, e1] at e2
  simp only [Finset.card_def, Finset.filter_val]
  rw [e2]
  congr 2
  ext i
  exact sub_pos

/-- `x ↦ n_+(D(x))` is measurable: it is a finite sum of indicators of half lines. -/
theorem measurable_posIdx_markDiag {N : ℕ} (zm : Fin N → ℝ) :
    Measurable fun x : ℝ => (posIdx (markDiag zm x) : ℝ) := by
  have h : (fun x : ℝ => (posIdx (markDiag zm x) : ℝ)) =
      fun x => ∑ i, (Iio (zm i)).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    rw [posIdx_markDiag_eq_card, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x < zm i
    · rw [ite_eq_left_iff.2 fun h => absurd hi h, indicator_of_mem (mem_Iio.2 hi)]
    · rw [ite_eq_right_iff.2 fun h => absurd h hi,
        indicator_of_notMem (fun h => hi (mem_Iio.1 h))]
  rw [h]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Iio

namespace IndexHyp

variable {N : ℕ} {d : ℝ} {zm : Fin N → ℝ} {H : ℂ → Matrix (Fin N) (Fin N) ℂ} {P : Finset ℝ}

/-- The index excess `n_+(D + H) − n_+(D)` is almost everywhere strongly measurable on
`(−13d/20, 13d/20]`: it is the almost everywhere limit of `π⁻¹ Im f(x + iε_n)` for
`ε_n = 3d/(10(n + 1))` (paper, line 1806). -/
theorem aestronglyMeasurable_posIdx_sub (hp : IndexHyp d zm H P) :
    AEStronglyMeasurable (fun x : ℝ =>
        (posIdx (markDiag zm x + H x) : ℝ) - posIdx (markDiag zm x))
      (volume.restrict (Ioc (-(13 / 20 * d)) (13 / 20 * d))) := by
  have hd := hp.pos
  set a : ℝ := 13 / 20 * d with ha
  set ε : ℕ → ℝ := fun n => 3 / 10 * d / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ 3 / 10 * d := fun n =>
    div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hεpos⟩
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 / 10 * d)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [hε]
    ring
  have hseg : ∀ n, ∀ x ∈ Icc (-a) a, (x : ℂ) + ε n * I ∈ idxRegion d := by
    intro n x hx
    refine ⟨by simpa [abs_le] using hx, by simpa using hεpos n, ?_⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    linarith [hεle n]
  have hFm : ∀ n, AEStronglyMeasurable (fun x : ℝ =>
      (traceLog (markDiag zm (x + ε n * I)) (H (x + ε n * I))).im / Real.pi)
      (volume.restrict (Ioc (-a) a)) := by
    intro n
    have hγ : Continuous fun x : ℝ => (x : ℂ) + ε n * I := by fun_prop
    have hc := hp.continuousOn_traceLog.comp hγ.continuousOn (hseg n)
    exact (((continuous_im.comp_continuousOn hc).div_const _).aestronglyMeasurable
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine aestronglyMeasurable_of_tendsto_ae atTop hFm ?_
  set E : Set ℝ := (P : Set ℝ) ∪ Set.range zm ∪
    {x | |x| < 13 / 20 * d ∧ x ∉ P ∧ (markDiag zm x + H x).det = 0} ∪ {a} with hE
  have hEc : E.Countable :=
    ((P.countable_toSet.union (Set.countable_range zm)).union hp.countable_det_eq_zero).union
      (Set.countable_singleton a)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hEc.ae_notMem volume] with x hxE hx
  have hxa : |x| < a := abs_lt.2 ⟨hx.1, lt_of_le_of_ne hx.2 fun h => hxE (Or.inr h)⟩
  have hxP : x ∉ P := fun h => hxE (Or.inl (Or.inl (Or.inl h)))
  have hxm : ∀ i, zm i ≠ x := fun i h => hxE (Or.inl (Or.inl (Or.inr ⟨i, h⟩)))
  have hdet : (markDiag zm x + H x).det ≠ 0 := fun h => hxE (Or.inl (Or.inr ⟨hxa, hxP, h⟩))
  have hlim := ((hp.tendsto_im_traceLog hxa hxP hxm hdet).comp hεt).div_const Real.pi
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero] at hlim
  exact hlim

end IndexHyp

/-- The hypotheses of the index identity for `H = Q + J + S` from the trace input (as in the
proof of `trace_final`). -/
theorem TraceInput.indexHyp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] {C₀ K₀ : ℝ} {N : ℕ} {zm : Fin N → ℝ} {d T Sq b : ℝ}
    {Bp : Fin N → ℝ} {Q J S : ℂ → Matrix (Fin N) (Fin N) ℂ} {P : Finset ℝ}
    {f : Fin N → ℂ → E} {v : Fin N → ι → ℂ → E} {xk : ι → ℝ} {gout g₀ : Fin N → ℂ → ℂ}
    (h : TraceInput C₀ K₀ N zm d T Sq b Bp Q J S P f v xk gout g₀) (hd : 0 < d) (hd1 : d ≤ 1)
    (hC₀ : 0 ≤ C₀) : IndexHyp d zm (fun z => Q z + J z + S z) P := by
  refine ⟨hd, ?_, ?_, h.im_neg, ⟨2 * C₀, fun z hz => ?_⟩⟩
  · have hQe : ∀ i j, DifferentiableOn ℂ (fun z => Q z i j) (bandRect d) :=
      fun i j => differentiableOn_pi.1 (differentiableOn_pi.1 h.Q_holo i) j
    have hJe : ∀ i j, DifferentiableOn ℂ (fun z => J z i j) (bandRect d) :=
      fun i j => differentiableOn_pi.1 (differentiableOn_pi.1 h.J_holo i) j
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact (((hQe i j).mono sdiff_subset).fun_add ((hJe i j).mono sdiff_subset)).fun_add
      (differentiableOn_pi.1 (differentiableOn_pi.1 h.S_holo i) j)
  · intro x hx hxP
    have hxb : (x : ℂ) ∈ bandRect d := by
      show |(x : ℂ).re| < 7 / 10 * d ∧ |(x : ℂ).im| < 7 / 10 * d
      rw [ofReal_re, ofReal_im, abs_zero]
      exact ⟨hx, by positivity⟩
    have hxP' : ∀ p ∈ P, (x : ℂ) ≠ (p : ℂ) := by
      intro p hp hpx
      exact hxP (ofReal_injective hpx ▸ hp)
    have h1 := h.Q_conj x hxb
    have h2 := h.J_conj x hxb
    have h3 := h.S_conj x hxb hxP'
    rw [Complex.conj_ofReal] at h1 h2 h3
    show (Q x + J x + S x)ᴴ = Q x + J x + S x
    rw [conjTranspose_add, conjTranspose_add, ← h1, ← h2, ← h3]
  · have hy : 0 < z.im := hz.2.1
    have hy1 : z.im ≤ 1 := by linarith [hz.2.2]
    show specNorm (Q z + J z + S z) ≤ 2 * C₀ / z.im
    rw [add_assoc]
    calc specNorm (Q z + (J z + S z)) ≤ specNorm (Q z) + specNorm (J z + S z) :=
          specNorm_add_le _ _
      _ ≤ C₀ / z.im + C₀ / z.im :=
          add_le_add ((h.Q_norm z hz).trans (le_div_self hC₀ hy hy1)) (h.JS_norm z hz)
      _ = 2 * C₀ / z.im := by ring

end LTSmallExp.Comparison
