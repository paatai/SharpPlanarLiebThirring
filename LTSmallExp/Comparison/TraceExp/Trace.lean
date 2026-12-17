import LTSmallExp.Comparison.TraceExp.Expansion
import LTSmallExp.Comparison.TraceExp.Pompeiu
import LTSmallExp.Comparison.TraceExp.Index
import LTSmallExp.Comparison.TraceExp.Poles
import LTSmallExp.Comparison.TraceExp.TraceAux

/-!
# Section 10: the trace expansion (tracefinal)

(paper, lines 1777–1845.) Abstract form of (tracefinal) on one band. The matrix of the last
count of (sch) is `D + H`, `H = Q + J′ + S′`: `Q` the off-diagonal active scalar matrix, `J′`
the analytic diagonal corrections (`J′ = J₀ + 8π diag(A′_i) + S₀`) and `S′ = B^#(G_A − G_{A₀})B`
the exterior matrix, meromorphic with real poles at the eigenvalues `−e^{2x_k}` of `A` in the
window, whose diagonal entries have the form of `pole_contribution_le`. Then
`∫ w (n_+(D + H) − n_+(D)) ≤ Σ_i w(z_i)J′_ii(z_i) + Σ_{i<j} (wQ_ijQ_ji)[z_i, z_j]
  + K T W Σ_i (B_i⁺)² + K W d⁻⁵ (sup ‖Q‖³_{𝔖₃} + b^{3/2})`,
where `‖J′ + S′‖_{𝔖_{3/2}} ≤ b/y` (the paper's `b = ‖J′‖_{𝔖_{3/2}} + C‖B‖²_{𝔖₃}`).

## Proof
`index_excess_eq` turns the left side into `(2/π) Re ∬_{y>0} ∂̄w̃ ∫₀¹ tr(D_t⁻¹H) dt`;
`traceLog_expansion` replaces the trace logarithm by `tr(G₀H) − ½tr(G₀QG₀Q)` up to
`K y⁻⁶(‖Q‖³_{𝔖₃} + b^{3/2})`, which integrates to `K W d⁻⁵(…)` (`integral_dbar_aaExt_le`).
`tr(G₀H) = Σ_i H_ii/(z_i − z)` with `H_ii = J′_ii + S′_ii` (`Q_ii = 0`): `pompeiu_simple` for
`J′_ii`, `pole_contribution_le` for `S′_ii`. `½tr(G₀QG₀Q) = Σ_{i<j} Q_ijQ_ji/((z_i − z)(z_j − z))`:
`pompeiu_double`. The symmetry `H(z̄) = H(z)ᴴ` makes the scalar integrands conjugate symmetric.
-/

open Matrix Complex MeasureTheory Set
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

universe u

/-- (tracefinal) The trace expansion on one band (paper, lines 1777–1845). -/
theorem trace_final {C₀ K₀ : ℝ} (hC₀ : 0 ≤ C₀) (hK₀ : 0 ≤ K₀) : ∃ K : ℝ, 0 < K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ι : Type u) [Fintype ι]
      (N : ℕ) (zm : Fin N → ℝ) (d T W Sq b : ℝ) (Bp : Fin N → ℝ) (w : ℝ → ℝ)
      (Q J S : ℂ → Matrix (Fin N) (Fin N) ℂ) (P : Finset ℝ)
      (f : Fin N → ℂ → E) (v : Fin N → ι → ℂ → E) (xk : ι → ℝ) (gout g₀ : Fin N → ℂ → ℂ),
      0 < d → d ≤ 1 → 10 / d ≤ T → 0 ≤ b →
      ContDiff ℝ 7 w → Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d) →
      (∀ x, 0 ≤ w x) → (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
      DifferentiableOn ℂ Q (bandRect d) → DifferentiableOn ℂ J (bandRect d) →
      (∀ z ∈ bandRect d, Q (starRingEnd ℂ z) = (Q z)ᴴ) →
      (∀ z ∈ bandRect d, J (starRingEnd ℂ z) = (J z)ᴴ) → (∀ z i, Q z i i = 0) →
      DifferentiableOn ℂ S (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))) →
      (∀ z ∈ bandRect d, (∀ p ∈ P, z ≠ (p : ℂ)) → S (starRingEnd ℂ z) = (S z)ᴴ) →
      (∀ i, ∀ z ∈ bandRect d, (∀ k, z ≠ (xk k : ℂ)) → S z i i =
        ∑ k, inner ℂ (v i k (starRingEnd ℂ z)) (v i k z) /
            (Complex.exp (2 * z) - (Real.exp (2 * xk k) : ℂ)) + gout i z - g₀ i z) →
      (∀ i, DifferentiableOn ℂ (f i) (bandRect d)) →
      (∀ i k, DifferentiableOn ℂ (v i k) (bandRect d)) →
      (∀ i, ∀ z ∈ bandRect d, ∑ k, ‖v i k z‖ ^ 2 ≤ ‖f i z‖ ^ 2) →
      (∀ i, ∀ z ∈ bandRect d, zm i - 2 / T ≤ z.re → ‖f i z‖ ≤ Bp i) →
      (∀ i, DifferentiableOn ℂ (gout i) (bandRect d)) →
      (∀ i, ∀ z ∈ bandRect d, gout i (starRingEnd ℂ z) = starRingEnd ℂ (gout i z)) →
      (∀ i, ‖gout i (zm i)‖ ≤ K₀ / d * ‖f i (zm i)‖ ^ 2) →
      (∀ i, DifferentiableOn ℂ (g₀ i) (bandRect d)) →
      (∀ i, ∀ z ∈ bandRect d, g₀ i (starRingEnd ℂ z) = starRingEnd ℂ (g₀ i z)) →
      (∀ i, 0 ≤ (g₀ i (zm i)).re) →
      (∀ z ∈ upperRect d, |z.re| ≤ 13 / 20 * d → z.im ≤ 3 / 5 * d → ∀ t ∈ Icc (0 : ℝ) 1,
        (-imPart (markDiag zm z + (t : ℂ) • (Q z + J z + S z)) -
          ((z.im / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef) →
      (∀ z ∈ upperRect d, specNorm (Q z) ≤ C₀) →
      (∀ z ∈ upperRect d, specNorm (J z + S z) ≤ C₀ / z.im) →
      (∀ z ∈ upperRect d, schattenNorm (3 / 2) (J z + S z) ≤ b / z.im) →
      (∀ z ∈ upperRect d, schattenPow 3 (Q z) ≤ Sq) →
      ∫ x : ℝ, w x * ((posIdx (markDiag zm x + (Q x + J x + S x)) : ℝ) -
          posIdx (markDiag zm x)) ≤
        ∑ i, w (zm i) * (J (zm i) i i).re +
          ∑ i, ∑ j ∈ Finset.Ioi i,
            divDiff (fun x : ℝ => w x * (Q x i j * Q x j i).re) (zm i) (zm j) +
          K * T * W * ∑ i, Bp i ^ 2 + K * W * (d ^ 5)⁻¹ * (Sq + b ^ (3 / 2 : ℝ)) := by
  obtain ⟨K₂, hK₂, hT2⟩ := traceLog_expansion hC₀
  obtain ⟨K₄, hK₄, hT4⟩ := integral_dbar_aaExt_le
  obtain ⟨K₅, hK₅, hT5⟩ := pole_contribution_le.{u}
  refine ⟨K₅ * (1 + K₀) + K₂ * K₄, by positivity, ?_⟩
  intro E _ _ ι _ N zm d T W Sq b Bp w Q J S P f v xk gout g₀ hd hd1 hT hb hw hws hw0 hW hQ hJ
    hQc hJc hQd hS hSc hSd hf hv hfv hfB hgo hgoc hgoa hg0 hg0c hg0a hpsd hQn hRn hR32 hSq
  have hU : MeasurableSet (upperRect d) := measurableSet_upperRect d
  have hUb : upperRect d ⊆ bandRect d := upperRect_subset_bandRect d
  have hUP : upperRect d ⊆ bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ)) := by
    intro z hz
    refine ⟨hUb hz, ?_⟩
    rintro ⟨x, -, rfl⟩
    exact absurd hz.2.1 (by simp)
  have hy1 : ∀ z ∈ upperRect d, z.im ≤ 1 := fun z hz => by linarith [hz.2.2]
  have hW0 : 0 ≤ W := by
    have h := hW 0 (by norm_num) 0
    rw [pow_zero, one_mul] at h
    exact (abs_nonneg _).trans h
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hSq0 : 0 ≤ Sq := by
    have hz0 : (⟨0, d / 2⟩ : ℂ) ∈ upperRect d := by
      refine ⟨?_, ?_, ?_⟩
      · show |(0 : ℝ)| < 7 / 10 * d
        rw [abs_zero]
        positivity
      · show (0 : ℝ) < d / 2
        positivity
      · show d / 2 < 7 / 10 * d
        linarith
    exact (schattenPow_nonneg _ _).trans (hSq _ hz0)
  have hQe : ∀ i j, DifferentiableOn ℂ (fun z => Q z i j) (bandRect d) :=
    fun i j => differentiableOn_pi.1 (differentiableOn_pi.1 hQ i) j
  have hJe : ∀ i j, DifferentiableOn ℂ (fun z => J z i j) (bandRect d) :=
    fun i j => differentiableOn_pi.1 (differentiableOn_pi.1 hJ i) j
  -- the index identity (T1)
  have hH : DifferentiableOn ℂ (fun z => Q z + J z + S z)
      (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact (((hQe i j).mono sdiff_subset).fun_add ((hJe i j).mono sdiff_subset)).fun_add
      (differentiableOn_pi.1 (differentiableOn_pi.1 hS i) j)
  have hherm : ∀ x : ℝ, |x| < 7 / 10 * d → x ∉ P → (Q x + J x + S x).IsHermitian := by
    intro x hx hxP
    have hxb : (x : ℂ) ∈ bandRect d := by
      show |(x : ℂ).re| < 7 / 10 * d ∧ |(x : ℂ).im| < 7 / 10 * d
      rw [ofReal_re, ofReal_im, abs_zero]
      exact ⟨hx, by positivity⟩
    have hxP' : ∀ p ∈ P, (x : ℂ) ≠ (p : ℂ) := by
      intro p hp h
      exact hxP (ofReal_injective h ▸ hp)
    have h1 := hQc x hxb
    have h2 := hJc x hxb
    have h3 := hSc x hxb hxP'
    rw [Complex.conj_ofReal] at h1 h2 h3
    show (Q x + J x + S x)ᴴ = Q x + J x + S x
    rw [conjTranspose_add, conjTranspose_add, ← h1, ← h2, ← h3]
  have hgrowth : ∃ C : ℝ, ∀ z ∈ upperRect d, specNorm (Q z + J z + S z) ≤ C / z.im := by
    refine ⟨2 * C₀, fun z hz => ?_⟩
    have hy : 0 < z.im := hz.2.1
    rw [add_assoc]
    calc specNorm (Q z + (J z + S z)) ≤ specNorm (Q z) + specNorm (J z + S z) :=
          specNorm_add_le _ _
      _ ≤ C₀ / z.im + C₀ / z.im :=
          add_le_add ((hQn z hz).trans (le_div_self hC₀ hy (hy1 z hz))) (hRn z hz)
      _ = 2 * C₀ / z.im := by ring
  have hT1 := index_excess_eq hd hw hws zm (fun z => Q z + J z + S z) P hH hherm hpsd hgrowth
  beta_reduce at hT1
  rw [hT1]
  -- the scalar pieces
  have hφJr : ∀ i, ∀ z ∈ bandRect d, (fun z => J z i i) (starRingEnd ℂ z) =
      starRingEnd ℂ ((fun z => J z i i) z) := by
    intro i z hz
    show J (starRingEnd ℂ z) i i = starRingEnd ℂ (J z i i)
    rw [hJc z hz, conjTranspose_apply, starRingEnd_apply]
  have hφQ : ∀ i j, DifferentiableOn ℂ (fun z => Q z i j * Q z j i) (bandRect d) :=
    fun i j => (hQe i j).fun_mul (hQe j i)
  have hφQr : ∀ i j, ∀ z ∈ bandRect d, (fun z => Q z i j * Q z j i) (starRingEnd ℂ z) =
      starRingEnd ℂ ((fun z => Q z i j * Q z j i) z) := by
    intro i j z hz
    show Q (starRingEnd ℂ z) i j * Q (starRingEnd ℂ z) j i = starRingEnd ℂ (Q z i j * Q z j i)
    rw [hQc z hz, conjTranspose_apply, conjTranspose_apply, map_mul, starRingEnd_apply,
      starRingEnd_apply, mul_comm]
  have hφv : ∀ i k, DifferentiableOn ℂ
      (fun z => inner ℂ (v i k (starRingEnd ℂ z)) (v i k z)) (bandRect d) :=
    fun i k => differentiableOn_inner_conj (isOpen_bandRect d) (fun z hz => conj_mem_bandRect hz)
      (hv i k)
  have hSU : ∀ i, ∀ z ∈ upperRect d, S z i i = ∑ k, inner ℂ (v i k (starRingEnd ℂ z)) (v i k z) /
      (Complex.exp (2 * z) - (Real.exp (2 * xk k) : ℂ)) + gout i z - g₀ i z := by
    intro i z hz
    refine hSd i z (hUb hz) fun k h => ?_
    have h' := congrArg Complex.im h
    rw [ofReal_im] at h'
    linarith [hz.2.1]
  -- integrability
  have hIJ : ∀ i, IntegrableOn (fun z => dbar (aaExt w d) z * (J z i i / ((zm i : ℂ) - z)))
      (upperRect d) :=
    fun i => integrableOn_pompeiu_simple hd hw hws (hJe i i) (zm i)
  have hIQ : ∀ i j, IntegrableOn (fun z => dbar (aaExt w d) z *
      (Q z i j * Q z j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z)))) (upperRect d) :=
    fun i j => integrableOn_pompeiu_double hd hw hws (hφQ i j) (zm i) (zm j)
  have hS_eq : ∀ i, ∀ z ∈ upperRect d, dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z)) =
      dbar (aaExt w d) z * ((∑ k, inner ℂ (v i k (starRingEnd ℂ z)) (v i k z) /
        (Complex.exp (2 * z) - (Real.exp (2 * xk k) : ℂ)) + gout i z - g₀ i z) /
          ((zm i : ℂ) - z)) := fun i z hz => by rw [hSU i z hz]
  have hIS : ∀ i, IntegrableOn (fun z => dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z)))
      (upperRect d) := by
    intro i
    have h1 : IntegrableOn (fun z => ∑ k, dbar (aaExt w d) z *
        (inner ℂ (v i k (starRingEnd ℂ z)) (v i k z) /
          ((Complex.exp (2 * z) - (Real.exp (2 * xk k) : ℂ)) * ((zm i : ℂ) - z))) +
        dbar (aaExt w d) z * (gout i z / ((zm i : ℂ) - z)) -
        dbar (aaExt w d) z * (g₀ i z / ((zm i : ℂ) - z))) (upperRect d) :=
      ((integrable_finsetSum _ fun k _ =>
        integrableOn_pompeiu_pole hd hd1 hw hws (hφv i k) (zm i) (xk k)).fun_add
        (integrableOn_pompeiu_simple hd hw hws (hgo i) (zm i))).sub'
        (integrableOn_pompeiu_simple hd hw hws (hg0 i) (zm i))
    refine h1.congr_fun (fun z hz => ?_) hU
    rw [hS_eq i z hz, sub_div, add_div, Finset.sum_div, mul_sub, mul_add, Finset.mul_sum]
    simp only [div_div]
  obtain ⟨Mn, hMn⟩ : ∃ Mn : ℂ → ℂ, Mn = fun z =>
      ∑ i, dbar (aaExt w d) z * (J z i i / ((zm i : ℂ) - z)) +
        ∑ i, dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z)) -
        ∑ i, ∑ j ∈ Finset.Ioi i, dbar (aaExt w d) z *
          (Q z i j * Q z j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z))) := ⟨_, rfl⟩
  have hMnI : IntegrableOn Mn (upperRect d) := by
    rw [hMn]
    exact ((integrable_finsetSum _ fun i _ => hIJ i).fun_add
      (integrable_finsetSum _ fun i _ => hIS i)).sub'
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIQ i j)
  obtain ⟨Ef, hEf⟩ : ∃ Ef : ℂ → ℂ, Ef = fun z =>
      traceLog (markDiag zm z) (Q z + (J z + S z)) -
        ((markDiag zm z)⁻¹ * (Q z + (J z + S z))).trace +
        ((markDiag zm z)⁻¹ * Q z * (markDiag zm z)⁻¹ * Q z).trace / 2 := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er : ℂ → ℂ, Er = fun z =>
      dbar (aaExt w d) z * traceLog (markDiag zm z) (Q z + J z + S z) - Mn z := ⟨_, rfl⟩
  have hdec : ∀ z ∈ upperRect d, Er z = dbar (aaExt w d) z * Ef z := by
    intro z hz
    rw [hEr, hEf, hMn]
    simp only
    rw [traceLog_decomp hz.2.1.ne' (Q z) (J z) (S z) (fun i => hQd z i)]
    simp only [mul_add, mul_sub, Finset.mul_sum]
    ring
  -- the remainder (T2, T4b)
  have hbound : ∀ z ∈ upperRect d, ‖Er z‖ ≤
      K₂ * (Sq + b ^ (3 / 2 : ℝ)) * (‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹) := by
    intro z hz
    rw [hdec z hz, norm_mul]
    by_cases hreg : |z.re| ≤ 13 / 20 * d ∧ z.im ≤ 3 / 5 * d
    · have hpsd' : ∀ t ∈ Icc (0 : ℝ) 1, (-imPart (markDiag zm z + (t : ℂ) • (Q z + (J z + S z))) -
          ((z.im / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
        intro t ht
        have h := hpsd z hz hreg.1 hreg.2 t ht
        rwa [add_assoc] at h
      have h2 : ‖Ef z‖ ≤ K₂ * (z.im ^ 6)⁻¹ * (schattenPow 3 (Q z) + b ^ (3 / 2 : ℝ)) := by
        rw [hEf]
        exact hT2 N zm z (Q z) (J z + S z) b hz.2.1 (hy1 z hz) hb hpsd' (hRn z hz) (hR32 z hz)
      have h3 : K₂ * (z.im ^ 6)⁻¹ * (schattenPow 3 (Q z) + b ^ (3 / 2 : ℝ)) ≤
          K₂ * (z.im ^ 6)⁻¹ * (Sq + b ^ (3 / 2 : ℝ)) := by
        have := hz.2.1
        gcongr
        exact hSq z hz
      calc ‖dbar (aaExt w d) z‖ * ‖Ef z‖
          ≤ ‖dbar (aaExt w d) z‖ * (K₂ * (z.im ^ 6)⁻¹ * (Sq + b ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _)
        _ = K₂ * (Sq + b ^ (3 / 2 : ℝ)) * (‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹) := by ring
    · have h0 : dbar (aaExt w d) z = 0 := by
        apply dbar_aaExt_eq_zero hd hws
        by_cases h : |z.re| ≤ 13 / 20 * d
        · right
          rw [abs_of_pos hz.2.1]
          by_contra hc
          exact hreg ⟨h, not_lt.1 hc⟩
        · left
          linarith [not_le.1 h]
      rw [h0, norm_zero, zero_mul, zero_mul, mul_zero]
  have hDc : ContinuousOn (fun z : ℂ => markDiag zm z) (upperRect d) := by
    refine Continuous.continuousOn ?_
    unfold markDiag
    exact Continuous.matrix_diagonal (continuous_pi fun i => continuous_const.sub continuous_id)
  have hHc : ContinuousOn (fun z => Q z + J z + S z) (upperRect d) := (hH.mono hUP).continuousOn
  have hAm : AEStronglyMeasurable
      (fun z => dbar (aaExt w d) z * traceLog (markDiag zm z) (Q z + J z + S z))
      (volume.restrict (upperRect d)) :=
    (continuous_dbar_aaExt hw d).aestronglyMeasurable.mul (aestronglyMeasurable_traceLog hU hDc hHc)
  obtain ⟨hT4i, hT4b⟩ := hT4 d W w hd hw hws hW
  have hErI : IntegrableOn Er (upperRect d) := by
    refine Integrable.mono' (hT4i.const_mul (K₂ * (Sq + b ^ (3 / 2 : ℝ)))) ?_
      ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall hbound))
    rw [hEr]
    exact hAm.sub hMnI.aestronglyMeasurable
  have hErB : 2 / Real.pi * (∫ z in upperRect d, Er z).re ≤
      K₂ * K₄ * (W * (d ^ 5)⁻¹ * (Sq + b ^ (3 / 2 : ℝ))) := by
    have hpi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hpi0 : 0 ≤ 2 / Real.pi := by positivity
    have h1 : ‖∫ z in upperRect d, Er z‖ ≤ ∫ z in upperRect d,
        K₂ * (Sq + b ^ (3 / 2 : ℝ)) * (‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹) :=
      norm_integral_le_of_norm_le (hT4i.const_mul _)
        ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall hbound))
    rw [integral_const_mul] at h1
    have hc : 0 ≤ K₂ * (Sq + b ^ (3 / 2 : ℝ)) := by positivity
    calc 2 / Real.pi * (∫ z in upperRect d, Er z).re
        ≤ 2 / Real.pi * ‖∫ z in upperRect d, Er z‖ :=
          mul_le_mul_of_nonneg_left (re_le_norm _) hpi0
      _ ≤ 1 * ‖∫ z in upperRect d, Er z‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
      _ ≤ K₂ * (Sq + b ^ (3 / 2 : ℝ)) * (K₄ * W * (d ^ 5)⁻¹) := by
          rw [one_mul]
          exact h1.trans (mul_le_mul_of_nonneg_left hT4b hc)
      _ = K₂ * K₄ * (W * (d ^ 5)⁻¹ * (Sq + b ^ (3 / 2 : ℝ))) := by ring
  -- the main terms (T3a, T3b, T5)
  have hJterm : ∀ i, 2 / Real.pi * (∫ z in upperRect d,
      dbar (aaExt w d) z * (J z i i / ((zm i : ℂ) - z))).re = w (zm i) * (J (zm i) i i).re :=
    fun i => pompeiu_simple hd hw hws (hJe i i) (hφJr i) (zm i)
  have hQterm : ∀ i j, 2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z *
      (Q z i j * Q z j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z)))).re =
        -divDiff (fun x : ℝ => w x * (Q x i j * Q x j i).re) (zm i) (zm j) :=
    fun i j => pompeiu_double hd hw hws (hφQ i j) (hφQr i j) (zm i) (zm j)
  have h1d : 1 / d ≤ T := le_trans (by rw [div_le_div_iff_of_pos_right hd]; norm_num) hT
  have hSterm : ∀ i, 2 / Real.pi * (∫ z in upperRect d,
      dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z))).re ≤
        K₅ * (1 + K₀) * T * W * Bp i ^ 2 := by
    intro i
    have h := hT5 E ι d T W (Bp i) K₀ (zm i) w (f i) (v i) xk (gout i) (g₀ i) hd hd1 hT hK₀ hw
      hws hw0 hW (hf i) (hv i) (hfv i) (hfB i) (hgo i) (hgoc i) (hgoa i) (hg0 i) (hg0c i)
      (hg0a i)
    rw [setIntegral_congr_fun hU (hS_eq i)]
    refine h.trans ?_
    have hK : T + K₀ / d ≤ (1 + K₀) * T := by
      have : K₀ / d ≤ K₀ * T := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h1d hK₀
      linarith
    calc K₅ * (T + K₀ / d) * W * Bp i ^ 2 ≤ K₅ * ((1 + K₀) * T) * W * Bp i ^ 2 := by gcongr
      _ = K₅ * (1 + K₀) * T * W * Bp i ^ 2 := by ring
  -- assembly
  have hsplit : ∫ z in upperRect d, dbar (aaExt w d) z * traceLog (markDiag zm z) (Q z + J z + S z) =
      (∫ z in upperRect d, Er z) + ∫ z in upperRect d, Mn z := by
    rw [← integral_add hErI hMnI]
    congr 1
    funext z
    rw [hEr]
    ring
  have hIntMn : ∫ z in upperRect d, Mn z =
      (∑ i, ∫ z in upperRect d, dbar (aaExt w d) z * (J z i i / ((zm i : ℂ) - z))) +
      (∑ i, ∫ z in upperRect d, dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z))) -
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ z in upperRect d, dbar (aaExt w d) z *
          (Q z i j * Q z j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z))) := by
    rw [hMn, integral_sub ((integrable_finsetSum _ fun i _ => hIJ i).fun_add
      (integrable_finsetSum _ fun i _ => hIS i))
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIQ i j),
      integral_add (integrable_finsetSum _ fun i _ => hIJ i)
        (integrable_finsetSum _ fun i _ => hIS i),
      integral_finsetSum _ fun i _ => hIJ i, integral_finsetSum _ fun i _ => hIS i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIQ i j]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hIQ i j
  rw [hsplit, hIntMn]
  have hre : 2 / Real.pi * ((∫ z in upperRect d, Er z) +
      ((∑ i, ∫ z in upperRect d, dbar (aaExt w d) z * (J z i i / ((zm i : ℂ) - z))) +
      (∑ i, ∫ z in upperRect d, dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z))) -
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ z in upperRect d, dbar (aaExt w d) z *
          (Q z i j * Q z j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z))))).re =
      2 / Real.pi * (∫ z in upperRect d, Er z).re +
      ∑ i, 2 / Real.pi * (∫ z in upperRect d,
        dbar (aaExt w d) z * (J z i i / ((zm i : ℂ) - z))).re +
      ∑ i, 2 / Real.pi * (∫ z in upperRect d,
        dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z))).re -
      ∑ i, ∑ j ∈ Finset.Ioi i, 2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z *
          (Q z i j * Q z j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z)))).re := by
    simp only [add_re, sub_re, re_sum, mul_add, mul_sub, Finset.mul_sum]
    ring
  rw [hre]
  simp only [hJterm, hQterm, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hsumS : ∑ i, 2 / Real.pi * (∫ z in upperRect d,
      dbar (aaExt w d) z * (S z i i / ((zm i : ℂ) - z))).re ≤
        K₅ * (1 + K₀) * T * W * ∑ i, Bp i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hSterm i
  have hX : 0 ≤ T * W * ∑ i, Bp i ^ 2 := by positivity
  have hY : 0 ≤ W * (d ^ 5)⁻¹ * (Sq + b ^ (3 / 2 : ℝ)) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK₂.le hK₄.le) hX,
    mul_nonneg (mul_nonneg hK₅.le (by linarith : (0 : ℝ) ≤ 1 + K₀)) hY]

end LTSmallExp.Comparison
