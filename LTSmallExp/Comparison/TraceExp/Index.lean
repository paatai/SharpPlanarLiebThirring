import LTSmallExp.Comparison.TraceExp.IndexBand

/-!
# Section 10: the index identity

(paper, lines 1791–1809.) Let `H` be analytic on the band rectangle off finitely many real
points, Hermitian on the real axis, with `Im(D + tH) ≤ −y/2` on the upper half (`t ∈ [0, 1]`)
and `‖H(z)‖ ≤ C/y`. Then the weighted excess of the positive index is
`∫ w(x) [n_+(D(x) + H(x)) − n_+(D(x))] dx = (2/π) Re ∬_{y>0} ∂̄w̃(z) ∫₀¹ tr(D_t(z)⁻¹H(z)) dt dA`.

## Proof
* Canonical logarithm. On the convex set `{M : Im M < 0}` put
  `Λ(M) = N log(−i) + ∫₀¹ tr(M_s⁻¹(M + i)) ds`, `M_s = (1 − s)(−i) + sM` (all `M_s` have
  negative definite imaginary part, hence are invertible); `exp Λ = det`, `Λ` is analytic, and
  it extends continuously to `{Im M ≤ 0, M invertible}` (the integrand stays continuous). For
  `z` in the upper half, `t ↦ D_t(z)` stays in the convex set, so
  `∫₀¹ tr(D_t⁻¹H) dt = Λ(D(z) + H(z)) − Λ(D(z))`.
* Hermitian boundary values. For `M` Hermitian invertible, `M_s` is normal with eigenvalues
  `(1 − s)(−i) + sλ_j`, and `Im Λ(M) = −π n_−(M)`. Hence, for every real `x` off the poles, the
  marks and the zeros of `det(D(x) + H(x))` (a countable set: `det(D + H)` is analytic and
  nonvanishing on the upper half),
  `Im ∫₀¹ tr(D_t(x + iε)⁻¹H(x + iε)) dt → π(n_+(D(x) + H(x)) − n_+(D(x)))` as `ε → 0+`.
* Bounds near the axis: `|Im Λ(D_t(z))| ≤ Nπ` (write `M = (−J)^{1/2}(K − i)(−J)^{1/2}` with
  `J = Im M < 0`, `K` Hermitian; `arg det M = Σ arg(κ_j − i)`), and
  `N log(y/2) ≤ log |det D_t(z)| ≤ N log ‖D_t(z)‖ ≤ N log(C′/y)`.
* Green's formula on `[−13d/20, 13d/20] × [ε, 3d/5]` for `w̃ · f`, `f` the trace logarithm
  (Mathlib: `Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable`): `w̃` vanishes
  for `|x| ≥ 11d/20` and for `y ≥ 3d/5`, so only the bottom edge survives,
  `∫ w̃(x + iε) f(x + iε) dx = 2i ∬_{y>ε} ∂̄w̃ f dA`. Take imaginary parts,
  use `Im w̃(x + iε) = O(ε)`, `|Re f| ≤ CN(1 + |log ε|)`, dominated convergence with
  `|Im f| ≤ 2Nπ` and `|∂̄w̃| = O(y⁶)`.

The steps are carried out in `IndexMatrix` (matrices with `Im M ≤ −c`), `IndexLog` (the
canonical logarithm `Λ`, its Hermitian values, the homotopy formula and the bound on
`Im ∫₀¹ tr(D_t⁻¹H) dt`), `IndexAux` (support and boundary behaviour of `w̃`, Fubini on
rectangles) and `IndexBand` (the trace logarithm on the band, Green's formula and the two
limits `ε → 0+`).
-/

open Matrix Complex MeasureTheory Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- (T1) The index identity (paper, lines 1791–1809). -/
theorem index_excess_eq {N : ℕ} {d : ℝ} (hd : 0 < d) {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    (zm : Fin N → ℝ) (H : ℂ → Matrix (Fin N) (Fin N) ℂ) (P : Finset ℝ)
    (hH : DifferentiableOn ℂ H (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ))))
    (hherm : ∀ x : ℝ, |x| < 7 / 10 * d → x ∉ P → (H x).IsHermitian)
    (him : ∀ z ∈ upperRect d, |z.re| ≤ 13 / 20 * d → z.im ≤ 3 / 5 * d →
      ∀ t ∈ Icc (0 : ℝ) 1, (-imPart (markDiag zm z + (t : ℂ) • H z) -
        ((z.im / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef)
    (hgrowth : ∃ C : ℝ, ∀ z ∈ upperRect d, specNorm (H z) ≤ C / z.im) :
    ∫ x : ℝ, w x * ((posIdx (markDiag zm x + H x) : ℝ) - posIdx (markDiag zm x)) =
      2 / Real.pi *
        (∫ z in upperRect d, dbar (aaExt w d) z * traceLog (markDiag zm z) (H z)).re := by
  have hp : IndexHyp d zm H P := ⟨hd, hH, hherm, him, hgrowth⟩
  have hY : (0 : ℝ) < 3 / 5 * d := by positivity
  have h2 := (Complex.continuous_re.tendsto _).comp (hp.tendsto_integral_rect hw hws)
  have h3 : Tendsto (fun ε : ℝ => (∫ x in -(13 / 20 * d)..(13 / 20 * d),
        aaExt w d (x + ε * I) * traceLog (markDiag zm (x + ε * I)) (H (x + ε * I))).im) (𝓝[>] 0)
      (𝓝 (2 * (∫ z in upperRect d, dbar (aaExt w d) z * traceLog (markDiag zm z) (H z)).re)) := by
    refine (h2.const_mul 2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hY] with ε hε
    rw [Function.comp_apply, hp.green hw hws hε.1 hε.2]
    simp [Complex.mul_im]
  have h := tendsto_nhds_unique (hp.tendsto_im_boundary hw hws) h3
  have hπ := Real.pi_pos
  field_simp
  linarith

end LTSmallExp.Comparison
