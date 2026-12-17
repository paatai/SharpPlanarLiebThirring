import LTSmallExp.Comparison.Reduction.BandOffsumPair
import LTSmallExp.Comparison.Reduction.BandOffsumSumTools
import LTSmallExp.Comparison.TraceExp.AssemblyPairsTools

/-!
# Section 10: (offsum), the band sum of the active pairs (lines 1720–1725)

With the active sets `|log p_i − dn| ≤ 2d` of the bands `κ_n = e^{dn}`, an ordered pair `i ≠ j`
is active in at most five bands, only if `s_ij ≤ 4d`, and then
`κ_n^r ≤ e^{2rd} min(p_i, p_j)^r ≤ 2 min(p_i, p_j)^r` for `0 ≤ rd ≤ 1/10`. Hence
`Σ_n κ_n^r Σ_{i ≠ j active} L(v_ij)² ≤ 10 Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r L(v_ij)²`, the right
side being ten times the pair part of `2G`.
-/

open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open Classical in
/-- **The band sum of the active pairs** (lines 1720–1725): for poles `p_i > 0`, `0 ≤ rd ≤ 1/10`,
and active sets `|log p_i − dn| ≤ 2d`,
`Σ_n κ_n^r Σ_{i ≠ j active} L(v_ij)² ≤ 10 Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r L(v_ij)²`,
`κ_n = e^{dn}`, `v_ij = min(p_i, p_j)|x_i − x_j|`. -/
def PairBandSumStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (pl : ι → ℝ) (x : ι → Plane) (r d : ℝ) (act : ℤ → Finset ι),
    (∀ i, 0 < pl i) → 0 ≤ r → 0 < d → r * d ≤ 1 / 10 →
    (∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d) →
      ∑' n : ℤ, ENNReal.ofReal (Real.exp (r * (d * n))) *
          ENNReal.ofReal (∑ i ∈ act n, ∑ j ∈ act n,
            if i ≠ j then Lfun (vdist pl x i j) ^ 2 else 0) ≤
        ENNReal.ofReal (10 * ∑ i, ∑ j, if i ≠ j ∧ sgap pl i j ≤ 4 * d then
          min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 else 0)

/-- **The band sum of the active pairs** (lines 1720–1725). -/
theorem band_pairSum_le : PairBandSumStatement := by
  intro ι _ pl x r d act hpos hr hd hrd hact
  have h := OffsumBands.tsum_band_pairs_le hr hd (by linarith) zero_le_one pl hpos act
    (fun n i hi => (hact n i).1 hi) (fun i j => Lfun (vdist pl x i j) ^ 2)
    (fun i j => sq_nonneg _)
  simpa only [one_mul, mul_one] using h

end LTSmallExp.Comparison
