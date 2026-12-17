import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Comparison.TraceExp.AssemblyPairsTools

/-!
# Section 10: the pair terms of the remainders summed over the bands

(paper, lines 1866–1878.) The divided differences `Σ_{k<l} (w Re(Q_kl Q_lk))[z_k, z_l]` of the
trace remainders of the bands `S n`, `κ_n = e^{dn}`, summed with the weights `κ_n^r`, for a
coupling of the pairs as in `CouplingStatement`.

## Proof of `AssemblyPairs.pair_sum`
* In the band `n` the active indices `k < l` enumerate the unordered pairs of active sites
  `i = site k`, `j = site l`; both active forces `s_ij ≤ 4d`. Since `w = 0` for
  `|y| > 11d/20` and `Q_kl(y) = Q_ij(dn + y)` for `|y| < 7d/10`,
  `w Re(Q_kl Q_lk) = w Q_ij(dn + ·)²` everywhere, and `z_k = log p_i − dn`.
* `s_ij ≤ d`: if `w(z_i) ≠ 0` or `w(z_j) ≠ 0` both sites are active (`11d/20 + d ≤ 2d`); in the
  other bands the band term vanishes (at coincidence `w′ = 0` at a zero of `w ≥ 0`). So the sum
  over the bands is `(e^{ry}Q_ij²)[log p_i, log p_j]` (`hasSum_divDiff_band`), at most
  `−c min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij)` by `pairSaving_perturbed_min`
  (`ε = e^{−c_Q/g}`, `v_ij ≥ e^{−1−4d}K ≥ 1`); each unordered pair is half of two ordered ones.
* `d < s_ij ≤ 4d`, `p_i < p_j`: the band term is
  `(w(z_j)Q_ij(log p_j)² − w(z_i)Q_ij(log p_i)²)/s_ij`. The first part is at most
  `κ_n^r w(z_j) Q_ij(log p_j)²/d`, summing to `p_j^r Q_ij(log p_j)²/d`
  (`AssemblySum.hasSum_bandWeight_log`) with `p_j^r ≤ 2p_i^r`,
  `Q_ij(log p_j) ≤ 2K₀(p_j D) ≤ 24 L(p_j D)` (`besselK0_le_Lfun`) and
  `L(p_j D)² ≤ e^{−2(p_j − p_i)D} L(v_ij)²`, `(p_j − p_i)D ≥ d v_ij ≥ cdK`. The second part is
  at most `−κ_n^r w(z_i) Q_ij(log p_i)²/(4d)` with `Q_ij(log p_i) ≥ K₀(v_ij)/2 ≥ cL(v_ij)`
  (`exp_ell_le_besselK0`).
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1)
open LTFixedRank.Exps (r)

namespace AssemblyPairs

open Classical in
/-- **The pair terms summed over the bands** (lines 1866–1878): with a coupling of the pairs and
separated sites, the weighted sum over the bands of the divided differences of the remainders
is at most `−(c_p/2) Σ_{i ≠ j, s_ij ≤ d} min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij)` plus, over
the pairs with `p_i < p_j` and `d < s_ij ≤ 4d`, the adverse endpoint
`C_a d⁻¹e^{−c_a dK} p_i^r L(v_ij)²` minus the favorable endpoint
`c_f d⁻¹ L(v_ij)² Σ_{n : i, j active} κ_n^r w(z_i)`. -/
theorem pair_sum : ∀ cQ : ℝ, 0 < cQ → ∃ cp Ca ca cf : ℝ, 0 < cp ∧ 0 < Ca ∧ 0 < ca ∧ 0 < cf ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (S : ℤ → BandSites ι) (κc : BandConsts) (lam : ℝ)
      (pl : ι → ℝ) (x : ι → Plane) (A : Finset ℤ),
      (∀ n, (S n).κ = bandMom g n) → (∀ n, (S n).pl = pl) → (∀ i, 0 < pl i) →
      (∀ n i, i ∈ (S n).active ↔ |Real.log (pl i) - Scales.d₀' g * n| ≤ 2 * Scales.d₀' g) →
      (∀ n i, i ∈ (S n).active → n ∈ A) →
      (∀ j j', j ≠ j' → Real.exp (-1) * Scales.K g ≤ max (pl j) (pl j') * dist (x j) (x j')) →
      (∃ Qp Qp' : ι → ι → ℝ → ℝ,
        (∀ (n : ℤ) (k l : Fin (S n).nAct), k ≠ l → ∀ y : ℝ, |y| < 7 / 10 * Scales.d₀' g →
          (S n).Qm κc y k l = (Qp ((S n).site k) ((S n).site l) (Scales.d₀' g * n + y) : ℂ)) ∧
        (∀ i j y, Qp i j y = Qp j i y) ∧
        ∀ i j, i ≠ j → sgap pl i j ≤ 4 * Scales.d₀' g →
          ∀ y ∈ uIcc (Real.log (pl i)) (Real.log (pl j)),
            HasDerivAt (Qp i j) (Qp' i j y) y ∧
            |Qp i j y - besselK0 (Real.exp y * dist (x i) (x j))| ≤
              Real.exp (-(cQ / g)) * besselK0 (Real.exp y * dist (x i) (x j)) ∧
            |Qp' i j y + Real.exp y * dist (x i) (x j) *
                besselK1 (Real.exp y * dist (x i) (x j))| ≤
              Real.exp (-(cQ / g)) * (besselK0 (Real.exp y * dist (x i) (x j)) +
                Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j)))) →
      ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) *
          ∑ k, ∑ l ∈ Finset.Ioi k,
            divDiff (fun y : ℝ => bandWeight (r g) (Scales.d₀' g) y *
                (((S n).bandData lam κc).Q y k l * ((S n).bandData lam κc).Q y l k).re)
              (((S n).bandData lam κc).zm k) (((S n).bandData lam κc).zm l) ≤
        -(cp / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ Scales.d₀' g then
            min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
              minInv (vdist pl x i j) (sgap pl i j) else 0) +
        ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
            sgap pl i j ≤ 4 * Scales.d₀' g then
          Lfun (vdist pl x i j) ^ 2 *
            (Ca * Real.exp (-(ca * Scales.d₀' g * Scales.K g)) / Scales.d₀' g * pl i ^ r g -
              cf / Scales.d₀' g * ∑ n ∈ A,
                (if i ∈ (S n).active ∧ j ∈ (S n).active then
                  Real.exp (r g * (Scales.d₀' g * n)) *
                    bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n)
                else 0))
          else 0) := by
  intro cQ hcQ
  obtain ⟨c, ε₀, hc, hε₀, hPS⟩ := pairSaving_perturbed_min
  refine ⟨c, 1152, Real.exp (-2), Real.exp (-2) ^ 2 / 144, hc, by norm_num, Real.exp_pos _,
    by positivity, ?_⟩
  filter_upwards [PairSum.eventually_scales hcQ hε₀] with g hg
  obtain ⟨hr0, hr, hd, hd1, hK, hε, hε2⟩ := hg
  intro ι _ S κc lam pl x A hκ hplS hpos hact hA hsep hQp
  obtain ⟨Qp, Qp', hQm, hsymm, hQ⟩ := hQp
  have hband : ∀ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) *
      ∑ k, ∑ l ∈ Finset.Ioi k,
        divDiff (fun y : ℝ => bandWeight (r g) (Scales.d₀' g) y *
            (((S n).bandData lam κc).Q y k l * ((S n).bandData lam κc).Q y l k).re)
          (((S n).bandData lam κc).zm k) (((S n).bandData lam κc).zm l) =
      Real.exp (r g * (Scales.d₀' g * n)) * ((1 / 2) * ∑ i ∈ (S n).active, ∑ j ∈ (S n).active,
        if i ≠ j then PairSum.bandTerm (r g) (Scales.d₀' g) pl Qp n i j else 0) :=
    fun n _ => by
      rw [PairSum.band_pairs_eq (S n) κc lam hd n (hκ n) (hplS n) hpos (hQm n) hsymm]
  refine (Finset.sum_congr rfl hband).trans_le ?_
  exact PairSum.pair_sum_abstract hPS hr0 hr hd hd1 hK (Real.exp_pos _).le hε hε2 pl x A
    (fun n => (S n).active) hpos hact hA hsep Qp Qp' hsymm hQ

end AssemblyPairs

end LTSmallExp.Comparison
