# Paper gaps and imprecisions found during formalization

Append-only log. Each entry gives the location in the paper (line numbers of
`sharp_planar_LT_fixed_rank.tex`), what is wrong, the classification (genuine gap vs
imprecision), and the Lean location of the repair. Paths are relative to `LTFixedRank/`.

---

## §3.2 Joining the components (milestone P09)

### Single-disc margin (imprecision)

- **Paper.** (margins), lines 261–264: `B_i − max_{j≠i} K_ij ≥ δτ_i` with "an empty maximum is
  zero".
- **What is wrong.** Nothing in the paper. The convention for the empty maximum is essential,
  though. It gives `B_i ≥ δτ_i → ∞`, hence `A_i → 0`, which (diskavg) and the comparison
  potential need. A statement quantifying the second margin only over `j ≠ i` loses this when
  there is a single disc: (diskavg) then fails for discs of fixed radius.
- **Repair.** The margin `B_i ≥ δτ_i` is a separate hypothesis `hmargin₀` of `rep1`
  (`Screen/Joining.lean`) and `screenout` (`Screen/ScreenOut.lean`). It enters through
  `le_four_exp_of_le_besselK0` (`Screen/Joining/Margins.lean`) in `rep1_of_small`
  (`Screen/Joining/Rep1Seq.lean`).

### The bound `A_i/r_i ≤ C e^{−δτ_i}` (imprecision)

- **Paper.** Lines 269–270, with `r_i = min(1, min_{j≠i}|x_i − x_j|/4)`: "From (margins) and
  the logarithmic difference bound, `A_i/r_i ≤ Ce^{−δτ_i}`".
- **What is wrong.** The cited argument covers only the case `r_i = |x_i − x_j|/4`. There,
  `B_i − K_ij ≥ δτ_i` and `|K(a) − K(d)| ≤ |log(a/d)|` give `A_i ≤ |x_i − x_j| e^{−δτ_i}`.
  The case `r_i = 1` needs the empty-maximum margin `B_i ≥ δτ_i` instead, together with
  `K(A) ≤ log(1 + 2/A)`, giving `A_i ≤ 4e^{−δτ_i}`. The claim is true.
- **Repair.** The two cases are `le_mul_exp_of_le_sub` and `le_four_exp_of_le_besselK0`
  (`Screen/Joining/Margins.lean`). They are combined into `A_i ≤ 4 e^{−δτ_i} r_i` (`hr_ge`) in
  `rep1_of_small` (`Screen/Joining/Rep1Seq.lean`), with `r_i = discRadius x₀ i`.

### `b_j ≤ C K_ij` on the ball around `x_i` (imprecision)

- **Paper.** Line 304: "On ball `i` the function `b_j` is at most `CK_ij` because
  `r_i ≤ 1, |x_i − x_j|/4`".
- **What is wrong.** Both conditions are needed, for different reasons, and the paper does not
  say which does what. The condition `r_i ≤ |x_i − x_j|/4` gives `|x − x_j| ≥ |x_i − x_j| − r_i`
  with `r_i ≤ |x_i − x_j|/2`. That is the range of `K(t − r) ≤ C e^r K(t)`. The condition
  `r_i ≤ 1` bounds the factor `e^{r_i} ≤ e`. Without it the constant grows like `e^{r_i}` for
  far-apart discs. The claim is true.
- **Repair.** `besselK0_near_le` (`Screen/Joining/RowPath.lean`) assumes `r ≤ 1` and
  `4r ≤ |x_i − x_j|` and gives `b_j(x) ≤ CsubK · e · K_ij`. It is used as the field `b_near` of
  `ScatterHyp` in `scatterHyp_at` (`Screen/Joining/Rep1Core.lean`).
