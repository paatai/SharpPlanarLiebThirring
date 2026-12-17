import LTSmallExp.Selection.Invariant.Sum

/-!
# The boundary invariant (paper, lines 2038–2041)

The boundary costs of the cuts of all generations add up to at most a fixed multiple of
`(T/J²) G_*`, where `G_*` is computed with the actual poles of the configuration.

## Proof (blueprint, §8)
Each generation satisfies `𝔅_k ≤ C (T/J²) G_nom(Sel_k)`. With `|log(p_i/t_i)| ≤ ε' = e^{-cJ}`
(so `ε' T' → 0`): a nominal near pair (`s ≤ d/2`, `v ≤ T'`) is an actual near pair and its term
is at most `8` times the actual one; the nominal far term of `i` with witness `j` is at most `8`
times the actual far term of `i` if `p_j > e^d p_i`, and otherwise at most `4` times the actual
near term of `{i, j}` (`v ≥ a₀ J ≥ 2`, `gλ ≤ 1/2`). An actual near pair receives at most one
nominal term (nominal near and far are exclusive, and only the slower endpoint has a far term),
and every site lies in one generation. Hence `∑_k G_nom(Sel_k) ≤ 8 G_*`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

/-- **The boundary invariant** (paper, lines 2038–2041): if the actual poles are positive and
within `e^{±e^{-cJ}}` of the nominal momenta, then `𝔅 ≤ 16 C (T/J²) G_*`, uniformly in the state.
-/
theorem invariant {c C M : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 ≤ M) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ν b c₀ β : ℝ) (V : Plane → ℝ) (s : List Gen),
      Good g ν b c₀ C M V s → (∀ i, 0 < (config g β V s).pl g i) →
      (∀ i, |Real.log ((config g β V s).pl g i / i.t)| ≤ Real.exp (-(c * Scales.J g))) →
      bdry g s ≤ 16 * C * (Scales.T₀ g / Scales.J g ^ 2) * (config g β V s).Gs g M := by
  filter_upwards [Inv.eventually_small hc hM]
    with g ⟨hg, hlam0, hlam1, hgε, hε1, hεT, hεd, hd1, hJ⟩
  intro ν b c₀ β V s hgood hpos hclose
  have hok := hgood.genOK
  have hA : 0 ≤ C * (Scales.T₀ g / Scales.J g ^ 2) := by
    unfold Scales.T₀ Scales.J; positivity
  have hsum := Inv.sum_Gnom_le (M := M) hpos hclose (fun k j => (hok k).t_pos j)
    (fun k j j' h => hJ.trans ((hok k).sep j j' h)) hg.le (Real.exp_pos _).le hε1 hεT hεd hd1
    hgε hlam0 hlam1
  have hGs0 : 0 ≤ (config g β V s).Gs g M := (config g β V s).Gs_nonneg g hg.le M
  have hGs : (config g β V s).Gs g M =
      Comparison.Gstar g (Scales.d₀' g) (g ^ M) ((config g β V s).pl g) Site.x := rfl
  have hbdry : bdry g s =
      ∑ k : Fin s.length, boundary g (s.get k).x (s.get k).t (s.get k).sel := by
    unfold bdry
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  rw [hbdry]
  calc ∑ k : Fin s.length, boundary g (s.get k).x (s.get k).t (s.get k).sel
      ≤ ∑ k : Fin s.length, C * (Scales.T₀ g / Scales.J g ^ 2) *
          Gnom g M (s.get k).x (s.get k).t (s.get k).sel :=
        Finset.sum_le_sum fun k _ => (hok k).cut
    _ = C * (Scales.T₀ g / Scales.J g ^ 2) *
          ∑ k : Fin s.length, Gnom g M (s.get k).x (s.get k).t (s.get k).sel := by
        rw [Finset.mul_sum]
    _ ≤ C * (Scales.T₀ g / Scales.J g ^ 2) * (8 * (config g β V s).Gs g M) := by
        rw [hGs]; exact mul_le_mul_of_nonneg_left hsum hA
    _ ≤ 16 * C * (Scales.T₀ g / Scales.J g ^ 2) * (config g β V s).Gs g M := by
        nlinarith [mul_nonneg hA hGs0]

end LTSmallExp.Selection
