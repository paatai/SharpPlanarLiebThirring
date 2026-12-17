import LTSmallExp.Selection.Master
import LTSmallExp.Selection.Step
import LTSmallExp.Selection.Hyp
import LTSmallExp.Selection.Invariant
import LTSmallExp.Selection.Mass

/-!
# Selection: no bounded violation for small `g` (paper, Section 11)

For all sufficiently small `g`, every bounded compactly supported admissible potential satisfies
`M_∞(V) ≤ 𝒫(V)`.

## Proof (paper, lines 1974–2044; blueprint §§4–10)
Fix the constants in the order of Lemma `spectral`: `c = 10⁻⁵`; `β ≤ β₀(c)` and `β ≤ b₁/20`,
`b = b₁/2` (so `5β < b < b₁`, `b₁` from `(extract)`); `ν = ν₀(β)`; `M ≥ M₀`, `M ≥ 0`;
`c₀ = c₀s`; the tolerance `ν₆ = min(νₑ/2, ν/2, 1/4)` of `(extract)`; `C` from `(cut)` and
`C_inv = 16 C`. Let `g` be below all thresholds and suppose `M_∞(V) > 𝒫(V)`. By induction there
are good states of every length: for a good state `s` the configuration satisfies the hypotheses
of Section 7 (`hyp`) and the boundary invariant (`invariant`), so the master inequality gives
`𝒫(R) > 0` and an exterior potential `X` to which a selection step applies (`step`); the new
generation keeps the state good (`good_append`). Every generation removes mass `2πg` from the
residual (`mass_resid`), which is impossible for more than `∫ V/(2πg)` generations.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

/-- **Selection** (paper, Section 11): for small `g`, `M_∞(V) ≤ 𝒫(V)` for every bounded
compactly supported admissible potential `V`. -/
theorem selection : ∀ᶠ g in 𝓝[>] 0, ∀ V : Plane → ℝ, Admissible g V →
    BddAbove (Set.range V) → HasCompactSupport V →
    momentSum ⊤ g V ≤ ENNReal.ofReal (price g V) := by
  obtain ⟨β₀, hβ₀, hMa⟩ := master (1 / 100000) (by norm_num)
  obtain ⟨b₁, hb₁, hSt⟩ := step
  set β : ℝ := min β₀ (b₁ / 20) with hβdef
  have hβ : 0 < β := lt_min hβ₀ (by positivity)
  set b : ℝ := b₁ / 2 with hbdef
  have hb : 0 < b := by positivity
  have hβb : 5 * β < b := by
    have : β ≤ b₁ / 20 := min_le_right _ _
    linarith
  obtain ⟨ν₀, hν₀, hMa⟩ := hMa β hβ (min_le_left _ _)
  obtain ⟨M₀, hMa⟩ := hMa ν₀ hν₀ le_rfl
  obtain ⟨c₀, hc₀, hMa⟩ := hMa (max M₀ 0) (le_max_left _ _)
  obtain ⟨νₑ, hνₑ, hSt⟩ := hSt b hb (by linarith)
  set ν₆ : ℝ := min (νₑ / 2) (min (ν₀ / 2) (1 / 4)) with hν₆def
  have hν₆ : 0 < ν₆ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hν₆e : ν₆ < νₑ := (min_le_left _ _).trans_lt (by linarith)
  have hν₆ν : 2 * ν₆ ≤ ν₀ := by
    have : ν₆ ≤ ν₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hν₆q : ν₆ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC, hSt⟩ := hSt ν₆ hν₆ hν₆e c₀ hc₀ (max M₀ 0) (le_max_right _ _)
  have hMa := hMa c₀ hc₀ le_rfl (16 * C) (by positivity)
  have hHy := hyp (C := C) (M := max M₀ 0) hβ hβb hν₆ hν₆ν hc₀
  have hIn := invariant (c := 1 / 100000) (C := C) (M := max M₀ 0) (by norm_num) hC
    (le_max_right _ _)
  filter_upwards [hMa, hSt, hHy, hIn, mass_resid, self_mem_nhdsWithin] with
    g hMg hSg hHg hIg hmass hg
  have hg0 : 0 < g := hg
  intro V hV hVb hVc
  by_contra hviol
  rw [not_le] at hviol
  have key : ∀ n : ℕ, ∃ s : List Gen, Good g ν₆ b c₀ C (max M₀ 0) V s ∧ s.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], good_nil, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs, hlen⟩ := ih
      obtain ⟨hB, hHyp, hBB, hpl⟩ := hHg V s hV.isPot hVb hVc hs
      have hinv := hIg ν₆ b c₀ β V s hs hpl hHyp.pole_close
      obtain ⟨hR, X, hRX, hX, hXb, hXc, hXd, hXm⟩ :=
        hMg (Site s) (config g β V s) (bdry g s) hB hHyp hBB hinv hviol
      rw [config_R] at hR hRX hXd
      obtain ⟨G, hG⟩ := hSg (resid g V s) X (resid_isPot hV.isPot s) hR hRX hX hXb hXc hXd hXm
      exact ⟨s ++ [G], good_append.2 ⟨hs, hG⟩, by simp [hlen]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (mass V / (2 * Real.pi * g))
  obtain ⟨s, hs, rfl⟩ := key n
  have h1 := hmass ν₆ b c₀ C (max M₀ 0) V s hν₆ hν₆q hb.le hV.isPot hVb hVc hs
  have h2 : 0 ≤ mass (resid g V s) := mass_nonneg (resid_nonneg s)
  have h3 : 0 < 2 * Real.pi * g := by positivity
  rw [div_lt_iff₀ h3] at hn
  linarith

end LTSmallExp.Selection
