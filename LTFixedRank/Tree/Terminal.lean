import LTFixedRank.Tree.Completions
import LTFixedRank.Tree.PointMatrix
import LTFixedRank.Bessel.Complex
import LTFixedRank.Complex.DetOrder
import LTFixedRank.Tree.Terminal.Defs
import LTFixedRank.Tree.Terminal.Cluster
import LTFixedRank.Tree.Terminal.DividedDiff
import LTFixedRank.Tree.Terminal.TraceTail
import LTFixedRank.Tree.Terminal.Residue
import LTFixedRank.Tree.Terminal.RelDeriv
import LTFixedRank.Tree.Terminal.Sites
import LTFixedRank.Tree.Terminal.MatrixBounds
import LTFixedRank.Tree.Terminal.Legs
import LTFixedRank.Tree.Terminal.Kernel
import LTFixedRank.Tree.Terminal.Pure
import LTFixedRank.Tree.Terminal.Entries
import LTFixedRank.Tree.Terminal.Counting
import LTFixedRank.Tree.Terminal.Core

/-!
# Statement of the bounded terminal margin (paper §6.4, `boundedmargin`)

Everything is in `K_*` units and in the log variable `z = log (u / K_*)`. The data of one bounded
terminal group of `n` sites are the separate log roots `ℓ i`, scaled distances `D i j`, the
analytic completion scalars `f i`, mixed entries `c i j`, the completion error `E i j`, and the
coupled log roots `Z` with their nullities. They live on the strip
`termStrip B β = {z : -β < re z < B + β, |im z| < β}` over the root interval `[0, B]`.

`TerminalHyp` lists exactly what the completions (paper §6.1) provide; `bounded_margin` is the
quantitative form of (boundedmargin), with `Σ_{j ≠ i}` in place of `max_{j ≠ i}`. Returning to
the original units multiplies both sides by `K_*^r = 1 + o(1)`: `p_i = K_* e^{ℓ_i}`, and the
coupled roots are `K_* e^t`, `t ∈ Z`, with multiplicity `chargeNullity`. Proof owned by milestone
P21 (contour argument, Cauchy estimates, half-disc two-constants bound).
-/

open Complex Set
open scoped Matrix

noncomputable section

namespace LTFixedRank

set_option maxHeartbeats 1000000 in
/-- **Bounded terminal margin** (paper (boundedmargin), in `K_*` units). For fixed `n ≥ 2`, width
bound `B`, strip half-width `β ≤ 1` and constant `C`, there are `c > 0` and thresholds such that
for every group with `γ ≤ γ₀`, `ε ≤ ε₀`, all scaled distances `≥ d₀` and `0 < r ≤ 1`:
`Σ_i e^{r ℓ_i} - Σ_{t ∈ Z} ν(t) e^{r t} ≥ c r Σ_i Σ_{j ≠ i} K(e^{ℓ_i} D_ij)²`. -/
theorem bounded_margin (n : ℕ) (hn : 2 ≤ n) {B β C : ℝ} (hB : 0 < B) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ γ₀ > 0, ∃ ε₀ > 0, ∃ d₀ : ℝ,
      ∀ (r γ ε : ℝ) (ℓ : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (f : Fin n → ℂ → ℂ)
        (c' E : Fin n → Fin n → ℂ → ℂ) (Z : Finset ℝ),
        0 < r → r ≤ 1 → 0 < γ → γ ≤ γ₀ → 0 ≤ ε → ε ≤ ε₀ →
        (∀ i j, i ≠ j → d₀ ≤ D i j) →
        TerminalHyp B β C ε γ ℓ D f c' E Z →
        c * r * ∑ i, ∑ j ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i j) ^ 2 ≤
          ∑ i, Real.exp (r * ℓ i) -
            ∑ t ∈ Z, (chargeNullity f c' E t : ℝ) * Real.exp (r * t) := by
  obtain ⟨C₇, C₄, hC₇, hC₄, hmixed⟩ := norm_mixed_le hB.le hβ hβ1 (by linarith : (0 : ℝ) ≤ C)
  obtain ⟨ε₁, hε₁, d₁, hpure⟩ := pure_pair_le hB hβ hβ1 hC
  have hK₀0 : 0 ≤ max C C₄ := le_max_of_le_left (by linarith)
  obtain ⟨C_A, hCA, hsite⟩ := legW_le_site (K₀ := max C C₄) (B := B)
    (P := 2 * (2 * 8 ^ (n ^ 2)) + 2) (A := 8 * Real.exp B + 1) hK₀0 hB.le (by positivity)
    (by positivity)
  set P : ℝ := 2 * (2 * 8 ^ (n ^ 2)) + 2 with hP
  set y₁ := min (β / 4) (1 / (8 * C)) with hy₁
  set Ci := C_A + 36 * Real.exp 2 with hCi
  set Kn := C₇ + C * n ^ 2 with hKn
  set Km := 2 * C₇ * C * n ^ 2 + C ^ 2 * n ^ 4 with hKm
  set cB := ddConst B with hcB
  have hcB0 : 0 < cB := ddConst_pos hB
  have hy₁0 : 0 < y₁ := lt_min (by positivity) (by positivity)
  have hP0 : 0 < P := by positivity
  set KR : ℝ := (n : ℝ) * (2 * 8 ^ (n ^ 2)) * Real.exp (B + 1) *
    ((n : ℝ) ^ 2 * Km * Ci ^ 2 * 96 + 2 * (n : ℝ) ^ 3 * 16 * Kn ^ 2 * Ci ^ 2 * (48 * Kn)) with hKR
  have hKn0 : 0 ≤ Kn := by positivity
  have hKR0 : 0 ≤ KR := by positivity
  obtain ⟨D₅, hD₅⟩ := exists_threshold 1 (ε' := 1 / (2 * (96 * (n : ℝ) ^ 2 * Kn + 1)))
    (by positivity)
  obtain ⟨D₆, hD₆⟩ := exists_threshold 2 (ε' := cB / (16 * (KR + 1))) (by positivity)
  set m : ℝ := min (min (1 / 2) (β / 16)) (min (y₁ / 2) (1 / (8 * max C C₄))) with hm
  have hm0 : 0 < m := by
    have : 0 < max C C₄ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  set Klin : ℝ := 4 / 3 * Real.exp B * C * n with hKlin
  have hKlin0 : 0 < Klin := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine ⟨cB / 8, by positivity, min 1 (cB / (16 * Klin)), lt_min one_pos (by positivity),
    min ε₁ (1 / 8), lt_min hε₁ (by norm_num),
    max (max (max 6 d₁) (max (P / m) 48)) (max (max D₅ D₆) (4 / 3 * Ci * n)), ?_⟩
  intro r γ ε ℓ D f c' E Z hr0 hr1 hγ0 hγ hε0 hε hsep H
  have hn0 : 0 < n := by omega
  -- the minimal separation
  have hne : (Finset.univ.offDiag : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn0⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image _ (fun p : Fin n × Fin n => D p.1 p.2) hne
  set d := D p.1 p.2 with hd
  have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
  have hdD : ∀ i j, i ≠ j → d ≤ D i j := fun i j hij =>
    hpmin (i, j) (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩)
  have hdmin : ∃ i j, i ≠ j ∧ D i j = d := ⟨p.1, p.2, hpne, rfl⟩
  have hd₀ := hsep p.1 p.2 hpne
  rw [← hd] at hd₀
  have hd6 : 6 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    ((le_max_left _ _).trans hd₀)
  have hd1 : d₁ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    ((le_max_left _ _).trans hd₀)
  have hdm : P / m ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    ((le_max_left _ _).trans hd₀)
  have hd48 : 48 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    ((le_max_left _ _).trans hd₀)
  have hd5 : D₅ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    ((le_max_right _ _).trans hd₀)
  have hd6' : D₆ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    ((le_max_right _ _).trans hd₀)
  have hdCi : 4 / 3 * Ci * n ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd₀)
  have hd0 : 0 < d := by linarith
  -- geometric smallness
  have hPd : P / d ≤ m := by
    rw [div_le_iff₀ hd0]
    have := (div_le_iff₀ hm0).1 hdm
    linarith
  have hgeo1 : P / d ≤ 1 / 2 := hPd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgeo2 : P / d ≤ β / 16 := hPd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgeo3 : P / d ≤ y₁ / 2 := hPd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgeo4 : max C C₄ * (P / d) ≤ 1 / 8 := by
    have hK : 0 < max C C₄ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h := hPd.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    have e : max C C₄ * (P / d) = P / d * (8 * max C C₄) / 8 := by ring
    linarith
  -- sizes
  have hsqrt := sqrt_marginSum_le (by linarith) (fun i => (H.ell_mem i).1) hdD
  have hLi : Ci * √(marginSum ℓ D) ≤ 12 * Real.exp (-(d / 4)) := by
    have hCi0 : 0 ≤ Ci := by positivity
    have h1 : Ci * n ≤ Real.exp (3 * d / 4) := by
      have := Real.add_one_le_exp (3 * d / 4)
      linarith
    have h2 : Ci * n * Real.exp (-d) ≤ Real.exp (-(d / 4)) := by
      have e : Real.exp (-(d / 4)) = Real.exp (3 * d / 4) * Real.exp (-d) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc Ci * √(marginSum ℓ D) ≤ Ci * (12 * n * Real.exp (-d)) :=
          mul_le_mul_of_nonneg_left hsqrt hCi0
      _ = 12 * (Ci * n * Real.exp (-d)) := by ring
      _ ≤ 12 * Real.exp (-(d / 4)) := by linarith
  have hLg : 12 * Real.exp (-(d / 4)) ≤ 1 := by
    have h1 : 12 ≤ Real.exp (d / 4) := by
      have := Real.add_one_le_exp (d / 4); linarith
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hμ : (n : ℝ) ^ 2 * (8 * d * (Kn * (12 * Real.exp (-(d / 4))))) ≤ 1 / 2 := by
    have h := hD₅ d hd5
    rw [pow_one] at h
    have hden : 0 < 2 * (96 * (n : ℝ) ^ 2 * Kn + 1) := by positivity
    have : (n : ℝ) ^ 2 * (8 * d * (Kn * (12 * Real.exp (-(d / 4))))) =
        96 * (n : ℝ) ^ 2 * Kn * (d * Real.exp (-(d / 4))) := by ring
    rw [this]
    have hx : 0 ≤ d * Real.exp (-(d / 4)) := by positivity
    calc 96 * (n : ℝ) ^ 2 * Kn * (d * Real.exp (-(d / 4)))
        ≤ (96 * (n : ℝ) ^ 2 * Kn + 1) * (d * Real.exp (-(d / 4))) := by
          have e : (96 * (n : ℝ) ^ 2 * Kn + 1) * (d * Real.exp (-(d / 4))) =
              96 * (n : ℝ) ^ 2 * Kn * (d * Real.exp (-(d / 4))) + d * Real.exp (-(d / 4)) := by ring
          linarith
      _ ≤ (96 * (n : ℝ) ^ 2 * Kn + 1) * (1 / (2 * (96 * (n : ℝ) ^ 2 * Kn + 1))) := by gcongr
      _ = 1 / 2 := by field_simp
  have hrem : KR * (d ^ 2 * Real.exp (-(d / 4))) ≤ cB / 16 := by
    have h := hD₆ d hd6'
    have hx : 0 ≤ d ^ 2 * Real.exp (-(d / 4)) := by positivity
    calc KR * (d ^ 2 * Real.exp (-(d / 4))) ≤ (KR + 1) * (d ^ 2 * Real.exp (-(d / 4))) := by
          have e : (KR + 1) * (d ^ 2 * Real.exp (-(d / 4))) =
              KR * (d ^ 2 * Real.exp (-(d / 4))) + d ^ 2 * Real.exp (-(d / 4)) := by ring
          linarith
      _ ≤ (KR + 1) * (cB / (16 * (KR + 1))) := by gcongr
      _ = cB / 16 := by field_simp
  -- apply the core estimate with the slope parameter raised to `ε₀`
  have hεmax : ε ≤ min ε₁ (1 / 8) := hε
  have H' := H.mono_eps hεmax
  have hγ1 : γ ≤ 1 := hγ.trans (min_le_left _ _)
  have hγlin : 4 / 3 * Real.exp B * C * n * γ ≤ cB / 16 := by
    have h := hγ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have : Klin * γ ≤ cB / 16 := by
      have e : Klin * γ = γ * (16 * Klin) / 16 := by ring
      linarith
    simpa [hKlin] using this
  exact bounded_margin_core hB hβ hβ1 hC hC₇ hC₄ hCA hmixed hpure hsite H' hr0 hr1 hγ0.le hγ1
    hγlin (lt_min hε₁ (by norm_num)) (min_le_left _ _) (min_le_right _ _) hdD hdmin hd6 hd1
    hgeo1 hgeo2 hgeo3 hgeo4 hLi hLg hμ hrem


end LTFixedRank
