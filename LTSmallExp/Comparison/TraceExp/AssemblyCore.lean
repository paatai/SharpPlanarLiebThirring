import LTSmallExp.Comparison.TraceExp.AssemblyBand
import LTSmallExp.Comparison.TraceExp.AssemblySum
import LTSmallExp.Comparison.TraceExp.AssemblyCoreDefs
import LTSmallExp.Comparison.TraceExp.AssemblyCoreBand
import LTSmallExp.Comparison.TraceExp.AssemblyCoreSum
import LTSmallExp.Comparison.TraceExp.AssemblyPairs

/-!
# Section 10: the summation over the bands, the common core

(paper, lines 1847–1885.) The summation over the bands for a family of bands `S n`, `n ∈ ℤ`, with
the band momenta `κ_n = e^{dn}`, common poles `p_i`, centers `x_i`, cores `C_i` and pole fields
`u_i`, and abstract right sides `E_in`, `E_exc`, `E_h`, `E_b`, `D'` of (inner), (exc), (oneside),
its full version and (offsum) (`AssemblyCore.Inputs`). For configurations these are the right
sides of `InnerSumStatement`, `ExcStatement`, `OnesideStatement`, `OnesideFullStatement` and
`D' = Config.Dprime`; for compact configurations all of them vanish.

## Proof of `AssemblyCore.bandRem_sum`
Bound each remainder by `RealFormData.traceRem_le_band`, with `Sq` the band term of (offsum),
`J3` by `BandSites.schattenPow_J₀m_le`, (fastF), (cubes) and (offsum), and `cb_i`, `ch_i` the
suprema of (oneside_full) and (oneside); multiply by `rκ_n^r` and sum over `n ∈ A`.
* The diagonal of `J₀` at the marks (`BandSites.re_J₀m_diag`): `−2π Re F_ii ≤ −2πcλe_{iℓ} +
  2πCλb_i`; `Ce^{−cK}|(𝒰ᵀ𝒰)_ii| ≤ Ce^{−cK}g^{−C}e_{iℓ}` is absorbed by half of the gain; the marks
  of `NᵀN`, `PᵀP` by (offsum); `C_I I_i` by (inner), with `w ≤ 2`.
* The gain: by `gain_core` and `AssemblySum.gain_sum_lower`,
  `λΣ_n κ_n^r Σ_i w(z_i)e_{iℓ} ≥ A⁻¹λ(Σ_i p_i^r e_i + Σ_n κ_n^r Σ_i w(z_i) gΣ_{j fast, s_ij ≤ 4d}
  L(v_ij)²)`; by `gain_core`, `AssemblySum.gain_sum_upper` and `AssemblySum.sum_bands_fast_le`,
  `Σ_n κ_n^r Σ_i e_{iℓ} ≤ CG`, `G = AssemblyCore.offG`.
* The pairs of a band (`k < l`, both active, `s_ij ≤ 4d`): by the coupling,
  `w Re(Q_kl Q_lk) = w Q_ij(dn + ·)²`. For `s_ij ≤ d` both sites are active in every band where
  a weight is nonzero, so the band sum is `(e^{ry}Q_ij²)[log p_i, log p_j]`
  (`hasSum_divDiff_band`), at most `−c min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij)`
  (`pairSaving_perturbed_min`). For `d < s_ij ≤ 4d`, `p_i < p_j`, the pair term of a band is
  `(w(z_j)Q_ij(log p_j)² − w(z_i)Q_ij(log p_i)²)/s_ij`: the adverse endpoint sums to at most
  `p_j^r Q_ij(log p_j)²/d ≤ Cd⁻¹e^{−cdK} p_i^r L(v_ij)²` (`K₀(e^s v) ≤ 12 L(e^s v)`,
  `v_ij ≥ cK`), and in every band with `w(z_i) ≠ 0` the site `j` is active (favorable endpoint,
  `Q_ij(log p_i)² ≥ cL(v_ij)²`) or fast (the gain term `gL(v_ij)²`).
* `G_*`: the pairs with `s_ij ≤ d` give its first part; for its second part only one faster
  witness per site is needed, a pair with `d < s_ij ≤ 4d` or the individual witness
  `e_i ≥ c′L(v_ij)²/(g⁻¹ + s_ij)` (`gain_witness_core`) for `s_ij > 4d`.
* The costs `Cg^{−C}λ^{3/2}G + Cd^{−7}e^{−cdK}(G + D')` are absorbed by `cgλG` once
  `Cg^{−C}√λ = o(g)` (`M ≥ M₀`) and since `dK ≫ log(1/g)`; the `𝔖_{3/2}` sizes of `diag(A'_i)` and
  `diag(I_i)` are at most `e^{−cK}` and `e^{−cJ}` times their traces.
* The constants: `M₀ = 2C_F + 3`, `c′ = min(c_p/2, πc_F min(1, c_w)/(2A))`, `C = C₀` of
  `band_le` and `c″ = min(c₂, c_o/2)`; for `g` small the smallness conditions of
  `AssemblyCore.sum_rem_le` hold, since `M/2 − C_F − 23/20 > 0` and `dK ≫ log(1/g)`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C besselK0 besselK1)
open LTFixedRank.Exps (r)

namespace AssemblyCore

/-- **The summation over the bands, common core** (lines 1847–1885): with the inputs
`AssemblyCore.Inputs` and `M ≥ M₀`,
`Σ_{n ∈ A} rκ_n^r Rem_n + c′rG_* ≤ (2C_I + 1)E_in + CE_exc +
rC((1 + T)E_h + e^{−c″K}E_b + e^{−c″dK}D')`. The constant `M₀` depends only on the polynomial
loss `C_F`; the coefficient of `E_in` only on `C_I`. -/
theorem bandRem_sum : ∀ (κc : BandConsts) (Cu Cψ CM C₁ c₁ ε' K W Cb Mc cu Cu' R₀ CF cF cQ co ci : ℝ),
    0 ≤ κc.CI → 0 ≤ κc.CJ → 0 < κc.cJ → 0 < C₁ → 0 < c₁ → 0 < ε' → 2 * ε' < c₁ →
    0 ≤ K → 0 ≤ W → 0 ≤ Cb → 0 < Mc → 0 < cu → 0 < Cu' → 0 ≤ CF → 0 < cF → 0 < cQ →
    0 < co → 0 < ci →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∃ c' C c'' : ℝ, 0 < c' ∧ 0 < C ∧ 0 < c'' ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (S : ℤ → BandSites ι) (pl : ι → ℝ)
      (x : ι → Plane) (Cc u : ι → Plane → ℝ) (P : ℤ → ElimChoice) (A : Finset ℤ)
      (Ein Eexc Eh Eb Dp : ℝ),
      Inputs g M κc Cu Cψ CM C₁ c₁ ε' Mc cu Cu' R₀ CF cF cQ co ci S pl x Cc u P A
        Ein Eexc Eh Eb Dp →
      0 ≤ Ein → 0 ≤ Eexc → 0 ≤ Eh → 0 ≤ Eb → 0 ≤ Dp →
      ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) *
          ((S n).bandData (g ^ M) κc).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb +
        c' * r g * Gstar g (Scales.d₀' g) (g ^ M) pl x ≤
      (2 * κc.CI + 1) * Ein + C * Eexc +
        r g * C * ((1 + Scales.T₀ g) * Eh + Real.exp (-(c'' * Scales.K g)) * Eb +
          Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) * Dp) := by
  intro κc Cu Cψ CM C₁ c₁ ε' K W Cb Mc cu Cu' R₀ CF cF cQ co ci hCI hCJ hcJ hC₁ hc₁ hε' hεc
    hK hW hCb hMc hcu hCu' hCF hcF hcQ hco hci
  obtain ⟨C₀, c₂, hC₀, hc₂, hband⟩ := band_le κc Cu Cψ CM C₁ c₁ ε' K W Cb Mc cu Cu' R₀ CF cF cQ
    co ci hCI hCJ hcJ hC₁ hc₁ hε' hεc hK hW hCb hCF hcF hci
  obtain ⟨cp, Ca, ca, cf, hcp, hCa, hca, hcf, hpairs⟩ := AssemblyPairs.pair_sum cQ hcQ
  obtain ⟨Ag, S₀, hAg, hgain⟩ := gain_core cu Cu' R₀ Mc hcu hCu' hMc
  obtain ⟨cw, hcw, hwit⟩ := gain_witness_core cu Cu' R₀ Mc hcu hMc
  have hAg0 : 0 < Ag := by linarith
  have hπcF : 0 < Real.pi * cF := mul_pos Real.pi_pos hcF
  refine ⟨2 * CF + 3, fun M hM => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = min (cp / 2) (Real.pi * cF * min 1 cw / (2 * Ag)) :=
    ⟨_, rfl⟩
  obtain ⟨c'', hc''def⟩ : ∃ c'' : ℝ, c'' = min c₂ (co / 2) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc'def]; exact lt_min (by linarith) (by positivity)
  have hc''0 : 0 < c'' := by rw [hc''def]; exact lt_min hc₂ (by linarith)
  refine ⟨c', C₀, c'', hc'0, hC₀, hc''0, ?_⟩
  have hgmax : 0 < min (1 / 2) (min (cf * Ag / (Real.pi * cF)) (2 * cp * Ag / (Real.pi * cF))) := by
    positivity
  filter_upwards [hband M hM0, hpairs, hgain, hwit, self_mem_nhdsWithin, Ioc_mem_nhdsGT hgmax,
    eventually_d₀'_le (show (0 : ℝ) < 1 / 10 by norm_num),
    Scales.tendsto_K.eventually_ge_atTop (max (Real.exp 1 * S₀) (Real.exp (11 / 10))),
    eventually_rpow_exp_neg_dK_le (8 * Ag * C₀ / (Real.pi * cF)) (M + 1 + 21 / 100) hco,
    eventually_rpow_exp_neg_dK_le (4 * Ag * Ca / (Real.pi * cF)) (M + 1 + 3 / 100) hca,
    eventually_rpow_exp_neg_dK_le 1 (21 / 100) (half_pos hco),
    Selection.eventually_mul_rpow_neg_le (C := 80 * Ag ^ 2 * C₀ / (Real.pi * cF))
      (a := -(M / 2 - CF - 23 / 20)) (a' := 0) (by linarith)]
    with g hBand hP hG hW (hg : 0 < g) hgI hd10 hKg hE1 hE2 hE3 hE4
  intro ι _ S pl x Cc u P A Ein Eexc Eh Eb Dp h hEin hEexc hEh hEb hDp
  have hg2 : g ≤ 1 / 2 := hgI.2.trans (min_le_left _ _)
  have hgcf : g ≤ cf * Ag / (Real.pi * cF) :=
    hgI.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgcp : g ≤ 2 * cp * Ag / (Real.pi * cF) :=
    hgI.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg1 : g ≤ 1 := by linarith
  have hd : 0 < Scales.d₀' g := d₀'_pos hg
  have hK0 : 0 ≤ Scales.K g := Real.rpow_nonneg hg.le _
  have hK11 : Real.exp (11 / 10) ≤ Scales.K g := (le_max_right _ _).trans hKg
  have hsep : ∀ j j', j ≠ j' → S₀ ≤ max (pl j) (pl j') * dist (x j) (x j') := by
    intro j j' hjj
    have h2 : S₀ ≤ Real.exp (-1) * Scales.K g := by
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hKg) (Real.exp_pos (-1)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    exact h2.trans (h.sep j j' hjj)
  have hpl : ∀ i, 0 < pl i := fun i => (h.core i).pos
  have hgc : ∀ n, ∀ i ∈ (S n).active,
      Ag⁻¹ * (respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
          gainSum g (Scales.d₀' g) (bandMom g n) pl x i) ≤ (S n).eBand κc i ∧
        (S n).eBand κc i ≤
          Ag * (respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
            gainSum g (Scales.d₀' g) (bandMom g n) pl x i) := by
    intro n i hi
    rw [eBand_eq h n i]
    exact hG ι pl x Cc h.core hsep (Scales.d₀' g) hd.le hd10 (bandMom g n) (Real.exp_pos _) i
      (by rw [log_div_bandMom h]; exact (h.active_iff n i).1 hi) (u i) (h.pole i)
  have hwit' : ∀ i j, Real.exp (4 * Scales.d₀' g) * pl i < pl j →
      cw * Lfun (vdist pl x i j) ^ 2 / (g⁻¹ + sgap pl i j) ≤
        respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) :=
    fun i j hij => hW ι pl x Cc h.core (Scales.d₀' g) hd.le i j hij (u i) (h.pole i)
  have hpairs' := hP ι S κc (g ^ M) pl x A h.κ_eq h.pl_eq hpl h.active_iff h.mem_A h.sep
    h.coupling
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ, μ₀ = Real.pi * cF * g ^ M / Ag := ⟨_, rfl⟩
  have hlam : 0 < g ^ M := Real.rpow_pos_of_pos hg M
  have hμ₀0 : 0 ≤ μ₀ := by rw [hμ₀]; positivity
  have hlam1 : g ^ M ≤ 1 := Real.rpow_le_one hg.le hg1 hM0
  have hgM1 : g ^ (M + 1) = g ^ M * g := Real.rpow_add_one hg.ne' M
  have hμg : μ₀ * g ≤ Real.pi * cF * g / Ag := by
    have e : μ₀ * g = Real.pi * cF * g / Ag * g ^ M := by rw [hμ₀]; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hlam1
  have hb : μ₀ * g ≤ cf / Scales.d₀' g := by
    refine hμg.trans (le_trans ?_ (le_div_self hcf.le hd (by linarith)))
    rw [div_le_iff₀ hAg0]
    have := (le_div_iff₀ hπcF).1 hgcf
    linarith
  have hμcp : μ₀ * g ≤ 2 * cp := by
    refine hμg.trans ?_
    rw [div_le_iff₀ hAg0]
    have := (le_div_iff₀ hπcF).1 hgcp
    linarith
  have hc'cp : c' ≤ cp / 2 := by rw [hc'def]; exact min_le_left _ _
  have hc'le : c' ≤ Real.pi * cF * min 1 cw / (2 * Ag) := by rw [hc'def]; exact min_le_right _ _
  have hq1 : Real.pi * cF * min 1 cw / (2 * Ag) ≤ Real.pi * cF / (2 * Ag) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hπcF.le (min_le_left _ _)) (by positivity)
  have hq2 : Real.pi * cF * min 1 cw / (2 * Ag) ≤ Real.pi * cF * cw / (2 * Ag) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hπcF.le)
      (by positivity)
  have hc'1 : c' * g ^ M ≤ μ₀ / 2 := by
    calc c' * g ^ M ≤ Real.pi * cF / (2 * Ag) * g ^ M :=
          mul_le_mul_of_nonneg_right (hc'le.trans hq1) hlam.le
      _ = μ₀ / 2 := by rw [hμ₀]; ring
  have hc'2 : c' * g ^ M ≤ μ₀ / 2 * cw := by
    calc c' * g ^ M ≤ Real.pi * cF * cw / (2 * Ag) * g ^ M :=
          mul_le_mul_of_nonneg_right (hc'le.trans hq2) hlam.le
      _ = μ₀ / 2 * cw := by rw [hμ₀]; ring
  have hu1 : (Scales.d₀' g)⁻¹ = g ^ (-(3 / 100 : ℝ)) := by
    unfold Scales.d₀'
    rw [← Real.rpow_neg hg.le]
    norm_num
  have hu7 : (Scales.d₀' g)⁻¹ ^ 7 = g ^ (-(21 / 100 : ℝ)) := by
    rw [hu1, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  have hu5 : (Scales.d₀' g)⁻¹ ^ 5 = g ^ (-(3 / 20 : ℝ)) := by
    rw [hu1, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  have ha : Ca * Real.exp (-(ca * Scales.d₀' g * Scales.K g)) / Scales.d₀' g ≤ μ₀ * g / 4 := by
    have h2' := le_rpow_of_mul_rpow_le (a := M + 1) (N := 3 / 100) hg hE2
    rw [hgM1, ← hu1] at h2'
    calc Ca * Real.exp (-(ca * Scales.d₀' g * Scales.K g)) / Scales.d₀' g
        = Real.pi * cF / (4 * Ag) * (4 * Ag * Ca / (Real.pi * cF) * (Scales.d₀' g)⁻¹ *
            Real.exp (-(ca * Scales.d₀' g * Scales.K g))) := by
          field_simp
      _ ≤ Real.pi * cF / (4 * Ag) * (g ^ M * g) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = μ₀ * g / 4 := by rw [hμ₀]; ring
  have hO : C₀ * (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co * Scales.d₀' g * Scales.K g)) ≤
      μ₀ * g / 8 := by
    have h1' := le_rpow_of_mul_rpow_le (a := M + 1) (N := 21 / 100) hg hE1
    rw [hgM1, ← hu7] at h1'
    calc C₀ * (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co * Scales.d₀' g * Scales.K g))
        = Real.pi * cF / (8 * Ag) * (8 * Ag * C₀ / (Real.pi * cF) * (Scales.d₀' g)⁻¹ ^ 7 *
            Real.exp (-(co * Scales.d₀' g * Scales.K g))) := by
          field_simp
      _ ≤ Real.pi * cF / (8 * Ag) * (g ^ M * g) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = μ₀ * g / 8 := by rw [hμ₀]; ring
  have hSS : C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (10 * Ag) ≤
      μ₀ * g / 8 := by
    have h4 : 80 * Ag ^ 2 * C₀ / (Real.pi * cF) * g ^ (M / 2 - CF - 23 / 20) ≤ 1 := by
      have := hE4
      rw [neg_neg, neg_zero, Real.rpow_zero] at this
      exact this
    have e : g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) =
        g ^ (M / 2 - CF - 23 / 20) * (g ^ M * g) := by
      rw [hu5, ← Real.rpow_mul hg.le, ← hgM1, ← Real.rpow_add hg, ← Real.rpow_add hg,
        ← Real.rpow_add hg]
      congr 1
      ring
    calc C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (10 * Ag)
        = 10 * Ag * C₀ * (g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ)) := by ring
      _ = Real.pi * cF / (8 * Ag) *
            (80 * Ag ^ 2 * C₀ / (Real.pi * cF) * g ^ (M / 2 - CF - 23 / 20)) * (g ^ M * g) := by
          rw [e]
          field_simp
          norm_num
      _ ≤ Real.pi * cF / (8 * Ag) * 1 * (g ^ M * g) := by gcongr
      _ = μ₀ * g / 8 := by rw [hμ₀]; ring
  have hOD : (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co * Scales.d₀' g * Scales.K g)) ≤
      Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) := by
    have h3 : (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g)) ≤ 1 := by
      have := hE3
      rw [one_mul] at this
      rw [hu7]
      exact this
    have e : Real.exp (-(co * Scales.d₀' g * Scales.K g)) =
        Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g)) *
          Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hc''co : c'' ≤ co / 2 := by rw [hc''def]; exact min_le_right _ _
    have h5 : Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g)) ≤
        Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc''co hd.le) hK0))
    calc (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co * Scales.d₀' g * Scales.K g))
        = ((Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g))) *
            Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g)) := by rw [e]; ring
      _ ≤ 1 * Real.exp (-(co / 2 * Scales.d₀' g * Scales.K g)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ ≤ Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) := by rw [one_mul]; exact h5
  have hBK : Real.exp (-(c₂ * Scales.K g)) ≤ Real.exp (-(c'' * Scales.K g)) := by
    have : c'' ≤ c₂ := by rw [hc''def]; exact min_le_left _ _
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right this hK0))
  exact sum_rem_le h hg hg2 hd hd10 hK11 hC₀.le hAg0 hcw hc'0.le hCI hEin hEexc hEh hEb hDp
    hμ₀ hμ₀0 (hBand ι S pl x Cc u P A Ein Eexc Eh Eb Dp h) hpairs' hgc hwit' ha hb hμcp hc'cp
    hc'1 hc'2 hO hSS hOD hBK

end AssemblyCore

end LTSmallExp.Comparison
