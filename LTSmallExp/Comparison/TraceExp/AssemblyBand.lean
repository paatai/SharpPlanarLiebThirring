import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Comparison.TraceExp.AssemblyBandProofExc
import LTSmallExp.Comparison.TraceExp.AssemblyBandProofRem

/-!
# Section 10: the trace remainder of one band

(paper, lines 1777–1800 and 1853–1862.) The estimates of the trace remainder `traceRem` of one
band that do not involve the summation over the bands; they are common to configurations and
compact configurations.

## Statements
* `RealFormData.traceRem_le_band`: the remainder of one band is at most the excess term
  `|exc| ∫ w`, the diagonal of `J₀` at the marks, the divided differences of the pairs, and
  errors bounded by the excess weights `A'_i`, the right sides of (col) on the half rectangles
  `ℛ_i` (`ch_i`) and on the band rectangle (`cb_i`), and the Schatten sizes `Sq` of `Q` and `J3`
  of `J₀` on the upper half of the band.
* `BandSites.schattenPow_J₀m_le`: the `𝔖_{3/2}` size of
  `J₀ = −2πF + Ce^{−cK}𝒰ᵀ𝒰 + CNᵀN + (C/d)PᵀP + C_I diag(I_i)`; `BandSites.re_J₀m_diag`
  (proved): its diagonal.
* `Config.bandData_excCost_le`: `n_exc + Σ |A'_i|` of the band data of a configuration is at
  most `excCost` of (exc).
* `CompactConfig.bandExt_bad`, `CompactConfig.bandExt_colBound`, `CompactConfig.bandExt_bSum`,
  `CompactConfig.bandData_exc`, `CompactConfig.bandData_excA` (proved): for compact
  configurations (`R = Z_κ = 0`, hence `X_κ = Y₀ = 0`) there are no bad squares, and the right
  side of (col), `b_i`, the excess columns and `A'_i` vanish.

The column bounds and the moments of the band data are those of the exterior data of its band
sites: `(S.bandData λ κc).colBound k z = S.ext.colBound (S.enum k) z` and
`(S.bandData λ κc).siteMass k = S.ext.siteMass (S.enum k)` hold by definition.

## Proof of `RealFormData.traceRem_le_band`
* `J′ = J₀ + 8π diag(A'_i) + S₀`. At a mark with `w(z_i) ≠ 0`, `|z_i| ≤ 11d/20`, so `z_i` lies in
  `ℛ_i`; by the factorization `S₀ = 2π W₀^♯ (1 + √Y₀ G_{A₀} √Y₀) W₀` at real `z = z̄`,
  `|(S₀)_ii(z_i)| ≤ 2π C_M ‖W₀_i(z_i)‖² ≤ C ch_i` by (col) (`elim_col`), and `0 ≤ w ≤ 2`.
* `(B_i⁺)² ≤ C ch_i` by (col).
* `sqSupE ≤ Sq`.
* `bSupE ≤ ‖J₀‖_{3/2} + 8π ‖diag A'‖_{3/2} + ‖S₀‖_{3/2} + 2C_b sup ‖B‖²_{𝔖₃}` (`Im z < 7d/10 ≤ 1`,
  the triangle inequality in `𝔖_{3/2}`). By Hölder `‖S₀(z)‖_{3/2} ≤ 2π C_M ‖W₀(z̄)‖_{𝔖₃}
  ‖W₀(z)‖_{𝔖₃}`, and `‖L‖³_{𝔖₃} ≤ ‖L‖ ‖L‖²_{HS}` with the operator bound `Ce^{−c'K}` of (col) for
  the families `W₀(z)`, `B(z)`, `W₀(z̄)`, `B(z̄)` (`z̄` lies in the band rectangle). The power mean
  inequality gives the `3/2` power.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-! ### One band -/

/-- **The trace remainder of one band** (lines 1777–1800, 1853–1862): with the constants of
`RealFormData.Hyp`, the cutoffs and the middle operator bound `C_M` of `S₀`, for a weight
`0 ≤ w ≤ 2` vanishing for `|x| > 11d/20`, `traceRem` is at most
`|exc| ∫ w + Σ_i w(z_i) Re (J₀)_ii(z_i) + Σ_{i<j} [z_i, z_j](w Re(Q_ij Q_ji)) +
C(Σ|A'_i| + (1 + K T W) Σ ch_i) + C K W d^{−5}(Sq + (1 + C_b)²(J3 + Σ|A'_i|^{3/2} +
e^{−c₂K} Σ cb_i))`, where `ch_i` bounds the right side of (col) on `ℛ_i`, `cb_i` on the band
rectangle, `Sq` the size `‖Q‖³_{𝔖₃}` and `J3` the size `‖J₀‖^{3/2}_{𝔖_{3/2}}` on the upper half of
the band. -/
theorem RealFormData.traceRem_le_band : ∀ Cu Cψ CM : ℝ, ∃ C c₂ g₀ K₀ : ℝ, 0 < C ∧ 0 < c₂ ∧
    0 < g₀ ∧ ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu →
      D.Cutoffs Cψ P.ψ P.χ → D.g ≤ g₀ → K₀ ≤ D.K →
      (∀ z ∈ bandRect D.d,
        ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ CM) →
      ∀ (w : ℝ → ℝ) (K W Cb Sq J3 : ℝ) (cb ch : Fin N → ℝ),
        (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) → (∀ x, 11 / 20 * D.d < |x| → w x = 0) →
        0 ≤ K → 0 ≤ W → 0 ≤ Cb → 0 ≤ Sq → 0 ≤ J3 → (∀ i, 0 ≤ cb i) → (∀ i, 0 ≤ ch i) →
        (∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) →
        (∀ z ∈ upperRect D.d, schattenPow (3 / 2) (D.J₀ z) ≤ J3) →
        (∀ i, ∀ z ∈ bandRect D.d, D.colBound i z ≤ cb i) →
        (∀ i, ∀ z ∈ halfRect D.d D.T (D.zm i), D.colBound i z ≤ ch i) →
        D.traceRem P w K W Cb ≤
          (D.exc P).card * (∫ x, w x) + ∑ i, w (D.zm i) * (D.J₀ (D.zm i) i i).re +
            ∑ i, ∑ j ∈ Finset.Ioi i,
              divDiff (fun x : ℝ => w x * (D.Q x i j * D.Q x j i).re) (D.zm i) (D.zm j) +
            C * (∑ i, |D.excA P i| + (1 + K * D.T * W) * ∑ i, ch i) +
            C * K * W * (D.d ^ 5)⁻¹ * (Sq + (1 + Cb) ^ 2 *
              (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) + Real.exp (-(c₂ * D.K)) * ∑ i, cb i)) :=
  BandRem.traceRem_le_band_aux

/-! ### The matrix `J₀` of a band -/

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- **The `𝔖_{3/2}` size of `J₀`**: the triangle inequality in `𝔖_{3/2}` for the five terms of
`J₀` (`‖Σ_{k ≤ 5} A_k‖^{3/2}_{3/2} ≤ √5 Σ ‖A_k‖^{3/2}_{3/2}`), with
`‖diag(I_i)‖^{3/2}_{3/2} = Σ |I_i|^{3/2}`. -/
theorem schattenPow_J₀m_le (lam : ℝ) (κc : BandConsts) (z : ℂ) :
    schattenPow (3 / 2) (S.J₀m lam κc z) ≤
      3 * ((2 * Real.pi) ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.Fm lam κc z) +
        |κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g))| ^ (3 / 2 : ℝ) *
          schattenPow (3 / 2) (S.UtU κc z) +
        |κc.CJ| ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.NtN κc z) +
        |κc.CJ / Scales.d₀' S.g| ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.PtP κc z) +
        |κc.CI| ^ (3 / 2 : ℝ) * ∑ k, |S.innerW (S.site k)| ^ (3 / 2 : ℝ)) :=
  BandSchatten.schattenPow_J₀m_le_aux S lam κc z

/-- **The diagonal of `J₀`**: `Re (J₀)_kk = −2π Re F_kk + Ce^{−cK} Re (𝒰ᵀ𝒰)_kk + C Re (NᵀN)_kk +
(C/d) Re (PᵀP)_kk + C_I I_k`. -/
theorem re_J₀m_diag (lam : ℝ) (κc : BandConsts) (z : ℂ) (k : Fin S.nAct) :
    (S.J₀m lam κc z k k).re =
      -(2 * Real.pi) * (S.Fm lam κc z k k).re +
        κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * (S.UtU κc z k k).re +
        κc.CJ * (S.NtN κc z k k).re + κc.CJ / Scales.d₀' S.g * (S.PtP κc z k k).re +
        κc.CI * S.innerW (S.site k) := by
  simp only [BandSites.J₀m, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  simp only [Complex.ofReal_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]

end BandSites

/-! ### The excess columns of a configuration -/

/-- **`n_exc + Σ |A'_i|` of a band of a configuration** (lines 1617–1625): the excess columns of
the band data are the excess sites of (exc) and `A'_i` its weights, through the enumeration of
the active sites and `Config.bandExt_siteMass`; `A'_i ≥ 0` for `C₁ ≥ 0` (`Z_κ ≥ 0` for
`C_Z ≥ 0`). -/
theorem Config.bandData_excCost_le {ι : Type} [Fintype ι] (cfg : Config ι) {g c₀ CZ β M : ℝ}
    (κc : BandConsts) (P : ElimChoice) (n : ℤ) (hCZ : 0 ≤ CZ) (hC₁ : 0 ≤ P.C₁) :
    ((cfg.bandData g c₀ CZ β M κc n).exc P).card +
        ∑ k, |(cfg.bandData g c₀ CZ β M κc n).excA P k| ≤
      cfg.excCost g CZ P.C₁ P.c₁ P.ε' n :=
  BandExc.bandData_excCost_le_aux cfg κc P n hCZ hC₁

/-! ### Compact configurations -/

namespace CompactConfig

variable {ι : Type} [Fintype ι] (cc : CompactConfig ι) (g : ℝ)

/-- A band of a compact configuration has no bad squares: the `L^{1+g/2}` norms of `R = 0` and
`Z_κ = 0` vanish on every square. -/
theorem bandExt_bad (hg : 0 < g) (n : ℤ) : (cc.bandExt g n).bad = ∅ := by
  have hq : (1 + g / 2 : ℝ) ≠ 0 := by positivity
  have h0 : ∀ m : Fin 2 → ℤ, sqLpNorm (1 + g / 2) (0 : Plane → ℝ) m = 0 := by
    intro m
    simp [sqLpNorm, Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]
  ext m
  simp only [ExtData.bad, CompactConfig.bandExt, h0, Set.mem_empty_iff_false, iff_false]
  simp only [Set.mem_ofPred_eq, not_or, not_lt]
  exact ⟨by positivity, by positivity⟩

/-- The right side of (col) vanishes for a compact configuration: `Y₀ = 0` and there are no bad
squares (`R = Z_κ = 0`). -/
theorem bandExt_colBound (hg : 0 < g) (n : ℤ) (i : ↥(cc.active g (bandMom g n))) (z : ℂ) :
    (cc.bandExt g n).colBound i z = 0 := by
  have hbad := cc.bandExt_bad g hg n
  have hY : (cc.bandExt g n).Y₀ = 0 := by
    funext y
    simp [ExtData.Y₀, ExtData.Xκ, CompactConfig.bandExt]
  have he : IsEmpty {m : Fin 2 → ℤ // m ∈ (cc.bandExt g n).bad ∧
      (cc.bandExt g n).K / 16 ≤ Metric.infDist ((cc.bandExt g n).x i) (unitSquare m)} :=
    ⟨fun m => by simpa [hbad] using m.2.1⟩
  simp only [ExtData.colBound, hY, tsum_empty]
  simp

/-- `b_i = 0` for a compact configuration: there are no bad squares. -/
theorem bandExt_bSum (hg : 0 < g) (n : ℤ) (a : ↥(cc.active g (bandMom g n)) → ℝ)
    (i : ↥(cc.active g (bandMom g n))) :
    (cc.bandExt g n).bSum a i = 0 := by
  have hbad := cc.bandExt_bad g hg n
  have he : IsEmpty {m : Fin 2 → ℤ // m ∈ (cc.bandExt g n).farBad} :=
    ⟨fun m => by simpa [hbad] using m.2.1⟩
  simp only [ExtData.bSum, tsum_empty]

/-- There are no excess columns for a compact configuration: `m_i = 0`. -/
theorem bandData_exc (M : ℝ) (κc : BandConsts) (n : ℤ) (P : ElimChoice) :
    (cc.bandData g M κc n).exc P = ∅ := by
  have h : ¬ Real.exp (P.ε' * Scales.K g) < 0 := not_lt.2 (Real.exp_pos _).le
  unfold RealFormData.exc
  refine Finset.filter_false_of_mem fun k _ => ?_
  simpa [ExtData.siteMass, CompactConfig.bandData, BandSites.bandData,
    CompactConfig.bandSites, CompactConfig.bandExt] using h

/-- `A'_i = 0` for a compact configuration: `m_i = 0`. -/
theorem bandData_excA (M : ℝ) (κc : BandConsts) (n : ℤ) (P : ElimChoice)
    (k : Fin (cc.bandSites g n).nAct) :
    (cc.bandData g M κc n).excA P k = 0 := by
  simp [RealFormData.excA, ExtData.siteMass, CompactConfig.bandData, BandSites.bandData,
    CompactConfig.bandSites, CompactConfig.bandExt]

end CompactConfig

end LTSmallExp.Comparison
