import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Comparison.TraceExp.ElimS0Trace
import LTSmallExp.Comparison.Reduction.BandDataHyp
import LTSmallExp.Comparison.TraceExp.IndexMeas
import LTSmallExp.Comparison.TraceExp.BandFinite
import LTSmallExp.Comparison.TraceExp.ElimSchProof
import LTSmallExp.Comparison.TraceExp.AssemblyCompact
import LTSmallExp.Comparison.TraceExp.AssemblyConfig

/-!
# Sections 9–10: the inequality of one band and the summation over the bands

(paper, lines 1777–1885.) The band form `BandSumStatement` of Lemma `spectral` follows from

* `ConfigBandStatement`, the inequality of one band: `∫ w N_V(κe^x) ≤ ∫ w (bandCount +
  N_X(κe^x)) + Rem_n`, with the trace remainder `Rem_n` of the band and constants uniform in
  the band;
* `BandRemSumStatement`, the summation (lines 1847–1885): `Σ_n rκ_n^r Rem_n + c′rG_s ≤ D_*/4 +
  εηℋ + ετ𝒫(R) + Cr(T/J)²𝔅`;
* `SiteVecUniformStatement`, site vectors with a bound uniform in `β` (line 1234),

by summing over the bands (`tsum_add_le_of_band`, proved here) and choosing the constants
(`bandSum_of_steps`). The compact case is the same with `D′ = 0` (line 1712):
`bandSumCompact_of_steps`.

## The inequality of one band
For the band `n`, with band data `D = cfg.bandData … n` (`Reduction/BandData.lean`) and admissible
choices `P` of Section 10, integrate (sch) (`elim_sch_uniform`) against `w = bandWeight r d`:
`∫ w N_V ≤ ∫ w (nFast + |exc| + N_{X_κ} + n_+(D + Q + J′ + S′))`, and bound
`∫ w (n_+(D + Q + J′ + S′) − n_+(D))` by `trace_final_of_input`, whose input comes from
`elim_traceInput_uniform` with `Sq = sup ‖Q‖³_{𝔖₃}` and `b` the quantity of `elim_traceInput`
(suprema over the upper half of the band: `sqSupE`, `bSupE`). This is `RealFormData.band_le`.
The bridges to the terms of a configuration:

* `negCount D.V (e^x) = capCount ⊤ cfg.V (κe^x)`: `D.V = bandScale κ cfg.V` and
  `negCount_bandScale`;
* `negCount D.Xκ (e^x) ≤ capCount ⊤ (cfg.X …) (κe^x)`: `D.Xκ ≤ bandScale κ (cfg.X …)` pointwise
  (`Config.bandExt_Xκ_le`), `negCount_mono_pot` and `negCount_bandScale`. This is an inequality,
  not an equality: `Z_κ` keeps only the `j` with `a_j = p_j/κ ≥ g³` (line 1604);
* `nFast + n_+(D(x)) = bandCount` off the marks (`posIdx_markDiag`, `Config.bandCount_eq`), a
  finite set, hence almost everywhere;
* `w = bandWeight r d` satisfies the hypotheses of `trace_final` with `W` absolute
  (`contDiff_bandWeight`, `support_bandWeight`, `bandWeight_iteratedDeriv_le`), `0 ≤ r`,
  `r d ≤ 1`; it vanishes at the marks outside `[−11d/20, 11d/20]`, so the diagonal terms of
  `trace_final` at those marks drop out.

The remainder (`RealFormData.traceRem`) is signed: the diagonal and divided difference terms may
be negative, and the summation needs them (the gain `−2πF` and the pair savings). The inequality
is therefore stated in `[0, ∞]` as `L + (−Rem)⁺ ≤ U + Rem⁺`, the form summed by
`tsum_add_le_of_band`.

## Uniformity in the band
The frozen `elim_sch` and `elim_traceInput` choose the thresholds `g₀, Kc, Cs, Cb` after the
choice `P`, which contains the cutoffs `ψ, χ` of the band. Different bands need different
cutoffs, so the summation needs thresholds depending on `C₁, c₁, ε'` only: `elim_sch_uniform`,
`elim_traceInput_uniform` (the requested replacements; in the proofs of `elim_sch` and
`elim_traceInput` the cutoffs enter only through `Cψ`).

## The summation (lines 1847–1885)
`bandRemSum_of_inputs` takes as hypotheses the statements of the construction (`band_fastF`,
`band_Fdiag`, `band_cubes`, `band_offsum`, `band_coupling`), the middle operator of `S₀`
(`elim_S₀_trace`), (inner) summed and pointwise (`inner_sum`, `inner_point`), (exc), (oneside)
and (oneside_full). Its proof also uses `gain`, `gain_witness`, `pairSaving_perturbed_min`,
`hasSum_divDiff_band`, `elim_col` and `elim_colSup_sq_le`. `compactBandRemSum_of_inputs` takes
the compact forms of the statements of the construction (`CompactConfig.band_fastF`,
`CompactConfig.band_Fdiag`, `CompactConfig.band_cubes`, `CompactConfig.band_offsum`,
`CompactConfig.band_coupling`).

## Constants (lines 1881–1884)
`c`; `C_I = C_{I,0}(c)(1 + C_ξ)²` with `ρ, C_ξ` absolute (`SiteVecUniformStatement`); `β₀`
(`C_I C(c) β²` small); `β`; the site constants `c_ξ, ν₀`; `ν`; `C_Z ≥ C_{Z,0}`; the constants
`C, c` of `J₀`, `M₁`, `Cu`, `C₁, c₁, ε'`, `K, W, Cb` (`ConfigBandStatement`, after `Cψ` of
`elim_exists_cutoffs`); `M ≥ M₀` (`Cg^{−C}√λ = o(g)`); `c₀ ≤ c₀s`; `c′, C`; `ε`; `g` small. This
is the quantifier order of `BandSumStatement`; no constant of the construction depends on `M` or
`c₀`.

The definitions and the statements are in `TraceExp/AssemblyDefs.lean`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C negCount formIndex)
open LTFixedRank.Exps (r)

/-! ### Uniform elimination -/

/-- **The trace input with thresholds uniform in the cutoffs** (lines 1777–1845):
`elim_traceInput` with `g₀, Kc, Cs, Cb` depending on `C₁, c₁, ε'` and not on the cutoffs of `P`
(requested replacement of `elim_traceInput`). -/
theorem elim_traceInput_uniform : ∃ C₀ K₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ K₀ ∧ ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ,
    0 < C₁' ∧ 0 < c₁' ∧
    ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N) (Sq b : ℝ), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.Small g₀ Kc Cs → (∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) →
      (∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
        Cb * (schattenNorm (3 / 2) (D.gramB P z) +
          schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ b) →
      ∃ (m : ℕ) (xk : Fin m → ℝ) (Pl : Finset ℝ) (f : Fin N → ℂ → L2C)
        (v : Fin N → Fin m → ℂ → L2C) (gout g₀' : Fin N → ℂ → ℂ),
        TraceInput C₀ K₀ N D.zm D.d D.T Sq b (D.colSup P) D.Q (D.Jp P) (D.extS P) Pl f v xk
          gout g₀' :=
  traceInput_uniform_of_col elim_col

/-- **(sch) with thresholds uniform in the cutoffs** (lines 1603–1690): `elim_sch` with
`g₀, Kc, Cs` depending on `C₁, c₁, ε'` and not on the cutoffs `ψ, χ` of `P` (requested
replacement of `elim_sch`). -/
theorem elim_sch_uniform : ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs : ℝ, 0 < g₀ ∧ 0 < Cs ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
        negCount D.V (Real.exp x) ≤
          D.nFast + (D.exc P).card + negCount D.Xκ (Real.exp x) +
            posIdx (markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)) :=
  ElimSch.schUniform_of elim_embedding (fun _ D P _ _ hD hP => elim_haynsworth D P hD hP)
    elim_symm elim_col

/-- **The middle operator of `S₀`** (lines 1646, 1871–1872): `1 + √Y₀ G_{A₀} √Y₀ =
(1 − √Y₀ (H₀ + e^{2z})⁻¹ √Y₀)⁻¹` (`one_add_sqrtMulC_comp_potResC`) is bounded on the band by the
inverse bound of `bsOpC_Y₀_band`. -/
theorem elim_S₀_trace : S₀TraceStatement := s0Trace_main

/-! ### The trace remainder of a band -/

namespace RealFormData

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice)

variable {D} in
/-- The smallness conditions are monotone in the thresholds: a larger `g₀`, a smaller `Kc` and a
smaller `Cs > 0` (using `0 < d ≤ 1`, so that `log(1/d) ≥ 0`). -/
theorem Small.mono {g₀ Kc Cs g₀' Kc' Cs' : ℝ} (h : D.Small g₀ Kc Cs) (hd : 0 < D.d)
    (hd1 : D.d ≤ 1) (hg : g₀ ≤ g₀') (hK : Kc' ≤ Kc) (hCs' : 0 < Cs') (hCs : Cs' ≤ Cs) :
    D.Small g₀' Kc' Cs' where
  g_le := h.g_le.trans hg
  K_ge := by
    have hl : 0 ≤ Real.log (1 / D.d) := Real.log_nonneg (one_le_one_div hd hd1)
    exact (mul_le_mul_of_nonneg_right hK (by linarith)).trans h.K_ge
  Q_le z hz := (h.Q_le z hz).trans (div_le_div_of_nonneg_left hd.le hCs' hCs)
  J₀_le z hz := (h.J₀_le z hz).trans (div_le_div_of_nonneg_left hd.le hCs' hCs)

end RealFormData

/-- `Sq < ∞` if `‖Q‖ ≤ B` on the band rectangle, since `‖Q‖³_{𝔖₃} ≤ N ‖Q‖³`. -/
theorem RealFormData.sqSupE_ne_top {N : ℕ} {D : RealFormData N} {B : ℝ}
    (hQ : ∀ z ∈ bandRect D.d, specNorm (D.Q z) ≤ B) : D.sqSupE ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N * B ^ (3 : ℝ)))
    (iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_)
  exact (schattenPow_le_card_mul (by norm_num) _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (specNorm_nonneg _) (hQ z (upperRect_subset_bandRect _ hz)) (by norm_num))
    (Nat.cast_nonneg _))

/-- **The band supremum `b` is finite** (lines 1640–1679, 1871–1872): on the band rectangle
`‖J₀‖` is bounded, `A′` is a constant diagonal, `|(S₀)_ij| ≤ 2πC ‖W₀_i(z̄)‖ ‖W₀_j(z)‖` by the
bound on the middle operator (`elim_S₀_trace`) and `‖W₀_i‖² + ‖B_i‖² ≤ C colBound_i` (`elim_col`) with `colBound_i` bounded
in `z` (`exists_colBound_le`); `0 < y < 7d/10` on the upper half. -/
theorem RealFormData.bSupE_ne_top : ∀ Cu Cψ : ℝ, ∃ g₁ K₁ : ℝ, 0 < g₁ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₁ → K₁ ≤ D.K → ∀ BJ : ℝ, (∀ z ∈ bandRect D.d, specNorm (D.J₀ z) ≤ BJ) →
      ∀ Cb : ℝ, 0 ≤ Cb → D.bSupE P Cb ≠ ⊤ := by
  intro Cu Cψ
  obtain ⟨C, c', g₂, K₂, hC, -, hg₂, hcol⟩ := elim_col Cu Cψ
  obtain ⟨CS, g₃, hCS, hg₃, hS₀⟩ := elim_S₀_trace Cu Cψ
  refine ⟨min g₂ g₃, K₂, lt_min hg₂ hg₃, fun N D P hD hcut hg hK BJ hJ Cb hCb => ?_⟩
  choose Bc hBc0 hBc using fun i => hD.exists_colBound_le i
  set β : ℝ := C * ∑ i, Bc i with hβ
  have hβ0 : 0 ≤ β := mul_nonneg hC.le (Finset.sum_nonneg fun i _ => hBc0 i)
  have hcolb : ∀ z ∈ bandRect D.d, ∀ i, ‖D.W₀ P i z‖ ^ 2 ≤ β ∧ ‖D.Bcol P i z‖ ^ 2 ≤ β := by
    intro z hz i
    have h1 := (hcol N D P hD hcut (hg.trans (min_le_left _ _)) hK z hz).1 i
    have h2 : C * D.colBound i z ≤ β := mul_le_mul_of_nonneg_left
      ((hBc i z).trans (Finset.single_le_sum (fun j _ => hBc0 j) (Finset.mem_univ i))) hC.le
    exact ⟨by linarith [sq_nonneg ‖D.Bcol P i z‖], by linarith [sq_nonneg ‖D.W₀ P i z‖]⟩
  have hgram : ∀ z ∈ bandRect D.d, specNorm (D.gramB P z) ≤ N * β := by
    intro z hz
    refine specNorm_le_card_mul_of_norm_le hβ0 fun i j => ?_
    have hi := (hcolb z hz i).2
    have hj := (hcolb z hz j).2
    calc ‖D.gramB P z i j‖ = ‖⟪D.Bcol P i z, D.Bcol P j z⟫_ℂ‖ := rfl
      _ ≤ ‖D.Bcol P i z‖ * ‖D.Bcol P j z‖ := norm_inner_le_norm _ _
      _ ≤ β := by nlinarith [sq_nonneg (‖D.Bcol P i z‖ - ‖D.Bcol P j z‖)]
  have hS : ∀ z ∈ bandRect D.d, specNorm (D.S₀ P z) ≤ N * (2 * Real.pi * CS * β) := by
    intro z hz
    have hM := hS₀ N D P hD hcut (hg.trans (min_le_right _ _)) z hz
    have hzc := conj_mem_bandRect hz
    refine specNorm_le_card_mul_of_norm_le
      (mul_nonneg (mul_nonneg (by positivity) hCS.le) hβ0) fun i j => ?_
    have hi := (hcolb _ hzc i).1
    have hj := (hcolb z hz j).1
    have hab : ‖D.W₀ P i (starRingEnd ℂ z)‖ * ‖D.W₀ P j z‖ ≤ β := by
      nlinarith [sq_nonneg (‖D.W₀ P i (starRingEnd ℂ z)‖ - ‖D.W₀ P j z‖)]
    have hin : ‖⟪D.W₀ P i (starRingEnd ℂ z),
        (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (D.W₀ P j z)⟫_ℂ‖ ≤
        CS * (‖D.W₀ P i (starRingEnd ℂ z)‖ * ‖D.W₀ P j z‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖D.W₀ P i (starRingEnd ℂ z)‖ *
            ‖(1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (D.W₀ P j z)‖
          ≤ ‖D.W₀ P i (starRingEnd ℂ z)‖ * (CS * ‖D.W₀ P j z‖) :=
            mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _)).trans
              (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _)
        _ = CS * (‖D.W₀ P i (starRingEnd ℂ z)‖ * ‖D.W₀ P j z‖) := by ring
    have hS0 : ‖D.S₀ P z i j‖ = 2 * Real.pi * ‖⟪D.W₀ P i (starRingEnd ℂ z),
        (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (D.W₀ P j z)⟫_ℂ‖ := by
      rw [RealFormData.S₀, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [hS0]
    calc 2 * Real.pi * ‖⟪D.W₀ P i (starRingEnd ℂ z),
          (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (D.W₀ P j z)⟫_ℂ‖
        ≤ 2 * Real.pi * (CS * (‖D.W₀ P i (starRingEnd ℂ z)‖ * ‖D.W₀ P j z‖)) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ ≤ 2 * Real.pi * (CS * β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hCS.le) (by positivity)
      _ = 2 * Real.pi * CS * β := by ring
  set a : ℝ := 8 * Real.pi * ∑ i, |D.excA P i| with ha
  have hA : specNorm (((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ)) ≤ a := by
    rw [← diagonal_smul]
    refine specNorm_diagonal_le (by positivity) fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => |D.excA P i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (by positivity)
  have hJp : ∀ z ∈ bandRect D.d, specNorm (D.Jp P z) ≤ BJ + a + N * (2 * Real.pi * CS * β) := fun z hz =>
    calc specNorm (D.Jp P z)
        ≤ specNorm (D.J₀ z + ((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ)) +
            specNorm (D.S₀ P z) := specNorm_add_le _ _
      _ ≤ specNorm (D.J₀ z) +
            specNorm (((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ)) +
            specNorm (D.S₀ P z) := add_le_add (specNorm_add_le _ _) le_rfl
      _ ≤ BJ + a + N * (2 * Real.pi * CS * β) := add_le_add (add_le_add (hJ z hz) hA) (hS z hz)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
    (r := 7 / 10 * D.d * (N * (BJ + a + N * (2 * Real.pi * CS * β)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) +
      Cb * ((N * (N * β) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) +
        (N * (N * β) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)))))
    (iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_)
  have hzb : z ∈ bandRect D.d := upperRect_subset_bandRect _ hz
  have h1 := schattenNorm_le_of_specNorm_le (s := 3 / 2) (by norm_num) (hJp z hzb)
  have h2 := schattenNorm_le_of_specNorm_le (s := 3 / 2) (by norm_num) (hgram z hzb)
  have h3 := schattenNorm_le_of_specNorm_le (s := 3 / 2) (by norm_num)
    (hgram _ (conj_mem_bandRect hzb))
  refine add_le_add (mul_le_mul hz.2.2.le h1 (Real.rpow_nonneg (schattenPow_nonneg _ _) _)
    (by have := hD.d_pos; positivity)) (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hCb)

/-- `a⁺ + b⁺ + (−R)⁺ ≤ c⁺ + R⁺` in `[0, ∞]` for `a, b, c ≥ 0` and `b − c ≤ R − a`. -/
theorem ofReal_add_add_ofReal_neg_le {a b c R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b - c ≤ R - a) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal (-R) ≤
      ENNReal.ofReal c + ENNReal.ofReal R := by
  rcases le_total 0 R with hR | hR
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -R ≤ 0), add_zero, ← ENNReal.ofReal_add ha hb,
      ← ENNReal.ofReal_add hc hR]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_of_nonpos hR, add_zero, ← ENNReal.ofReal_add ha hb,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The measure theoretic step of `RealFormData.band_le`: (sch) almost everywhere on
`[−11d/20, 11d/20]` and the trace expansion `∫ w (n_+ − n_+(D)) ≤ R₀`, integrated against a
continuous weight `w ≥ 0` supported there, give `∫ w N_V + (−Rem)⁺ ≤ ∫ w (nFast + n_+(D) + N_X) +
Rem⁺` with `Rem = |exc| ∫ w + R₀`. The index `n_+` is only almost everywhere strongly measurable
on `(−13d/20, 13d/20]`, where the integrals live. -/
theorem lintegral_band_le {N : ℕ} {d R₀ : ℝ} (hd : 0 < d) {w : ℝ → ℝ} (hwc : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {nV nX : ℝ → ℕ∞} (hnX : Measurable fun x => (nX x : ℝ≥0∞)) {p q : ℝ → ℕ}
    (hpN : ∀ x, p x ≤ N) (hqN : ∀ x, q x ≤ N) (hq : Measurable fun x => (q x : ℝ))
    (hpq : AEStronglyMeasurable (fun x => (p x : ℝ) - q x)
      (volume.restrict (Ioc (-(13 / 20 * d)) (13 / 20 * d))))
    (nf e : ℕ) (hsch : ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * d)) (11 / 20 * d) →
      nV x ≤ nf + e + nX x + p x)
    (htr : ∫ x, w x * ((p x : ℝ) - q x) ≤ R₀) :
    (∫⁻ x, ENNReal.ofReal (w x) * nV x) + ENNReal.ofReal (-(e * (∫ x, w x) + R₀)) ≤
      (∫⁻ x, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + (q x : ℝ≥0∞) + nX x)) +
        ENNReal.ofReal (e * (∫ x, w x) + R₀) := by
  set I := Icc (-(11 / 20 * d)) (11 / 20 * d) with hI
  set J := Ioc (-(13 / 20 * d)) (13 / 20 * d) with hJ
  have hIJ : I ⊆ J := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hw_out : ∀ x, x ∉ I → w x = 0 := fun x hx =>
    Function.notMem_support.1 fun h => hx (hws h)
  have hwJ : ∀ x, x ∉ J → w x = 0 := fun x hx => hw_out x fun h => hx (hIJ h)
  have hwcs : HasCompactSupport w := HasCompactSupport.intro isCompact_Icc hw_out
  obtain ⟨Bw, hBw⟩ := hwc.bounded_above_of_compact_support hwcs
  have hwm : Measurable fun x => ENNReal.ofReal (w x) :=
    ENNReal.measurable_ofReal.comp hwc.measurable
  have hJL : ∀ G : ℝ → ℝ≥0∞, ∫⁻ x, ENNReal.ofReal (w x) * G x =
      ∫⁻ x in J, ENNReal.ofReal (w x) * G x := by
    intro G
    refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
    by_contra hxJ
    exact hx (by simp only [hwJ x hxJ, ENNReal.ofReal_zero, zero_mul])
  have hpm : AEStronglyMeasurable (fun x => (p x : ℝ)) (volume.restrict J) :=
    (hpq.add hq.aestronglyMeasurable).congr (Eventually.of_forall fun x => by
      simp only [Pi.add_apply, sub_add_cancel])
  have hint : ∀ r : ℝ → ℕ, AEStronglyMeasurable (fun x => (r x : ℝ)) (volume.restrict J) →
      (∀ x, r x ≤ N) → Integrable (fun x => w x * (r x : ℝ)) (volume.restrict J) := by
    intro r hr hrN
    refine Integrable.mono' (integrable_const (Bw * N)) (hwc.aestronglyMeasurable.mul hr)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 x) (Nat.cast_nonneg _))]
    exact mul_le_mul ((Real.le_norm_self _).trans (hBw x)) (by exact_mod_cast hrN x)
      (Nat.cast_nonneg _) ((norm_nonneg _).trans (hBw x))
  have hlin : ∀ r : ℝ → ℕ, Integrable (fun x => w x * (r x : ℝ)) (volume.restrict J) →
      ∫⁻ x in J, ENNReal.ofReal (w x) * (r x : ℝ≥0∞) =
        ENNReal.ofReal (∫ x in J, w x * (r x : ℝ)) := by
    intro r hr
    rw [ofReal_integral_eq_lintegral_ofReal hr
      (Eventually.of_forall fun x => mul_nonneg (hw0 x) (Nat.cast_nonneg _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hw0 x), ENNReal.ofReal_natCast]
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hwcs
  have hwJi : ∫ x in J, w x = ∫ x, w x := setIntegral_eq_integral_of_forall_compl_eq_zero hwJ
  have hE : ∫⁻ x in J, ENNReal.ofReal (w x) * (e : ℝ≥0∞) = ENNReal.ofReal (e * ∫ x, w x) := by
    have h := hlin (fun _ => e) (hwi.integrableOn.mul_const (e : ℝ))
    rw [h, integral_mul_const, hwJi, mul_comm]
  have hP := hlin p (hint p hpm hpN)
  have hQ := hlin q (hint q hq.aestronglyMeasurable hqN)
  have hΔ : (∫ x in J, w x * (p x : ℝ)) - ∫ x in J, w x * (q x : ℝ) ≤ R₀ := by
    have h1 : ∫ x in J, (w x * (p x : ℝ) - w x * (q x : ℝ)) =
        ∫ x, w x * ((p x : ℝ) - q x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hwJ x hx, zero_mul, zero_mul, sub_zero]]
      simp only [mul_sub]
    rw [← integral_sub (hint p hpm hpN) (hint q hq.aestronglyMeasurable hqN), h1]
    exact htr
  have hX : ∀ G : ℝ → ℝ≥0∞, ∫⁻ x in J, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + G x + nX x) =
      (∫⁻ x in J, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + nX x)) +
        ∫⁻ x in J, ENNReal.ofReal (w x) * G x := by
    intro G
    have hm : Measurable fun x => ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + nX x) :=
      hwm.mul (measurable_const.add hnX)
    rw [← lintegral_add_left hm]
    refine lintegral_congr fun x => ?_
    ring
  have hA : ∫⁻ x in J, ENNReal.ofReal (w x) * nV x ≤
      (∫⁻ x in J, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + nX x)) +
        ENNReal.ofReal (e * ∫ x, w x) + ENNReal.ofReal (∫ x in J, w x * (p x : ℝ)) := by
    have hm : Measurable fun x => ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + e + nX x) :=
      hwm.mul (measurable_const.add hnX)
    rw [← hE, ← hX, ← hP, ← lintegral_add_left hm]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (s := J) hsch] with x hx
    by_cases hxI : x ∈ I
    · have h1 := ENat.toENNReal_le.2 (hx hxI)
      simp only [ENat.toENNReal_add, ENat.toENNReal_coe] at h1
      rw [← mul_add]
      exact mul_le_mul' le_rfl h1
    · simp only [hw_out x hxI, ENNReal.ofReal_zero, zero_mul, add_zero, le_refl]
  rw [hJL, hJL, hX, hQ]
  have he0 : 0 ≤ (e : ℝ) * ∫ x, w x := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hw0)
  have hp0 : 0 ≤ ∫ x in J, w x * (p x : ℝ) :=
    integral_nonneg fun x => mul_nonneg (hw0 x) (Nat.cast_nonneg _)
  have hq0 : 0 ≤ ∫ x in J, w x * (q x : ℝ) :=
    integral_nonneg fun x => mul_nonneg (hw0 x) (Nat.cast_nonneg _)
  calc (∫⁻ x in J, ENNReal.ofReal (w x) * nV x) + ENNReal.ofReal (-(e * (∫ x, w x) + R₀))
      ≤ ((∫⁻ x in J, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + nX x)) +
          ENNReal.ofReal (e * ∫ x, w x) + ENNReal.ofReal (∫ x in J, w x * (p x : ℝ))) +
          ENNReal.ofReal (-(e * (∫ x, w x) + R₀)) := add_le_add hA le_rfl
    _ = (∫⁻ x in J, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + nX x)) +
          (ENNReal.ofReal (e * ∫ x, w x) + ENNReal.ofReal (∫ x in J, w x * (p x : ℝ)) +
            ENNReal.ofReal (-(e * (∫ x, w x) + R₀))) := by ring
    _ ≤ (∫⁻ x in J, ENNReal.ofReal (w x) * ((nf : ℝ≥0∞) + nX x)) +
          (ENNReal.ofReal (∫ x in J, w x * (q x : ℝ)) +
            ENNReal.ofReal (e * (∫ x, w x) + R₀)) :=
        add_le_add le_rfl (ofReal_add_add_ofReal_neg_le he0 hp0 hq0 (by linarith))
    _ = _ := by ring

/-- **The inequality of one band, with an explicit remainder** (lines 1777–1845): (sch)
integrated against `w = bandWeight s d`, with `trace_final_of_input` for
`∫ w (n_+(D + Q + J′ + S′) − n_+(D))` (`elim_sch_uniform`, `elim_traceInput_uniform`;
`Sq = sqSupE`, `b = bSupE`, finite; `bandWeight_iteratedDeriv_le` gives `W₀`), for every
`R ≥ |exc| ∫ w + R_tr`, where `R_tr` is the right side of `trace_final`. -/
theorem RealFormData.band_le_rem : ∃ K W₀ : ℝ, 0 < K ∧ 0 < W₀ ∧ ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ,
    0 < C₁' ∧ 0 < c₁' ∧ ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      D.sqSupE ≠ ⊤ → D.bSupE P Cb ≠ ⊤ → ∀ s : ℝ, 0 ≤ s → s * D.d ≤ 1 → ∀ R : ℝ,
      (D.exc P).card * (∫ x, bandWeight s D.d x) +
          ∑ i, bandWeight s D.d (D.zm i) * (D.Jp P (D.zm i) i i).re +
          ∑ i, ∑ j ∈ Finset.Ioi i,
            divDiff (fun x : ℝ => bandWeight s D.d x * (D.Q x i j * D.Q x j i).re) (D.zm i)
              (D.zm j) +
          K * D.T * W₀ * ∑ i, D.colSup P i ^ 2 +
          K * W₀ * (D.d ^ 5)⁻¹ * (D.sqSupE.toReal + (D.bSupE P Cb).toReal ^ (3 / 2 : ℝ)) ≤ R →
      (∫⁻ x, ENNReal.ofReal (bandWeight s D.d x) * negCount D.V (Real.exp x)) +
          ENNReal.ofReal (-R) ≤
        (∫⁻ x, ENNReal.ofReal (bandWeight s D.d x) *
          ((D.nFast : ℝ≥0∞) + (posIdx (markDiag D.zm x) : ℝ≥0∞) +
            negCount D.Xκ (Real.exp x))) + ENNReal.ofReal R := by
  obtain ⟨C₀, K₀, hC₀, hK₀, hTI⟩ := elim_traceInput_uniform
  obtain ⟨K, hK, hTF⟩ := trace_final_of_input.{0} hC₀ hK₀
  obtain ⟨W₀, hW₀, hWb⟩ := bandWeight_iteratedDeriv_le
  refine ⟨K, W₀, hK, hW₀, fun Cu Cψ => ?_⟩
  obtain ⟨C₁a, c₁a, hC₁a, hc₁a, hS⟩ := elim_sch_uniform Cu Cψ
  obtain ⟨C₁b, c₁b, hC₁b, hc₁b, hT⟩ := hTI Cu Cψ
  refine ⟨max C₁a C₁b, min c₁a c₁b, lt_max_of_lt_left hC₁a, lt_min hc₁a hc₁b,
    fun C₁ c₁ ε' hC₁ hc₁ hc₁' hε' hεc => ?_⟩
  obtain ⟨g₀a, Kca, Csa, hg₀a, hCsa, hS'⟩ := hS C₁ c₁ ε' (le_of_max_le_left hC₁) hc₁
    (hc₁'.trans (min_le_left _ _)) hε' hεc
  obtain ⟨g₀b, Kcb, Csb, Cb, hg₀b, hCsb, hCb, hT'⟩ := hT C₁ c₁ ε' (le_of_max_le_right hC₁) hc₁
    (hc₁'.trans (min_le_right _ _)) hε' hεc
  refine ⟨min g₀a g₀b, max Kca Kcb, max Csa Csb, Cb, lt_min hg₀a hg₀b,
    lt_max_of_lt_left hCsa, hCb, fun P hPC hPc hPε N D hD hcut hsm hsq hbt s hs hsd R hR => ?_⟩
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hsma : D.Small g₀a Kca Csa :=
    hsm.mono hd hd1 (min_le_left _ _) (le_max_left _ _) hCsa (le_max_left _ _)
  have hsmb : D.Small g₀b Kcb Csb :=
    hsm.mono hd hd1 (min_le_right _ _) (le_max_right _ _) hCsb (le_max_right _ _)
  have hSq : ∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ D.sqSupE.toReal := fun z hz =>
    (ENNReal.ofReal_le_iff_le_toReal hsq).1
      (le_iSup₂ (f := fun z (_ : z ∈ upperRect D.d) => ENNReal.ofReal (schattenPow 3 (D.Q z)))
        z hz)
  have hb : ∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
      Cb * (schattenNorm (3 / 2) (D.gramB P z) +
        schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ (D.bSupE P Cb).toReal :=
    fun z hz => (ENNReal.ofReal_le_iff_le_toReal hbt).1
      (le_iSup₂ (f := fun z (_ : z ∈ upperRect D.d) => ENNReal.ofReal
        (z.im * schattenNorm (3 / 2) (D.Jp P z) + Cb * (schattenNorm (3 / 2) (D.gramB P z) +
          schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))))) z hz)
  obtain ⟨m, xk, Pl, f, v, gout, g₀', hin⟩ :=
    hT' P hPC hPc hPε N D _ _ hD hcut hsmb hSq hb
  have hws := support_bandWeight s hd
  have hw0 := bandWeight_nonneg s D.d
  have htr := hTF L2C (Fin m) N D.zm D.d D.T W₀ D.sqSupE.toReal (D.bSupE P Cb).toReal
    (D.colSup P) (bandWeight s D.d) D.Q (D.Jp P) (D.extS P) Pl f v xk gout g₀' hd hd1 hD.T_ge
    (contDiff_bandWeight s D.d 7) hws hw0 (hWb s D.d hs hd hsd) hin
  have hsch := hS' P hPC hPc hPε N D hD hcut hsma
  have hnX : Measurable fun x : ℝ => (negCount D.Xκ (Real.exp x) : ℝ≥0∞) := by
    have hanti : Antitone fun x : ℝ => (negCount D.Xκ (Real.exp x) : ℝ≥0∞) := fun a b hab =>
      ENat.toENNReal_le.2 (negCount_anti _ (Real.exp_pos a).le (Real.exp_le_exp.2 hab))
    exact hanti.measurable
  have hpq := (hin.indexHyp hd hd1 hC₀).aestronglyMeasurable_posIdx_sub
  have htr' : ∫ x, bandWeight s D.d x * ((posIdx (markDiag D.zm x +
      (D.Q x + D.Jp P x + D.extS P x)) : ℝ) - posIdx (markDiag D.zm x)) ≤
      R - (D.exc P).card * ∫ x, bandWeight s D.d x := by linarith
  have key := lintegral_band_le (N := N) hd (contDiff_bandWeight s D.d 0).continuous hw0 hws hnX
    (p := fun x => posIdx (markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)))
    (q := fun x => posIdx (markDiag D.zm x)) (fun x => posIdx_le _) (fun x => posIdx_le _)
    (measurable_posIdx_markDiag D.zm) hpq D.nFast (D.exc P).card hsch htr'
  have hR' : ((D.exc P).card : ℝ) * (∫ x, bandWeight s D.d x) +
      (R - (D.exc P).card * ∫ x, bandWeight s D.d x) = R := by ring
  rw [hR'] at key
  exact key

/-- **The inequality of one band** (lines 1777–1845): (sch) integrated against the weight
`w = bandWeight s d`, with `trace_final_of_input` for `∫ w (n_+(D + Q + J′ + S′) − n_+(D))`
(`elim_sch_uniform`, `elim_traceInput_uniform`; `Sq = sqSupE`, `b = bSupE`, finite;
`bandWeight_iteratedDeriv_le` gives `W₀`). In `[0, ∞]`, with the signed remainder on both
sides. -/
theorem RealFormData.band_le : ∃ K W₀ : ℝ, 0 < K ∧ 0 < W₀ ∧ ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ,
    0 < C₁' ∧ 0 < c₁' ∧ ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      D.sqSupE ≠ ⊤ → D.bSupE P Cb ≠ ⊤ → ∀ s : ℝ, 0 ≤ s → s * D.d ≤ 1 →
      (∫⁻ x, ENNReal.ofReal (bandWeight s D.d x) * negCount D.V (Real.exp x)) +
          ENNReal.ofReal (-D.traceRem P (bandWeight s D.d) K W₀ Cb) ≤
        (∫⁻ x, ENNReal.ofReal (bandWeight s D.d x) *
          ((D.nFast : ℝ≥0∞) + (posIdx (markDiag D.zm x) : ℝ≥0∞) +
            negCount D.Xκ (Real.exp x))) +
          ENNReal.ofReal (D.traceRem P (bandWeight s D.d) K W₀ Cb) := by
  obtain ⟨K, W₀, hK, hW₀, h⟩ := RealFormData.band_le_rem
  refine ⟨K, W₀, hK, hW₀, fun Cu Cψ => ?_⟩
  obtain ⟨C₁', c₁', hC₁', hc₁', h⟩ := h Cu Cψ
  refine ⟨C₁', c₁', hC₁', hc₁', fun C₁ c₁ ε' hC₁ hc₁ hc₁' hε' hεc => ?_⟩
  obtain ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, h⟩ := h C₁ c₁ ε' hC₁ hc₁ hc₁' hε' hεc
  exact ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, fun P hP₁ hP₂ hP₃ N D hD hcut hsm hSq hb s hs hsd =>
    h P hP₁ hP₂ hP₃ N D hD hcut hsm hSq hb s hs hsd _ le_rfl⟩

/-- `RealFormData.band_le` without the finiteness hypotheses: for smaller thresholds `Sq` and
`b` are finite (`sqSupE_ne_top`, `bSupE_ne_top`, with `‖Q‖, ‖J₀‖ ≤ d/Cs` from `Small`). -/
theorem RealFormData.band_le_small : ∃ K W₀ : ℝ, 0 < K ∧ 0 < W₀ ∧ ∀ Cu Cψ : ℝ,
    ∃ C₁' c₁' : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      ∀ s : ℝ, 0 ≤ s → s * D.d ≤ 1 →
      (∫⁻ x, ENNReal.ofReal (bandWeight s D.d x) * negCount D.V (Real.exp x)) +
          ENNReal.ofReal (-D.traceRem P (bandWeight s D.d) K W₀ Cb) ≤
        (∫⁻ x, ENNReal.ofReal (bandWeight s D.d x) *
          ((D.nFast : ℝ≥0∞) + (posIdx (markDiag D.zm x) : ℝ≥0∞) +
            negCount D.Xκ (Real.exp x))) +
          ENNReal.ofReal (D.traceRem P (bandWeight s D.d) K W₀ Cb) := by
  obtain ⟨K, W₀, hK, hW₀, hB⟩ := RealFormData.band_le
  refine ⟨K, W₀, hK, hW₀, fun Cu Cψ => ?_⟩
  obtain ⟨C₁', c₁', hC₁', hc₁', hB1⟩ := hB Cu Cψ
  obtain ⟨g₁, K₁, hg₁, hfin⟩ := RealFormData.bSupE_ne_top Cu Cψ
  refine ⟨C₁', c₁', hC₁', hc₁', fun C₁ c₁ ε' hC₁ hc₁ hc₁' hε' hεc => ?_⟩
  obtain ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, hB2⟩ := hB1 C₁ c₁ ε' hC₁ hc₁ hc₁' hε' hεc
  refine ⟨min g₀ g₁, max (max Kc K₁) 0, Cs, Cb, lt_min hg₀ hg₁, hCs, hCb,
    fun P hPC hPc hPε N D hD hcut hsm s hs hsd => ?_⟩
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hK₁ : K₁ ≤ D.K := by
    have hl : 0 ≤ Real.log (1 / D.d) := Real.log_nonneg (one_le_one_div hd hd1)
    calc K₁ ≤ max (max Kc K₁) 0 := (le_max_right _ _).trans (le_max_left _ _)
      _ ≤ max (max Kc K₁) 0 * (1 + Real.log (1 / D.d)) :=
          le_mul_of_one_le_right (le_max_right _ _) (by linarith)
      _ ≤ D.K := hsm.K_ge
  exact hB2 P hPC hPc hPε N D hD hcut
    (hsm.mono hd hd1 (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _)) hCs le_rfl)
    (RealFormData.sqSupE_ne_top hsm.Q_le)
    (hfin N D P hD hcut (hsm.g_le.trans (min_le_right _ _)) hK₁ _ hsm.J₀_le Cb hCb) s hs hsd

/-! ### Bridges to the terms of a configuration -/

/-- A linear automorphism of the functions on the plane which preserves test functions and
carries the form `q_V + u²‖·‖²` to `q_{V'} + u'²‖·‖²` carries the negative subspaces of the
first to negative subspaces of the second: `N_V(u) ≤ N_{V'}(u')`. -/
theorem negCount_le_of_linearEquiv (e : (Plane → ℝ) ≃ₗ[ℝ] (Plane → ℝ))
    (he : ∀ f ∈ LTFixedRank.testFunctions, e f ∈ LTFixedRank.testFunctions)
    {V V' : Plane → ℝ} {u u' : ℝ}
    (hE : ∀ f, LTFixedRank.energy V' (e f) + u' ^ 2 * LTFixedRank.massSq (e f) =
      LTFixedRank.energy V f + u ^ 2 * LTFixedRank.massSq f) :
    negCount V u ≤ negCount V' u' := by
  unfold negCount
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hfin => iSup_le fun hneg => ?_
  have hG : F.map e.toLinearMap ≤ LTFixedRank.testFunctions := by
    rintro _ ⟨f, hf, rfl⟩
    exact he f (hF hf)
  have := hfin
  have hGfin : FiniteDimensional ℝ (F.map e.toLinearMap) := inferInstance
  have hGrank : Module.finrank ℝ (F.map e.toLinearMap) = Module.finrank ℝ F :=
    (Submodule.equivMapOfInjective _ e.injective F).finrank_eq.symm
  refine le_iSup_of_le (F.map e.toLinearMap) (le_iSup_of_le hG (le_iSup_of_le hGfin
    (le_iSup_of_le ?_ (by rw [hGrank]))))
  rintro _ ⟨f, hf, rfl⟩ hf0
  have hf0' : f ≠ 0 := by
    rintro rfl
    exact hf0 (map_zero _)
  simp only [LinearEquiv.coe_coe]
  rw [hE f]
  exact hneg f hf hf0'

/-- **Band scaling of the counting function** (line 1201): `N_{κ^{-2}V(·/κ)}(u) = N_V(κu)` for
`κ > 0`, by the dilation `f ↦ f(κ·)` of test functions. -/
theorem negCount_bandScale {κ : ℝ} (hκ : 0 < κ) (V : Plane → ℝ) (u : ℝ) :
    negCount (Config.bandScale κ V) u = negCount V (κ * u) := by
  have hs : 0 < κ⁻¹ := inv_pos.2 hκ
  have hV : Config.bandScale κ V = LTFixedRank.dilate κ⁻¹ V := by
    funext y
    simp only [Config.bandScale, LTFixedRank.dilate, inv_pow]
  have key : ∀ f : Plane → ℝ,
      LTFixedRank.energy (Config.bandScale κ V) (fun y => f (κ⁻¹ • y)) +
        u ^ 2 * LTFixedRank.massSq (fun y => f (κ⁻¹ • y)) =
      LTFixedRank.energy V f + (κ * u) ^ 2 * LTFixedRank.massSq f := by
    intro f
    rw [hV, LTFixedRank.energy_dilate hs, LTFixedRank.massSq_dilate hs, inv_pow, inv_inv]
    ring
  refine le_antisymm ?_ ?_
  · refine negCount_le_of_linearEquiv (LTFixedRank.dilateEquiv hκ.ne')
      (fun f hf => LTFixedRank.comp_smul_mem hκ.ne' hf) fun f => ?_
    have h := key fun y => f (κ • y)
    have hf : (fun y => f (κ • κ⁻¹ • y)) = f := by
      funext y
      rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    rw [hf] at h
    exact h.symm
  · exact negCount_le_of_linearEquiv (LTFixedRank.dilateEquiv (inv_ne_zero hκ.ne'))
      (fun f hf => LTFixedRank.comp_smul_mem (inv_ne_zero hκ.ne') hf) key

/-- **Monotonicity of the counting function in the potential**: `V ≤ V'` gives
`N_V(u) ≤ N_{V'}(u)` for locally integrable potentials. -/
theorem negCount_mono_pot {V V' : Plane → ℝ} (hV : LocallyIntegrable V)
    (hV' : LocallyIntegrable V') (hle : ∀ y, V y ≤ V' y) (u : ℝ) :
    negCount V u ≤ negCount V' u := by
  unfold negCount
  refine iSup_mono fun F => iSup_mono fun hF => iSup_mono fun hfin => ?_
  refine iSup_le fun h => le_iSup_of_le (fun f hf hf0 => ?_) le_rfl
  obtain ⟨hfd, hfs⟩ := hF hf
  have hc : Continuous fun y => f y ^ 2 := hfd.continuous.pow 2
  have hs : HasCompactSupport fun y => f y ^ 2 :=
    hfs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hi : Integrable fun y => V y * f y ^ 2 := by
    simpa only [smul_eq_mul] using hV.integrable_smul_right_of_hasCompactSupport hc hs
  have hi' : Integrable fun y => V' y * f y ^ 2 := by
    simpa only [smul_eq_mul] using hV'.integrable_smul_right_of_hasCompactSupport hc hs
  have hmono : ∫ y, V y * f y ^ 2 ≤ ∫ y, V' y * f y ^ 2 :=
    integral_mono hi hi' fun y => mul_le_mul_of_nonneg_right (hle y) (sq_nonneg _)
  have h1 := h f hf hf0
  simp only [LTFixedRank.energy] at h1 ⊢
  linarith

/-- The positive index of `D(x) = diag(z_i − x)` is the number of marks above `x`. -/
theorem posIdx_markDiag {N : ℕ} (zm : Fin N → ℝ) (x : ℝ) :
    posIdx (markDiag zm x) = (Finset.univ.filter fun i => x < zm i).card :=
  posIdx_markDiag_eq_card zm x

/-- **The count of a band** (lines 1849–1852): off the marks, `nFast + n_+(D(x))` is the number
`bandCount` of fast sites and of active sites with `x ≤ z_i`. -/
theorem Config.bandCount_eq {ι : Type} [Fintype ι] (cfg : Config ι) {g c₀ CZ β M : ℝ}
    (κc : BandConsts) (n : ℤ) (hpl : ∀ i, 0 < cfg.pl g i) {x : ℝ}
    (hx : ∀ i, x ≠ Real.log (cfg.pl g i / bandMom g n)) :
    (cfg.bandData g c₀ CZ β M κc n).nFast +
        posIdx (markDiag (cfg.bandData g c₀ CZ β M κc n).zm x) =
      bandCount (cfg.pl g) g n x := by
  classical
  set S := cfg.bandSites g c₀ CZ β n with hS
  set m : ι → ℝ := fun i => Real.log (cfg.pl g i / bandMom g n) with hm
  rw [posIdx_markDiag]
  have h1 : (Finset.univ.filter fun k => x < (cfg.bandData g c₀ CZ β M κc n).zm k).card =
      ((cfg.active g (bandMom g n)).filter fun i => x < m i).card := by
    refine Finset.card_bij (fun k _ => S.site k) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.2 ⟨(S.enum k).2, (Finset.mem_filter.1 hk).2⟩
    · intro k₁ _ k₂ _ h
      exact S.enum.injective (Subtype.ext h)
    · intro i hi
      obtain ⟨hia, hix⟩ := Finset.mem_filter.1 hi
      refine ⟨S.enum.symm ⟨i, hia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · show x < Real.log (cfg.pl g (S.enum (S.enum.symm ⟨i, hia⟩)).1 / bandMom g n)
        rw [Equiv.apply_symm_apply]
        exact hix
      · show (S.enum (S.enum.symm ⟨i, hia⟩)).1 = i
        rw [Equiv.apply_symm_apply]
  have h2 : cfg.fast g (bandMom g n) =
      Finset.univ.filter fun i => 2 * Scales.d₀' g < m i := by
    ext i
    rw [Config.fast, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have h3 : (cfg.active g (bandMom g n)).filter (fun i => x < m i) =
      Finset.univ.filter fun i => |m i| ≤ 2 * Scales.d₀' g ∧ x ≤ m i := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Config.active, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    show |m i| ≤ 2 * Scales.d₀' g ∧ x < m i ↔ |m i| ≤ 2 * Scales.d₀' g ∧ x ≤ m i
    constructor
    · rintro ⟨ha, hx'⟩
      exact ⟨ha, hx'.le⟩
    · rintro ⟨ha, hx'⟩
      exact ⟨ha, lt_of_le_of_ne hx' (hx i)⟩
  have hdisj : Disjoint (Finset.univ.filter fun i => 2 * Scales.d₀' g < m i)
      (Finset.univ.filter fun i => |m i| ≤ 2 * Scales.d₀' g ∧ x ≤ m i) := by
    refine Finset.disjoint_filter.2 fun i _ ha hb => ?_
    linarith [(abs_le.1 hb.1).2]
  show (cfg.fast g (bandMom g n)).card + _ = _
  rw [h1, h2, h3, bandCount, Finset.filter_or, Finset.card_union_of_disjoint hdisj]

/-- **The count of a band, compact case** (lines 1712, 1849–1852): off the marks,
`nFast + n_+(D(x))` is the number `bandCount` of fast sites and of active sites with
`x ≤ z_i`. -/
theorem CompactConfig.bandCount_eq {ι : Type} [Fintype ι] (cc : CompactConfig ι) {g M : ℝ}
    (κc : BandConsts) (n : ℤ) {x : ℝ} (hx : ∀ i, x ≠ Real.log (cc.t i / bandMom g n)) :
    (cc.bandData g M κc n).nFast + posIdx (markDiag (cc.bandData g M κc n).zm x) =
      bandCount cc.t g n x := by
  classical
  set S := cc.bandSites g n with hS
  set m : ι → ℝ := fun i => Real.log (cc.t i / bandMom g n) with hm
  rw [posIdx_markDiag]
  have h1 : (Finset.univ.filter fun k => x < (cc.bandData g M κc n).zm k).card =
      ((cc.active g (bandMom g n)).filter fun i => x < m i).card := by
    refine Finset.card_bij (fun k _ => S.site k) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.2 ⟨(S.enum k).2, (Finset.mem_filter.1 hk).2⟩
    · intro k₁ _ k₂ _ h
      exact S.enum.injective (Subtype.ext h)
    · intro i hi
      obtain ⟨hia, hix⟩ := Finset.mem_filter.1 hi
      refine ⟨S.enum.symm ⟨i, hia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · show x < Real.log (cc.t (S.enum (S.enum.symm ⟨i, hia⟩)).1 / bandMom g n)
        rw [Equiv.apply_symm_apply]
        exact hix
      · show (S.enum (S.enum.symm ⟨i, hia⟩)).1 = i
        rw [Equiv.apply_symm_apply]
  have h2 : cc.fast g (bandMom g n) =
      Finset.univ.filter fun i => 2 * Scales.d₀' g < m i := by
    ext i
    simp only [CompactConfig.fast, Finset.mem_filter, Finset.mem_univ, true_and, hm]
  have h3 : (cc.active g (bandMom g n)).filter (fun i => x < m i) =
      Finset.univ.filter fun i => |m i| ≤ 2 * Scales.d₀' g ∧ x ≤ m i := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, CompactConfig.active, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    show |m i| ≤ 2 * Scales.d₀' g ∧ x < m i ↔ |m i| ≤ 2 * Scales.d₀' g ∧ x ≤ m i
    constructor
    · rintro ⟨ha, hx'⟩
      exact ⟨ha, hx'.le⟩
    · rintro ⟨ha, hx'⟩
      exact ⟨ha, lt_of_le_of_ne hx' (hx i)⟩
  have hdisj : Disjoint (Finset.univ.filter fun i => 2 * Scales.d₀' g < m i)
      (Finset.univ.filter fun i => |m i| ≤ 2 * Scales.d₀' g ∧ x ≤ m i) := by
    refine Finset.disjoint_filter.2 fun i _ ha hb => ?_
    linarith [(abs_le.1 hb.1).2]
  show (cc.fast g (bandMom g n)).card + _ = _
  rw [h1, h2, h3, bandCount, Finset.filter_or, Finset.card_union_of_disjoint hdisj]

/-! ### The bands of a configuration -/

/-- Without active sites the trace remainder vanishes: no marks, no columns, and the Schatten
quantities of `0 × 0` matrices are zero. -/
theorem RealFormData.traceRem_of_eq_zero {N : ℕ} (D : RealFormData N) (P : ElimChoice)
    (hN : N = 0) (w : ℝ → ℝ) (K W Cb : ℝ) : D.traceRem P w K W Cb = 0 := by
  subst hN
  have h1 : D.sqSupE = 0 := by
    simp [RealFormData.sqSupE, schattenPow]
  have h2 : D.bSupE P Cb = 0 := by
    simp [RealFormData.bSupE, schattenNorm, schattenPow]
  have h3 : D.exc P = ∅ := Finset.eq_empty_of_isEmpty _
  simp [RealFormData.traceRem, h1, h2, h3]

/-- A band is active as soon as one of its marks lies in `[−2d, 2d]`: if
`|log(p/e^{dn})| ≤ 2d` then `⌈(log p − 2d)/d⌉ ≤ n ≤ ⌊(log p + 2d)/d⌋`. -/
theorem mem_Icc_of_abs_log_le {p d : ℝ} (hp : 0 < p) (hd : 0 < d) {n : ℤ}
    (h : |Real.log (p / Real.exp (d * n))| ≤ 2 * d) :
    n ∈ Finset.Icc ⌈(Real.log p - 2 * d) / d⌉ ⌊(Real.log p + 2 * d) / d⌋ := by
  rw [Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
  · rw [div_le_iff₀ hd]
    linarith [mul_comm d (n : ℝ)]
  · rw [le_div_iff₀ hd]
    linarith [mul_comm d (n : ℝ)]

/-- The remainder vanishes on the bands without active sites (no columns, no marks). -/
theorem Config.bandRem_eq_zero {ι : Type} [Fintype ι] (cfg : Config ι) {g c₀ CZ β M : ℝ}
    (hg : 0 < g) (hpl : ∀ i, 0 < cfg.pl g i) (κc : BandConsts) (P : ℤ → ElimChoice)
    (K W Cb : ℝ) {n : ℤ} (hn : n ∉ cfg.activeBands g) :
    cfg.bandRem g c₀ CZ β M κc P K W Cb n = 0 := by
  classical
  have hN : (cfg.bandSites g c₀ CZ β n).nAct = 0 := by
    rw [BandSites.nAct, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    change i ∈ cfg.active g (bandMom g n) at hi
    rw [Config.active, Finset.mem_filter] at hi
    have hia : |Real.log (cfg.pl g i / bandMom g n)| ≤ 2 * Scales.d₀' g := hi.2
    exact hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      mem_Icc_of_abs_log_le (hpl i) (Scales.d₀'_pos hg) hia⟩)
  exact RealFormData.traceRem_of_eq_zero _ _ hN _ _ _ _

/-- **The inequality of one band for a configuration** (lines 1531–1601, 1777–1845):
`Config.bandData_hyp`, `Config.bandData_small` (thresholds of `RealFormData.band_le`),
`RealFormData.band_le` with `s = r(g)` (`r d ≤ 1` for `g` small), finiteness of `sqSupE` and
`bSupE` (the band matrices are bounded on the closed band, `bandData_analytic`), and the bridges
`negCount_bandScale`, `negCount_mono_pot`, `Config.bandExt_Xκ_le`, `Config.bandCount_eq`;
`capCount ⊤ = negCount`. -/
theorem Config.band_le : ConfigBandStatement := by
  intro c hc
  obtain ⟨CI₀, hCI₀, hH⟩ := Config.bandData_hyp c hc
  refine ⟨CI₀, hCI₀, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hH1⟩ := hH β hβ
  refine ⟨min ν₁ (1 / 2), lt_min hν₁ one_half_pos, fun ν hν hνle => ?_⟩
  obtain ⟨CZ₀, hCZ₀, hH2⟩ := hH1 ν hν (hνle.trans (min_le_left _ _))
  refine ⟨CZ₀, hCZ₀, fun CZ hCZ κc hρ hρ1 hcξ hCξ hCI Cψ hCψ => ?_⟩
  have hCZ0 : 0 ≤ CZ := hCZ₀.trans hCZ
  obtain ⟨CJ, cJ, M₁, Cu, hCJ, hcJ, hCu, hH3⟩ := hH2 CZ hCZ κc hρ hρ1 hcξ hCξ hCI
  obtain ⟨K, W₀, hK, hW₀, hB⟩ := RealFormData.band_le_small
  obtain ⟨C₁, c₁, hC₁, hc₁, hB1⟩ := hB Cu Cψ
  obtain ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, hB2⟩ :=
    hB1 C₁ c₁ (c₁ / 4) le_rfl hc₁ le_rfl (by positivity) (by linarith)
  obtain ⟨M₀, hM₀⟩ := Config.bandData_small c β hc hβ ν CZ hν (hνle.trans (min_le_right _ _))
    hCZ0 { κc with CJ := CJ, cJ := cJ } hρ hρ1 hcξ hCξ hcJ
  refine ⟨CJ, cJ, max M₁ M₀, Cu, C₁, c₁, c₁ / 4, K, W₀, Cb, hCJ, hcJ, hCu, hC₁, hc₁,
    by positivity, by linarith, hK.le, hW₀.le, hCb, fun M c₀ hM hc₀ => ?_⟩
  filter_upwards [hH3 c₀ M hc₀ (le_of_max_le_left hM),
    hM₀ M (le_of_max_le_right hM) c₀ hc₀ g₀ Kc Cs hg₀ hCs,
    Config.eventually_X_aux c₀ CZ hc₀ hCZ0, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with g hHg hSg hXg hg
  intro ι _ cfg hb hh hsv
  refine ⟨hHg ι cfg hb hh hsv, fun P hP n => ?_⟩
  obtain ⟨hPC, hPc, hPε, hcut⟩ := hP n
  set D := cfg.bandData g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } n with hDdef
  have hD : D.Hyp Cu := hHg ι cfg hb hh hsv n
  have hsd : r g * Scales.d₀' g ≤ 1 := by
    have h1 : Scales.d₀' g ≤ 1 := hD.d_le
    have h2 := mul_le_mul_of_nonneg_left h1 hg.1.le
    show 2 * g * Scales.d₀' g ≤ 1
    linarith [hg.2]
  have key := hB2 (P n) hPC hPc hPε _ D hD hcut (hSg ι cfg hb hh hsv n) (r g)
    (LTFixedRank.Exps.r_pos hg.1).le hsd
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hL : ∀ x : ℝ, (capCount ⊤ cfg.V (bandMom g n * Real.exp x) : ℝ≥0∞) =
      negCount D.V (Real.exp x) := by
    intro x
    rw [capCount, min_eq_right le_top]
    exact congrArg _ (negCount_bandScale hκ cfg.V (Real.exp x)).symm
  obtain ⟨-, -, hXpot, ⟨MX, hMX⟩, -⟩ := hXg ι cfg c β ν hb hh
  have hXs : LocallyIntegrable (Config.bandScale (bandMom g n) (cfg.X g c₀ CZ)) := by
    have hm : Measurable (Config.bandScale (bandMom g n) (cfg.X g c₀ CZ)) := by
      show Measurable fun y => ((bandMom g n) ^ 2)⁻¹ * cfg.X g c₀ CZ ((bandMom g n)⁻¹ • y)
      exact measurable_const.mul (hXpot.measurable.comp (continuous_const_smul _).measurable)
    refine locallyIntegrable_of_abs_le hm (M := ((bandMom g n) ^ 2)⁻¹ * MX) fun y => ?_
    have h0 := hXpot.nonneg ((bandMom g n)⁻¹ • y)
    show |((bandMom g n) ^ 2)⁻¹ * cfg.X g c₀ CZ ((bandMom g n)⁻¹ • y)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
    exact mul_le_mul_of_nonneg_left (hMX (mem_range_self _)) (by positivity)
  have hXD : LocallyIntegrable D.Xκ := by
    obtain ⟨MD, hMD⟩ := hD.bddAbove_Xκ
    exact locallyIntegrable_of_abs_le hD.measurable_Xκ fun y => by
      rw [abs_of_nonneg (hD.Xκ_nonneg y)]
      exact hMD (mem_range_self y)
  have hXle : ∀ y, D.Xκ y ≤ Config.bandScale (bandMom g n) (cfg.X g c₀ CZ) y := fun y =>
    Config.bandExt_Xκ_le cfg (g := g) (c₀ := c₀) hCZ0 n y
  have hNX : ∀ x : ℝ, (negCount D.Xκ (Real.exp x) : ℝ≥0∞) ≤
      capCount ⊤ (cfg.X g c₀ CZ) (bandMom g n * Real.exp x) := by
    intro x
    rw [capCount, min_eq_right le_top, ← negCount_bandScale hκ]
    exact ENat.toENNReal_le.2 (negCount_mono_pot hXD hXs hXle _)
  have hpl : ∀ i, 0 < cfg.pl g i := Config.pl_pos hg.1 hb hh
  have hmarks : ∀ᵐ x : ℝ, ∀ i, x ≠ Real.log (cfg.pl g i / bandMom g n) := by
    have hcount := (Set.finite_range fun i => Real.log (cfg.pl g i / bandMom g n)).countable
    filter_upwards [hcount.ae_notMem volume] with x hx i hxi
    exact hx ⟨i, hxi.symm⟩
  refine (add_le_add (le_of_eq (lintegral_congr fun x =>
    congrArg (ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) * ·) (hL x))) le_rfl).trans
    (key.trans (add_le_add (lintegral_mono_ae ?_) le_rfl))
  filter_upwards [hmarks] with x hx
  refine mul_le_mul' le_rfl ?_
  have hcnt := Config.bandCount_eq cfg (c₀ := c₀) (CZ := CZ) (β := β) (M := M)
    { κc with CJ := CJ, cJ := cJ } n hpl hx
  rw [← hcnt, Nat.cast_add]
  exact add_le_add le_rfl (hNX x)

/-- **The summation over the bands** (lines 1847–1885). The diagonal of `J′ = J₀ + 8π diag(A′) +
S₀` at the marks: `−2πF_ii ≤ −2πc λ e_i ℓ + 2πCλ b_i` (`FDiagStatement`; the gain, summed by
`gain`, `gain_witness`, gives `c′rG_s` and absorbs `λ ℓ Σ e_i` from (fastF)), `Ce^{−cK}𝒰ᵀ𝒰`
(`CubesStatement`), `CNᵀN + (C/d)PᵀP` at the marks (`OffsumStatement`), `C_I diag(I_i)`
(`InnerSumStatement`, `C_I β²` small; its `𝔖_{3/2}` norm by `InnerPointStatement`),
`diag(A′)` (`elim_col`), `S₀` (the middle operator, `S₀TraceStatement`, with `elim_col` and
(oneside_full)); `|exc| ∫ w` by (exc); `K T W Σ B_i²` by `elim_colSup_sq_le` and (oneside);
`Sq` and `b` by (fastF), (cubes), (offsum), `‖L‖³_{𝔖₃} ≤ ‖L‖ ‖L‖²_{HS}` and (oneside_full);
the divided differences: pairs with `s ≤ d` by `pairSaving_perturbed_min` and
`hasSum_divDiff_band` (`CouplingStatement`), `d < s ≤ 4d` by the same with the coupling of
pairs, `s > 4d` by `F(s) ≤ Ce^{−2s}` and (offsum). -/
theorem bandRemSum_of_inputs (hF : FastFStatement) (hFd : FDiagStatement) (hU : CubesStatement)
    (hoff : OffsumStatement) (hQ : CouplingStatement) (hS₀ : S₀TraceStatement)
    (hin : InnerSumStatement) (hip : InnerPointStatement) (hexc : ExcStatement)
    (hos : OnesideStatement) (hosf : OnesideFullStatement) : BandRemSumStatement :=
  AssemblyConfig.bandRemSum hF hFd hU hoff hQ hS₀ hin hip hexc hos hosf

/-! ### Summation over the bands -/

/-- **Lemma `spectral` in band form from the inequality of one band and the summation**
(lines 1777–1885). Constants: `ρ, C_ξ` from `SiteVecUniformStatement`; `C_I = C_{I,0}(c)(1 +
C_ξ)²` from `ConfigBandStatement`; `β₀ ≤ 1` from `BandRemSumStatement` for `c, C_I`; then
`c_ξ, ν₀` (minimum of the three); `C_Z₀`; `Cψ` from `elim_exists_cutoffs`; the band constants;
`M₀` (maximum with `M₁`); `c₀s`; `c′, C`. For `g` small and a configuration, the site vectors
exist, the choices `P n` exist by `elim_exists_cutoffs` (with `RealFormData.Hyp` of each band),
and `tsum_add_le_of_band` with `a_n = rκ_n^r`, `A = activeBands` (`Config.bandRem_eq_zero`,
`p_i > 0` by `Config.Basic`), `G = c′rG_s` gives `BandSumStatement`. -/
theorem bandSum_of_steps (hband : ConfigBandStatement) (hrem : BandRemSumStatement)
    (hsv : SiteVecUniformStatement) : BandSumStatement := by
  obtain ⟨ρ, Cξ, hρ, hρ1, hCξ, hsv⟩ := hsv
  obtain ⟨Cψ, hCψ, hcut⟩ := elim_exists_cutoffs
  intro c hc
  obtain ⟨CI₀, hCI₀, hb1⟩ := hband c hc
  obtain ⟨β₀, hβ₀, hr1⟩ := hrem c hc (CI₀ * (1 + Cξ) ^ 2) (by positivity)
  refine ⟨min β₀ 1, lt_min hβ₀ one_pos, fun β hβ hββ => ?_⟩
  obtain ⟨cξ, νs, hcξ, hνs, hsv1⟩ := hsv β hβ (hββ.trans (min_le_right _ _))
  obtain ⟨νb, hνb, hb2⟩ := hb1 β hβ
  obtain ⟨νr, hνr, hr2⟩ := hr1 β hβ (hββ.trans (min_le_left _ _))
  refine ⟨min νs (min νb νr), lt_min hνs (lt_min hνb hνr), fun ν hν hνν => ?_⟩
  obtain ⟨CZ₀, hCZ₀, hb3⟩ := hb2 ν hν (hνν.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨CZ₀, fun CZ hCZ => ?_⟩
  obtain ⟨κ₀, hκρ, hκcξ, hκCξ, hκCI⟩ : ∃ κ₀ : BandConsts, κ₀.ρ = ρ ∧ κ₀.cξ = cξ ∧
      κ₀.Cξ = Cξ ∧ κ₀.CI = CI₀ * (1 + Cξ) ^ 2 := ⟨⟨0, 0, _, ρ, cξ, Cξ⟩, rfl, rfl, rfl, rfl⟩
  have hρ' : 0 < κ₀.ρ := by rw [hκρ]; exact hρ
  have hρ1' : κ₀.ρ ≤ 1 := by rw [hκρ]; exact hρ1
  have hcξ' : 0 < κ₀.cξ := by rw [hκcξ]; exact hcξ
  have hCξ' : 0 < κ₀.Cξ := by rw [hκCξ]; exact hCξ
  obtain ⟨CJ, cJ, M₁, Cu, C₁, c₁, ε', K, W, Cb, hCJ, hcJ, hCu, hC₁, hc₁, hε', hεc, hK, hW, hCb,
    hb4⟩ := hb3 CZ hCZ κ₀ hρ' hρ1' hcξ' hCξ' (by rw [hκCξ, hκCI]) Cψ hCψ
  obtain ⟨M₀, hr3⟩ := hr2 ν hν (hνν.trans ((min_le_right _ _).trans (min_le_right _ _))) CZ
    (hCZ₀.trans hCZ) { κ₀ with CJ := CJ, cJ := cJ } hκCI hCJ hcJ hρ' hρ1' hcξ' hCξ'
    Cu Cψ C₁ c₁ ε' K W Cb hCu hCψ hC₁ hc₁ hε' hεc hK hW hCb
  refine ⟨max M₀ M₁, fun M hM => ?_⟩
  obtain ⟨c₀s, hc₀s, hr4⟩ := hr3 M ((le_max_left _ _).trans hM)
  refine ⟨c₀s, hc₀s, fun c₀ hc₀ hc₀c => ?_⟩
  obtain ⟨c', C, hc', hC, hr5⟩ := hr4 c₀ hc₀ hc₀c
  refine ⟨c', C, hc', hC, fun ε hε => ?_⟩
  filter_upwards [hr5 ε hε, hb4 M c₀ ((le_max_right _ _).trans hM) hc₀,
    hsv1 ν hν (hνν.trans (min_le_left _ _)) c c₀ hc, self_mem_nhdsWithin] with g hR hB hS hg
  intro ι _ cfg B hb hh hBB
  obtain ⟨hHyp, hineq⟩ := hB ι cfg hb hh (hS ι cfg hb hh κ₀ hκρ hκcξ hκCξ)
  choose ψ χ hψχ using fun n => hcut _ _ Cu (hHyp n)
  let P : ℤ → ElimChoice := fun n => { ψ := ψ n, χ := χ n, ε' := ε', C₁ := C₁, c₁ := c₁ }
  have hadm : cfg.AdmChoices g c₀ CZ β M { κ₀ with CJ := CJ, cJ := cJ } Cψ C₁ c₁ ε' P :=
    fun n => ⟨rfl, rfl, rfl, hψχ n⟩
  have hr := LTFixedRank.Exps.r_pos hg
  exact tsum_add_le_of_band (fun n => mul_nonneg hr.le (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hc'.le hr.le) (cfg.Gs_nonneg g hg.le M)) (hineq P hadm)
    (fun n hn => Config.bandRem_eq_zero cfg hg (Config.pl_pos hg hb hh) _ P K W Cb hn)
    (hR ι cfg B hb hh hBB (hS ι cfg hb hh _ hκρ hκcξ hκCξ) hHyp P hadm)

/-! ### The compact case (line 1712) -/

/-- **Site vectors with a `β`-uniform bound, compact case** (lines 1222–1237, 1193). -/
theorem compactSiteVec_uniform : CompactSiteVecUniformStatement := by
  obtain ⟨ρ, Cξ, hρ, hCξ, h⟩ := exists_siteVector_uniform
  refine ⟨min ρ 1, Cξ, lt_min hρ one_pos, min_le_right _ _, hCξ, fun β hβ _ => ?_⟩
  obtain ⟨cξ, ν₀, hcξ, hν₀, h'⟩ := h β hβ
  refine ⟨cξ, ν₀, hcξ, hν₀, fun ν hν hνν => ?_⟩
  filter_upwards [h' ν hν hνν] with g hsv
  intro ι _ cc hh κc hρc hcc hCc i
  obtain ⟨sv⟩ := hsv 1 0 _ _ (cc.siteHyp hh i).rescale_self
  rw [hρc, hcc, hCc]
  exact ⟨sv.restrict (min_le_left _ _)⟩

/-- The remainder vanishes on the bands without active sites, compact case. -/
theorem CompactConfig.bandRem_eq_zero {ι : Type} [Fintype ι] (cc : CompactConfig ι) {g M : ℝ}
    (hg : 0 < g) (ht : ∀ i, 0 < cc.t i) (κc : BandConsts) (P : ℤ → ElimChoice) (K W Cb : ℝ)
    {n : ℤ} (hn : n ∉ cc.activeBands g) : cc.bandRem g M κc P K W Cb n = 0 := by
  have hN : (cc.bandSites g n).nAct = 0 := by
    rw [BandSites.nAct, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hia : |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g := by
      simpa [CompactConfig.bandSites, CompactConfig.active] using hi
    exact hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      mem_Icc_of_abs_log_le (ht i) (Scales.d₀'_pos hg) hia⟩)
  exact RealFormData.traceRem_of_eq_zero _ _ hN _ _ _ _

/-- **The inequality of one band, compact case** (line 1712): as `Config.band_le`, with
`CompactConfig.bandData_hyp`, `CompactConfig.bandData_small` and `N_0(u) = 0` for `u > 0`. -/
theorem CompactConfig.band_le : CompactBandStatement := by
  obtain ⟨CI₀, hCI₀, hH⟩ := CompactConfig.bandData_hyp
  refine ⟨CI₀, hCI₀, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hH1⟩ := hH β hβ
  refine ⟨min ν₁ (1 / 2), lt_min hν₁ one_half_pos,
    fun ν hν hνle κc hρ hρ1 hcξ hCξ hCI Cψ hCψ => ?_⟩
  obtain ⟨CJ, cJ, M₁, Cu, hCJ, hcJ, hCu, hH3⟩ :=
    hH1 ν hν (hνle.trans (min_le_left _ _)) κc hρ hρ1 hcξ hCξ hCI
  obtain ⟨K, W₀, hK, hW₀, hB⟩ := RealFormData.band_le_small
  obtain ⟨C₁, c₁, hC₁, hc₁, hB1⟩ := hB Cu Cψ
  obtain ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, hB2⟩ :=
    hB1 C₁ c₁ (c₁ / 4) le_rfl hc₁ le_rfl (by positivity) (by linarith)
  obtain ⟨M₀, hM₀⟩ := CompactConfig.bandData_small β ν hβ hν (hνle.trans (min_le_right _ _))
    { κc with CJ := CJ, cJ := cJ } hρ hρ1 hcξ hCξ hcJ
  refine ⟨CJ, cJ, max M₁ M₀, Cu, C₁, c₁, c₁ / 4, K, W₀, Cb, hCJ, hcJ, hCu, hC₁, hc₁,
    by positivity, by linarith, hK.le, hW₀.le, hCb, fun M hM => ?_⟩
  filter_upwards [hH3 M (le_of_max_le_left hM), hM₀ M (le_of_max_le_right hM) g₀ Kc Cs hg₀ hCs,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g hHg hSg hg
  intro ι _ cc hh hsv
  refine ⟨hHg ι cc hh hsv, fun P hP n => ?_⟩
  obtain ⟨hPC, hPc, hPε, hcut⟩ := hP n
  set D := cc.bandData g M { κc with CJ := CJ, cJ := cJ } n with hDdef
  have hD : D.Hyp Cu := hHg ι cc hh hsv n
  have hsd : r g * Scales.d₀' g ≤ 1 := by
    have h1 : Scales.d₀' g ≤ 1 := hD.d_le
    have h2 := mul_le_mul_of_nonneg_left h1 hg.1.le
    show 2 * g * Scales.d₀' g ≤ 1
    linarith [hg.2]
  have key := hB2 (P n) hPC hPc hPε _ D hD hcut (hSg ι cc hh hsv n) (r g)
    (LTFixedRank.Exps.r_pos hg.1).le hsd
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hL : ∀ x : ℝ, (capCount ⊤ cc.V (bandMom g n * Real.exp x) : ℝ≥0∞) =
      negCount D.V (Real.exp x) := by
    intro x
    rw [capCount, min_eq_right le_top]
    exact congrArg _ (negCount_bandScale hκ cc.V (Real.exp x)).symm
  have hX0 : ∀ u, negCount D.Xκ u = 0 := fun u =>
    negCount_eq_zero_of_ae (Eventually.of_forall fun y => by
      show (1 : ℝ) ^ 2 * (0 : Plane → ℝ) y / (1 - (0 : Plane → ℝ) y) + 4 * (0 : Plane → ℝ) y = 0
      simp) u
  have hmarks : ∀ᵐ x : ℝ, ∀ i, x ≠ Real.log (cc.t i / bandMom g n) := by
    have hcount := (Set.finite_range fun i => Real.log (cc.t i / bandMom g n)).countable
    filter_upwards [hcount.ae_notMem volume] with x hx i hxi
    exact hx ⟨i, hxi.symm⟩
  refine (add_le_add (le_of_eq (lintegral_congr fun x =>
    congrArg (ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) * ·) (hL x))) le_rfl).trans
    (key.trans (add_le_add (lintegral_mono_ae ?_) le_rfl))
  filter_upwards [hmarks] with x hx
  refine mul_le_mul' le_rfl (le_of_eq ?_)
  rw [hX0, ENat.toENNReal_zero, add_zero, ← Nat.cast_add]
  exact congrArg _ (CompactConfig.bandCount_eq cc (M := M) { κc with CJ := CJ, cJ := cJ } n hx)

/-- **The summation over the bands, compact case** (lines 1712, 1847–1885): the proof of
`bandRemSum_of_inputs` with `D′ = 0` and `I_i = 0`, from the compact forms of (fastF), the lower
bound of `F_ii`, (cubes), (offsum) and the coupling of pairs (`CompactFastFStatement`,
`CompactFDiagStatement`, `CompactCubesStatement`, `CompactOffsumStatement`,
`CompactCouplingStatement`, for `CompactConfig.bandSites`). -/
theorem compactBandRemSum_of_inputs (hF : CompactFastFStatement) (hFd : CompactFDiagStatement)
    (hU : CompactCubesStatement) (hoff : CompactOffsumStatement)
    (hQ : CompactCouplingStatement) : CompactBandRemSumStatement :=
  AssemblyCompact.compactBandRemSum hF hFd hU hoff hQ

/-- **Lemma `spectral` in band form, compact case**, from the inequality of one band and the
summation (line 1712): as `bandSum_of_steps`. -/
theorem bandSumCompact_of_steps (hband : CompactBandStatement)
    (hrem : CompactBandRemSumStatement) (hsv : CompactSiteVecUniformStatement) :
    BandSumCompactStatement := by
  obtain ⟨ρ, Cξ, hρ, hρ1, hCξ, hsv⟩ := hsv
  obtain ⟨Cψ, hCψ, hcut⟩ := elim_exists_cutoffs
  obtain ⟨CI₀, hCI₀, hb1⟩ := hband
  obtain ⟨β₀, hβ₀, hr1⟩ := hrem (CI₀ * (1 + Cξ) ^ 2) (by positivity)
  refine ⟨min β₀ 1, lt_min hβ₀ one_pos, fun β hβ hββ => ?_⟩
  obtain ⟨cξ, νs, hcξ, hνs, hsv1⟩ := hsv β hβ (hββ.trans (min_le_right _ _))
  obtain ⟨νb, hνb, hb2⟩ := hb1 β hβ
  obtain ⟨νr, hνr, hr2⟩ := hr1 β hβ (hββ.trans (min_le_left _ _))
  refine ⟨min νs (min νb νr), lt_min hνs (lt_min hνb hνr), fun ν hν hνν => ?_⟩
  obtain ⟨κ₀, hκρ, hκcξ, hκCξ, hκCI⟩ : ∃ κ₀ : BandConsts, κ₀.ρ = ρ ∧ κ₀.cξ = cξ ∧
      κ₀.Cξ = Cξ ∧ κ₀.CI = CI₀ * (1 + Cξ) ^ 2 := ⟨⟨0, 0, _, ρ, cξ, Cξ⟩, rfl, rfl, rfl, rfl⟩
  have hρ' : 0 < κ₀.ρ := by rw [hκρ]; exact hρ
  have hρ1' : κ₀.ρ ≤ 1 := by rw [hκρ]; exact hρ1
  have hcξ' : 0 < κ₀.cξ := by rw [hκcξ]; exact hcξ
  have hCξ' : 0 < κ₀.Cξ := by rw [hκCξ]; exact hCξ
  obtain ⟨CJ, cJ, M₁, Cu, C₁, c₁, ε', K, W, Cb, hCJ, hcJ, hCu, hC₁, hc₁, hε', hεc, hK, hW, hCb,
    hb3⟩ := hb2 ν hν (hνν.trans ((min_le_right _ _).trans (min_le_left _ _))) κ₀ hρ' hρ1' hcξ'
      hCξ' (by rw [hκCξ, hκCI]) Cψ hCψ
  obtain ⟨M₀, hr3⟩ := hr2 ν hν (hνν.trans ((min_le_right _ _).trans (min_le_right _ _)))
    { κ₀ with CJ := CJ, cJ := cJ } hκCI hCJ hcJ hρ' hρ1' hcξ' hCξ'
    Cu Cψ C₁ c₁ ε' K W Cb hCu hCψ hC₁ hc₁ hε' hεc hK hW hCb
  refine ⟨max M₀ M₁, fun M hM => ?_⟩
  obtain ⟨c', hc', hr4⟩ := hr3 M ((le_max_left _ _).trans hM)
  refine ⟨c', hc', ?_⟩
  filter_upwards [hr4, hb3 M ((le_max_right _ _).trans hM),
    hsv1 ν hν (hνν.trans (min_le_left _ _)), self_mem_nhdsWithin] with g hR hB hS hg
  intro ι _ cc hh
  obtain ⟨hHyp, hineq⟩ := hB ι cc hh (hS ι cc hh κ₀ hκρ hκcξ hκCξ)
  choose ψ χ hψχ using fun n => hcut _ _ Cu (hHyp n)
  let P : ℤ → ElimChoice := fun n => { ψ := ψ n, χ := χ n, ε' := ε', C₁ := C₁, c₁ := c₁ }
  have hadm : cc.AdmChoices g M { κ₀ with CJ := CJ, cJ := cJ } Cψ C₁ c₁ ε' P :=
    fun n => ⟨rfl, rfl, rfl, hψχ n⟩
  have hr := LTFixedRank.Exps.r_pos hg
  have h := tsum_add_le_of_band (fun n => mul_nonneg hr.le (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hc'.le hr.le)
      (Gstar_nonneg cc.x hg.le (Real.rpow_nonneg hg.le M) fun i => (hh.t_pos i).le))
    (hineq P hadm) (fun n hn => CompactConfig.bandRem_eq_zero cc hg hh.t_pos _ P K W Cb hn)
    (hR ι cc hh (hS ι cc hh _ hκρ hκcξ hκCξ) hHyp P hadm)
  rwa [ENNReal.ofReal_zero, add_zero] at h

end LTSmallExp.Comparison
