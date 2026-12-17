import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.TraceExp.Summation
import LTSmallExp.Comparison.TraceExp.Embedding
import LTSmallExp.Comparison.TraceExp.PairSaving
import LTSmallExp.Comparison.TraceExp.PairSavingKernel

/-!
# Sections 9–10: definitions for the inequality of one band and the summation over bands

The trace remainder of a band, the bands and admissible choices of a configuration and the
statements `S₀TraceStatement`, `ConfigBandStatement`, `BandRemSumStatement` and their compact
forms, of `TraceExp/Assembly.lean`, which proves them.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C negCount formIndex)
open LTFixedRank.Exps (r)

/-! ### Uniform elimination -/

/-- **The middle operator of `S₀`** (lines 1646, 1871–1872): `‖1 + √Y₀ G_{A₀} √Y₀‖ ≤ C` on the
band. Through the factorization `S₀ = 2π W₀^♯(1 + √Y₀ G_{A₀} √Y₀) W₀` this gives
`|(S₀)_ij| ≤ 2πC ‖W₀_i(z̄)‖ ‖W₀_j(z)‖`, `‖S₀‖_{𝔖₁} ≤ 2πC ‖W₀(z̄)‖_{HS} ‖W₀(z)‖_{HS}` and the
`𝔖_{3/2}` bound by `‖W₀‖³_{𝔖₃} ≤ ‖W₀‖ ‖W₀‖²_{HS}`. -/
def S₀TraceStatement : Prop := ∀ Cu Cψ : ℝ, ∃ C g₀ : ℝ, 0 < C ∧ 0 < g₀ ∧
  ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
    D.g ≤ g₀ → ∀ z ∈ bandRect D.d,
      ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ C

/-! ### The trace remainder of a band -/

namespace RealFormData

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice)

/-- `sup ‖Q‖³_{𝔖₃}` over the upper half of the band, in `[0, ∞]` (the `Sq` of
`elim_traceInput`). -/
def sqSupE : ℝ≥0∞ := ⨆ z ∈ upperRect D.d, ENNReal.ofReal (schattenPow 3 (D.Q z))

/-- The supremum of the quantity bounded by `b` in `elim_traceInput`, in `[0, ∞]`. -/
def bSupE (Cb : ℝ) : ℝ≥0∞ :=
  ⨆ z ∈ upperRect D.d, ENNReal.ofReal (z.im * schattenNorm (3 / 2) (D.Jp P z) +
    Cb * (schattenNorm (3 / 2) (D.gramB P z) + schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))))

/-- **The trace remainder of a band** (lines 1777–1845): `|exc| ∫ w` plus the right side of
`trace_final` with `Sq = sqSupE`, `b = bSupE`. -/
def traceRem (w : ℝ → ℝ) (K W Cb : ℝ) : ℝ :=
  (D.exc P).card * (∫ x, w x) +
    ∑ i, w (D.zm i) * (D.Jp P (D.zm i) i i).re +
    ∑ i, ∑ j ∈ Finset.Ioi i,
      divDiff (fun x : ℝ => w x * (D.Q x i j * D.Q x j i).re) (D.zm i) (D.zm j) +
    K * D.T * W * ∑ i, D.colSup P i ^ 2 +
    K * W * (D.d ^ 5)⁻¹ * (D.sqSupE.toReal + (D.bSupE P Cb).toReal ^ (3 / 2 : ℝ))

end RealFormData

/-! ### Bridges to the terms of a configuration -/

/-- The exterior potential of a band is at most the band scaled exterior potential: `X_κ ≤
κ^{-2} X(·/κ)` (lines 1158, 1604), since `Z_κ` keeps only the `j` with `p_j/κ ≥ g³` and
`Z_j ≥ 0`. -/
theorem Config.bandExt_Xκ_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ}
    (hCZ : 0 ≤ CZ) (n : ℤ) (y : Plane) :
    (cfg.bandExt g c₀ CZ n).Xκ y ≤ Config.bandScale (bandMom g n) (cfg.X g c₀ CZ) y := by
  simp only [ExtData.Xκ, Config.bandExt, Config.bandScale, Config.X, Config.Z]
  rw [Real.sq_sqrt (by have := Scales.τ_pos g; unfold αsq; linarith)]
  have hs : ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n),
      cfg.Zj g CZ j ((bandMom g n)⁻¹ • y) ≤ ∑ j, cfg.Zj g CZ j ((bandMom g n)⁻¹ • y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => cfg.Zj_nonneg hCZ j _
  have hk : 0 ≤ ((bandMom g n) ^ 2)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left hs hk
  have e : αsq g * (((bandMom g n) ^ 2)⁻¹ * cfg.R g ((bandMom g n)⁻¹ • y)) /
      (1 - cfg.θ g c₀ ((bandMom g n)⁻¹ • y)) = ((bandMom g n) ^ 2)⁻¹ *
      (αsq g * cfg.R g ((bandMom g n)⁻¹ • y) / (1 - cfg.θ g c₀ ((bandMom g n)⁻¹ • y))) := by
    ring
  rw [e, mul_add]
  linarith

/-! ### The bands of a configuration -/

namespace Config

variable {ι : Type} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- The bands with an active site, `|log p_i − dn| ≤ 2d` for some `i` (line 1849). -/
def activeBands : Finset ℤ :=
  Finset.univ.biUnion fun i =>
    Finset.Icc ⌈(Real.log (cfg.pl g i) - 2 * Scales.d₀' g) / Scales.d₀' g⌉
      ⌊(Real.log (cfg.pl g i) + 2 * Scales.d₀' g) / Scales.d₀' g⌋

/-- Admissible choices of Section 10 for every band, with common constants `C₁, c₁, ε'`. -/
def AdmChoices (c₀ CZ β M : ℝ) (κc : BandConsts) (Cψ C₁ c₁ ε' : ℝ) (P : ℤ → ElimChoice) :
    Prop :=
  ∀ n, (P n).C₁ = C₁ ∧ (P n).c₁ = c₁ ∧ (P n).ε' = ε' ∧
    (cfg.bandData g c₀ CZ β M κc n).Cutoffs Cψ (P n).ψ (P n).χ

/-- The trace remainder of the band `n`, for the weight `bandWeight r d` (lines 1777–1885). -/
def bandRem (c₀ CZ β M : ℝ) (κc : BandConsts) (P : ℤ → ElimChoice) (K W Cb : ℝ) (n : ℤ) : ℝ :=
  (cfg.bandData g c₀ CZ β M κc n).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb

end Config

/-- **The inequality of one band for a configuration** (lines 1531–1601, 1777–1845):
`∫ w N_V(κe^x) + (−Rem_n)⁺ ≤ ∫ w (bandCount + N_X(κe^x)) + Rem_n⁺` for every band and all
admissible choices, together with `RealFormData.Hyp` for the band data. -/
def ConfigBandStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∃ CI₀ : ℝ, 0 < CI₀ ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ CZ₀ : ℝ, 0 ≤ CZ₀ ∧ ∀ CZ : ℝ, CZ₀ ≤ CZ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI → ∀ Cψ : ℝ, 0 < Cψ →
    ∃ CJ cJ M₁ Cu C₁ c₁ ε' K W Cb : ℝ, 0 < CJ ∧ 0 < cJ ∧ 0 < Cu ∧ 0 < C₁ ∧ 0 < c₁ ∧
      0 < ε' ∧ 2 * ε' < c₁ ∧ 0 ≤ K ∧ 0 ≤ W ∧ 0 ≤ Cb ∧
    ∀ M c₀ : ℝ, M₁ ≤ M → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc →
        (∀ n, (cfg.bandData g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } n).Hyp Cu) ∧
        ∀ P : ℤ → ElimChoice,
          cfg.AdmChoices g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } Cψ C₁ c₁ ε' P →
        ∀ n : ℤ,
          (∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              capCount ⊤ cfg.V (bandMom g n * Real.exp x)) +
            ENNReal.ofReal (-cfg.bandRem g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } P K W Cb n) ≤
          (∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              ((bandCount (cfg.pl g) g n x : ℝ≥0∞) +
                capCount ⊤ (cfg.X g c₀ CZ) (bandMom g n * Real.exp x))) +
            ENNReal.ofReal (cfg.bandRem g c₀ CZ β M { κc with CJ := CJ, cJ := cJ } P K W Cb n)

/-- **The summation over the bands** (lines 1847–1885): with the remainders of the bands, the
gain `c′rG_s` and the errors of Lemma `spectral`. The constants `C, c` of `J₀` and those of
Section 10 are arbitrary here; `β₀` depends on `c` and `C_I` only. -/
def BandRemSumStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∀ CI : ℝ, 0 < CI → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ CZ : ℝ, 0 ≤ CZ →
    ∀ κc : BandConsts, κc.CI = CI → 0 < κc.CJ → 0 < κc.cJ → 0 < κc.ρ → κc.ρ ≤ 1 →
      0 < κc.cξ → 0 < κc.Cξ →
    ∀ Cu Cψ C₁ c₁ ε' K W Cb : ℝ, 0 < Cu → 0 < Cψ → 0 < C₁ → 0 < c₁ → 0 < ε' → 2 * ε' < c₁ →
      0 ≤ K → 0 ≤ W → 0 ≤ Cb →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∃ c₀s : ℝ, 0 < c₀s ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s →
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B → cfg.SiteVecs g κc →
        (∀ n, (cfg.bandData g c₀ CZ β M κc n).Hyp Cu) →
        ∀ P : ℤ → ElimChoice, cfg.AdmChoices g c₀ CZ β M κc Cψ C₁ c₁ ε' P →
          ∑ n ∈ cfg.activeBands g, r g * Real.exp (r g * (Scales.d₀' g * n)) *
              cfg.bandRem g c₀ CZ β M κc P K W Cb n + c' * r g * cfg.Gs g M ≤
            cfg.Dstar g / 4 + ε * Scales.η c₀ g * cfg.HH g + ε * Scales.τ g * price g (cfg.R g) +
              C * r g * (Scales.T₀ g / Scales.J g) ^ 2 * B

/-! ### Summation over the bands -/

/-- Summation of the inequalities of the bands with signed remainders, in `[0, ∞]`: if
`L_n + (−R_n)⁺ ≤ U_n + R_n⁺` for every `n`, `R_n = 0` off a finite set `A` and
`Σ_A a_n R_n + G ≤ T` with `a_n, G ≥ 0`, then `Σ a_n L_n + G ≤ Σ a_n U_n + T`. -/
theorem tsum_add_le_of_band {L U : ℤ → ℝ≥0∞} {R a : ℤ → ℝ} {A : Finset ℤ} {G T : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hG : 0 ≤ G)
    (hband : ∀ n, L n + ENNReal.ofReal (-R n) ≤ U n + ENNReal.ofReal (R n))
    (hA : ∀ n ∉ A, R n = 0) (hsum : ∑ n ∈ A, a n * R n + G ≤ T) :
    (∑' n, ENNReal.ofReal (a n) * L n) + ENNReal.ofReal G ≤
      (∑' n, ENNReal.ofReal (a n) * U n) + ENNReal.ofReal T := by
  have hterm : ∀ n, ENNReal.ofReal (a n) * L n + ENNReal.ofReal (a n * -R n) ≤
      ENNReal.ofReal (a n) * U n + ENNReal.ofReal (a n * R n) := by
    intro n
    have h : ENNReal.ofReal (a n) * (L n + ENNReal.ofReal (-R n)) ≤
        ENNReal.ofReal (a n) * (U n + ENNReal.ofReal (R n)) := mul_le_mul' le_rfl (hband n)
    rwa [mul_add, mul_add, ← ENNReal.ofReal_mul (ha n), ← ENNReal.ofReal_mul (ha n)] at h
  have hN : ∑' n, ENNReal.ofReal (a n * -R n) = ∑ n ∈ A, ENNReal.ofReal (a n * -R n) :=
    tsum_eq_sum fun n hn => by simp [hA n hn]
  have hP : ∑' n, ENNReal.ofReal (a n * R n) = ∑ n ∈ A, ENNReal.ofReal (a n * R n) :=
    tsum_eq_sum fun n hn => by simp [hA n hn]
  have htot : (∑' n, ENNReal.ofReal (a n) * L n) + ∑ n ∈ A, ENNReal.ofReal (a n * -R n) ≤
      (∑' n, ENNReal.ofReal (a n) * U n) + ∑ n ∈ A, ENNReal.ofReal (a n * R n) := by
    rw [← hN, ← hP, ← tsum_add, ← tsum_add]
    exact tsum_le_tsum hterm
  have hNfin : ∑ n ∈ A, ENNReal.ofReal (a n * -R n) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun n _ => ENNReal.ofReal_ne_top
  have hPfin : ∑ n ∈ A, ENNReal.ofReal (a n * R n) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun n _ => ENNReal.ofReal_ne_top
  have hkey : ENNReal.ofReal G + ∑ n ∈ A, ENNReal.ofReal (a n * R n) ≤
      ENNReal.ofReal T + ∑ n ∈ A, ENNReal.ofReal (a n * -R n) := by
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hPfin⟩)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hNfin⟩),
      ENNReal.toReal_add ENNReal.ofReal_ne_top hPfin,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hNfin,
      ENNReal.toReal_sum fun n _ => ENNReal.ofReal_ne_top,
      ENNReal.toReal_sum fun n _ => ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal']
    have h1 : ∀ n ∈ A, max (a n * R n) 0 = a n * R n + max (a n * -R n) 0 := by
      intro n _
      rcases le_total 0 (a n * R n) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, max_eq_left hG]
    have := le_max_left T 0
    linarith
  refine (ENNReal.add_le_add_iff_right hNfin).1 ?_
  calc (∑' n, ENNReal.ofReal (a n) * L n) + ENNReal.ofReal G +
        ∑ n ∈ A, ENNReal.ofReal (a n * -R n)
      = ((∑' n, ENNReal.ofReal (a n) * L n) + ∑ n ∈ A, ENNReal.ofReal (a n * -R n)) +
          ENNReal.ofReal G := by ring
    _ ≤ ((∑' n, ENNReal.ofReal (a n) * U n) + ∑ n ∈ A, ENNReal.ofReal (a n * R n)) +
          ENNReal.ofReal G := add_le_add htot le_rfl
    _ = (∑' n, ENNReal.ofReal (a n) * U n) +
          (ENNReal.ofReal G + ∑ n ∈ A, ENNReal.ofReal (a n * R n)) := by ring
    _ ≤ (∑' n, ENNReal.ofReal (a n) * U n) +
          (ENNReal.ofReal T + ∑ n ∈ A, ENNReal.ofReal (a n * -R n)) := add_le_add le_rfl hkey
    _ = (∑' n, ENNReal.ofReal (a n) * U n) + ENNReal.ofReal T +
          ∑ n ∈ A, ENNReal.ofReal (a n * -R n) := by ring

/-! ### The compact case (line 1712) -/

/-- **Site vectors with a `β`-uniform bound, compact case** (lines 1222–1237, 1193). -/
def CompactSiteVecUniformStatement : Prop :=
  ∃ ρ Cξ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < Cξ ∧ ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ cξ ν₀ : ℝ, 0 < cξ ∧ 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
        ∀ κc : BandConsts, κc.ρ = ρ → κc.cξ = cξ → κc.Cξ = Cξ → cc.SiteVecs g κc

namespace CompactConfig

variable {ι : Type} [Fintype ι] (cc : CompactConfig ι) (g : ℝ)

/-- The bands with an active site (line 1849). -/
def activeBands : Finset ℤ :=
  Finset.univ.biUnion fun i =>
    Finset.Icc ⌈(Real.log (cc.t i) - 2 * Scales.d₀' g) / Scales.d₀' g⌉
      ⌊(Real.log (cc.t i) + 2 * Scales.d₀' g) / Scales.d₀' g⌋

/-- Admissible choices of Section 10 for every band, with common constants `C₁, c₁, ε'`. -/
def AdmChoices (M : ℝ) (κc : BandConsts) (Cψ C₁ c₁ ε' : ℝ) (P : ℤ → ElimChoice) : Prop :=
  ∀ n, (P n).C₁ = C₁ ∧ (P n).c₁ = c₁ ∧ (P n).ε' = ε' ∧
    (cc.bandData g M κc n).Cutoffs Cψ (P n).ψ (P n).χ

/-- The trace remainder of the band `n` (lines 1777–1885). -/
def bandRem (M : ℝ) (κc : BandConsts) (P : ℤ → ElimChoice) (K W Cb : ℝ) (n : ℤ) : ℝ :=
  (cc.bandData g M κc n).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb

end CompactConfig

/-- **The inequality of one band, compact case** (line 1712): as `ConfigBandStatement`, with
`X_κ = 0` (`R = Z = θ = 0`), so that `N_{X_κ}(e^x) = 0`. -/
def CompactBandStatement : Prop :=
  ∃ CI₀ : ℝ, 0 < CI₀ ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI → ∀ Cψ : ℝ, 0 < Cψ →
    ∃ CJ cJ M₁ Cu C₁ c₁ ε' K W Cb : ℝ, 0 < CJ ∧ 0 < cJ ∧ 0 < Cu ∧ 0 < C₁ ∧ 0 < c₁ ∧
      0 < ε' ∧ 2 * ε' < c₁ ∧ 0 ≤ K ∧ 0 ≤ W ∧ 0 ≤ Cb ∧
    ∀ M : ℝ, M₁ ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        (∀ n, (cc.bandData g M { κc with CJ := CJ, cJ := cJ } n).Hyp Cu) ∧
        ∀ P : ℤ → ElimChoice, cc.AdmChoices g M { κc with CJ := CJ, cJ := cJ } Cψ C₁ c₁ ε' P →
        ∀ n : ℤ,
          (∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              capCount ⊤ cc.V (bandMom g n * Real.exp x)) +
            ENNReal.ofReal (-cc.bandRem g M { κc with CJ := CJ, cJ := cJ } P K W Cb n) ≤
          (∫⁻ x, ENNReal.ofReal (bandWeight (r g) (Scales.d₀' g) x) *
              (bandCount cc.t g n x : ℝ≥0∞)) +
            ENNReal.ofReal (cc.bandRem g M { κc with CJ := CJ, cJ := cJ } P K W Cb n)

/-- **The summation over the bands, compact case** (lines 1712, 1847–1885): the remainders are
dominated by the gain, `Σ_n rκ_n^r Rem_n + c′rG_* ≤ 0`. -/
def CompactBandRemSumStatement : Prop :=
  ∀ CI : ℝ, 0 < CI → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, κc.CI = CI → 0 < κc.CJ → 0 < κc.cJ → 0 < κc.ρ → κc.ρ ≤ 1 →
      0 < κc.cξ → 0 < κc.Cξ →
    ∀ Cu Cψ C₁ c₁ ε' K W Cb : ℝ, 0 < Cu → 0 < Cψ → 0 < C₁ → 0 < c₁ → 0 < ε' → 2 * ε' < c₁ →
      0 ≤ K → 0 ≤ W → 0 ≤ Cb →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        (∀ n, (cc.bandData g M κc n).Hyp Cu) →
        ∀ P : ℤ → ElimChoice, cc.AdmChoices g M κc Cψ C₁ c₁ ε' P →
          ∑ n ∈ cc.activeBands g, r g * Real.exp (r g * (Scales.d₀' g * n)) *
              cc.bandRem g M κc P K W Cb n +
            c' * r g * Gstar g (Scales.d₀' g) (g ^ M) cc.t cc.x ≤ 0

end LTSmallExp.Comparison
