import LTSmallExp.Comparison.Reduction.BandGaps.Ident

/-!
# The gaps of the band form: the hypotheses on one band

The proof of `RealformGapsStatement` (paper, lines 1438–1449 and 1561–1573) is split at one band
and one real point `x`, `k = e^x`.

* `GapHyp S κc ν β x γA γS γM εoff ηR` collects what is used about the band: the site vectors,
  `BandWell` for the active and slow sites, the measurability and bounds of `q`, `θ`, `Z_κ`, the
  residual and `D_m`, the gaps `γA` of the neutral inputs of the active sites, `γS` of the inputs
  of the slow sites and `γM` of the `D_m` input, the off-site interactions with constant `εoff`,
  and the residual estimate (res) with constant `ηR`.
* `ScreenLeRealStatement`: under `GapHyp` and numerical conditions on the constants, the
  screened functional is at most the form (realform) at `Φ f`.
* `GapHypStatement`: for small `g` the bands of a configuration satisfy `GapHyp`, with the gaps
  `min c₁ 1` (active neutral inputs), `c₂ d g` (slow inputs, `x − z_j ≥ d`) and `1/2` (`D_m`),
  the off-site constant `C₀(e^{−K/32} + 2e^{−1/(2g)} + e^{−c''J/2})` (core separation `K/4`, core
  masses at most one, tails at most `4e^{−1/g}`, `∫D_m w² ≤ e^{−c''J}‖w‖²_{H¹}`) and `ηR = g`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2)

open Classical in
/-- The hypotheses on one band at the real point `x` for the gaps. -/
structure GapHyp {ι : Type*} [Fintype ι] (S : BandSites ι) (κc : BandConsts)
    (ν β x γA γS γM εoff ηR : ℝ) : Prop where
  vec : S.VecHyp κc
  disj : Disjoint S.active S.slow
  wellA : ∀ i ∈ S.active, BandWell S.g ν β (S.t i) S.κ (S.x i) (S.C i) (S.σ i)
  wellS : ∀ j ∈ S.slow, BandWell S.g ν β (S.t j) S.κ (S.x j) (S.C j) (S.σ j)
  pl_eq : ∀ i ∈ S.active, S.pl i = pole (S.C i + S.σ i)
  near : ∀ i ∈ S.active, |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ
  xiMean_pos : ∀ i ∈ S.active, 0 < S.xiMean κc x i
  q_meas : Measurable S.qb
  q_nonneg : ∀ y, 0 ≤ S.qb y
  q_bdd : ∃ B, ∀ y, S.qb y ≤ B
  θ_meas : Measurable S.ext.θ
  θ_nonneg : ∀ y, 0 ≤ S.ext.θ y
  θ_bdd : ∃ B, ∀ y, S.ext.θ y ≤ B
  Z_meas : Measurable S.ext.Z
  Z_nonneg : ∀ y, 0 ≤ S.ext.Z y
  Z_bdd : ∃ B, ∀ y, S.ext.Z y ≤ B
  R_eq : S.ext.R = S.resPiece
  R_meas : Measurable S.resPiece
  R_nonneg : ∀ y, 0 ≤ S.resPiece y
  R_bdd : ∃ B, ∀ y, S.resPiece y ≤ B
  M_meas : Measurable S.midPiece
  M_nonneg : ∀ y, 0 ≤ S.midPiece y
  M_bdd : ∃ B, ∀ y, S.midPiece y ≤ B
  innerW_nonneg : ∀ i ∈ S.active, 0 ≤ S.innerW i
  /-- `α² = 1 + τ/10`, or there is no residual. -/
  α_sq : S.ext.α ^ 2 = 1 + Scales.τ S.g / 10 ∨ S.resPiece = 0
  /-- The gap of the neutral inputs of an active site. -/
  gapA : ∀ i ∈ S.active, ∀ e : L2, ⟪e, S.wellDir i⟫_ℝ = 0 →
    ⟪mulSqrt (S.bs (S.Y i)) e, resolventL x (mulSqrt (S.bs (S.Y i)) e)⟫_ℝ ≤ (1 - γA) * ‖e‖ ^ 2
  /-- The gap of the inputs of a slow site. -/
  gapS : ∀ j ∈ S.slow, ∀ e : L2,
    ⟪mulSqrt (S.bs (S.Y j)) e, resolventL x (mulSqrt (S.bs (S.Y j)) e)⟫_ℝ ≤ (1 - γS) * ‖e‖ ^ 2
  /-- The gap of the `D_m` input. -/
  gapM : ∀ e : L2,
    ⟪mulSqrt S.midPiece e, resolventL x (mulSqrt S.midPiece e)⟫_ℝ ≤ (1 - γM) * ‖e‖ ^ 2
  /-- The off-site interactions of the complementary sources. -/
  offsite : ∀ (fa : ι → L2) (fM : L2),
    ⟪∑ a ∈ S.active ∪ S.slow, mulSqrt (S.bs (S.Y a)) (fa a) + mulSqrt S.midPiece fM,
        resolventL x (∑ a ∈ S.active ∪ S.slow, mulSqrt (S.bs (S.Y a)) (fa a) +
          mulSqrt S.midPiece fM)⟫_ℝ ≤
      ∑ a ∈ S.active ∪ S.slow,
          ⟪mulSqrt (S.bs (S.Y a)) (fa a), resolventL x (mulSqrt (S.bs (S.Y a)) (fa a))⟫_ℝ +
        ⟪mulSqrt S.midPiece fM, resolventL x (mulSqrt S.midPiece fM)⟫_ℝ +
        εoff * (∑ a ∈ S.active ∪ S.slow, ‖fa a‖ ^ 2 + ‖fM‖ ^ 2)
  /-- The residual estimate (res) for `u = G_k √R f_R`. -/
  res : ∀ fR : L2,
    (∑ j ∈ S.slow, ∫ y, (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y ^ 2
        ∂siteMeasure (S.bs (S.Y j))) +
      (∑ j ∈ S.active, ∫ y, ((resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y -
          ∫ y', (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y'
            ∂siteMeasure (S.bs (S.Y j))) ^ 2 ∂siteMeasure (S.bs (S.Y j))) +
      ∫ y, S.midPiece y * (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y ^ 2 ≤
    ηR * ((∫ y, S.ext.θ y * (fR : Plane → ℝ) y ^ 2) +
      (∫ y, S.ext.Z y * (resolventL x (mulSqrt S.resPiece fR) : Plane → ℝ) y ^ 2) +
      Scales.τ S.g * ⟪mulSqrt S.resPiece fR, resolventL x (mulSqrt S.resPiece fR)⟫_ℝ)

/-- **The gaps at one band** (lines 1438–1449, 1561–1573): under `GapHyp`, with `C_J`
dominating the couplings of the neutral and slow inputs against half of their gaps, the
(inner) coupling with a constant `≤ A_g C_I`, `16π A_g ≤ 1`, `C_J e^{−c_J K}` dominating the
costs of `‖𝒰c‖²`, the off-site constant and the costs of the complementary norm within half of
the smallest gap, the residual estimate within `1/20` against the exterior couplings, and
`e^{−cs/g}(1 + λ) ≤ τ/20`: the screened functional is at most the form (realform) at `Φ f`. -/
def ScreenLeRealStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : BandSites ι) (κc : BandConsts)
    (ν β x lam Cs cs CJ cJ Ag γA γS γM εoff ηR : ℝ),
    GapHyp S κc ν β x γA γS γM εoff ηR →
    0 < S.g → S.g ≤ 1 / 2 → 0 < γA → 0 < γS → 1 / 2 ≤ γM → 0 ≤ lam → 0 < κc.CI →
    16 * S.g / γA ≤ CJ →
    16 * S.g / γS ≤ CJ / Scales.d₀' S.g →
    16 * Real.pi * Ag ≤ 1 →
    2 * Real.pi * (Cs * Real.exp (-(cs * Scales.K S.g)) + lam * Real.exp (-(cs / S.g))) ≤
      CJ * Real.exp (-(cJ * Scales.K S.g)) →
    εoff + Cs * Real.exp (-(cs * Scales.K S.g)) + lam * (Cs * S.g ^ (-Cs)) ≤
      min (min γA γS) γM / 2 →
    (32 * Real.pi * S.g / γA + 32 * Real.pi * S.g / γS + 8) * ηR ≤ 1 / 20 →
    Real.exp (-(cs / S.g)) * (1 + lam) ≤ Scales.τ S.g / 20 →
    (∃ C' : ℝ, C' ≤ Ag * κc.CI ∧ ∀ cc : ι → ℝ,
      ∫ y, S.midPiece y *
          ((∑ i ∈ S.active, cc i • reL2 (S.actField κc i x) : L2) : Plane → ℝ) y ^ 2 ≤
        C' * ∑ i ∈ S.active, S.innerW i * cc i ^ 2) →
    ∀ f : BandSrc ι,
      S.screenForm lam κc Cs cs x f ≤
        (S.bandData lam { κc with CJ := CJ, cJ := cJ }).realForm Finset.univ x (S.Φ κc x f)
          (S.Φ κc x f)

/-- **The bands of a configuration satisfy `GapHyp`** for small `g` (lines 1438–1449): the gaps
`min c₁ 1` (`band_neutral_gap`), `c₂ d g` (`band_slow_gap`, `x − z_j ≥ d` for slow `j`) and `1/2`
(`mid_le` with `innerMid_form`), the off-site constant of `offsite_le` with core separation `K/4`,
core masses at most one, tails at most `4e^{−1/g}` and `ε_D = e^{−c''J}`, and `ηR = g`
(`res_band`). -/
def GapHypStatement : Prop :=
  ∀ c : ℝ, 0 < c → ∃ c₁ c₂ C₀ c'' : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₀ ∧ 0 < c'' ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ CZ : ℝ, 0 < CZ →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ → ∀ c₀ : ℝ, 0 < c₀ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ (n : ℤ) (x : ℝ),
        x ∈ Set.Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
        GapHyp (cfg.bandSites g c₀ CZ β n) κc ν β x (min c₁ 1) (c₂ * Scales.d₀' g * g) (1 / 2)
          (C₀ * (Real.exp (-(Scales.K g / 32)) + 2 * Real.exp (-(1 / (2 * g))) +
            Real.exp (-(c'' * Scales.J g / 2)))) g

end LTSmallExp.Comparison.BandGaps
