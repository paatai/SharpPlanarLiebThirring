import LTSmallExp.Selection.Defs
import LTSmallExp.Selection.MasterScales
import LTSmallExp.Local.Outputs
import LTSmallExp.Comparison.Main

/-!
# The master inequality (paper, lines 1977–1984)

For a Section 7 configuration satisfying the hypotheses, with a boundary cost
`𝔅 ≤ C_inv (T/J²) G_*` (the invariant of the selection), a violation `M_∞(V) > 𝒫(V)` forces
the residual to carry positive price and the exterior potential `X` to be an almost optimizer
close to `R`, so that `(extract)` applies to `X`.

## Proof (blueprint, §5)
`𝒫(V) = ∑ p_i^r + D_* + 𝒫(R)` (`Config.price_V_eq`). (target) with `ε = 1/16`, (priceX) (with
(hole) from Section 6), (zcost) and `P_in, S ≤ D_*` give
`0 < M_∞(V) - 𝒫(V) ≤ C₁ τ 𝒫(R) - D_*/2 - (3/16) η ℋ - (c'/2) r G_*`
once `3C_z (K/J)^{2p} + C_p δ^{1/8} ≤ 1/4` and `(C_T r (T/J)² + 3g²) C_inv T/J² ≤ (c'/2) r`.
Hence `𝒫(R) > 0` and `D_*, ηℋ, r G_* ≤ C τ 𝒫(R)`; (distX) then gives `𝒟(X, R) ≤ C τ 𝒫(R)`
(`δ^{1/8}/η = δ^{3/40} → 0`), and (target) once more `M_∞(X) ≥ (1 - Cτ) 𝒫(R)`, while
`𝒫(X) ≤ (1 + Cτ) 𝒫(R)`. Finally `Cτ ≤ √τ ≤ εa` for small `g`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

open LTFixedRank.Exps (p r)

/-- From `[0, ∞]` to `ℝ`: `A + x ≤ y` with `x, y ≥ 0` gives `A < ∞` and `A.toReal + x ≤ y`. -/
private theorem toReal_add_le {A : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : A + ENNReal.ofReal x ≤ ENNReal.ofReal y) : A ≠ ⊤ ∧ A.toReal + x ≤ y := by
  have hA : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h)
  refine ⟨hA, ?_⟩
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hx] at h
  exact (ENNReal.ofReal_le_ofReal_iff hy).1 h

private theorem one_sub_mul_le {εa' sτ τ C : ℝ} (h5 : (1 + C) * sτ ≤ εa') (hτs : τ ≤ sτ)
    (hC : 0 ≤ C) (hεa0 : 0 ≤ εa') (hs0 : 0 ≤ sτ) : (1 - εa') * (1 + sτ) ≤ 1 - C * τ := by
  have := mul_le_mul_of_nonneg_left hτs hC
  linarith [mul_nonneg hεa0 hs0]

/-- The real-variable core of the master inequality: `PV = 𝒫(V)`, `mV = M_∞(V)`,
`mX = M_∞(X)`, `Sg = Σ p_i^r`, `Ds = D_*`, `PR = 𝒫(R)`, `H = ℋ`, `G = G_*`, `PZ = 𝒫(4Z)`,
`Su = S`, `B = 𝔅`, `KJ = (K/J)^{2p}`, `TJ = (T/J)²`, `Ag = T/J²`, `rg = r`, `PX = 𝒫(X)`,
`Dist = 𝒟(X, R)`, `sτ = √τ`, `C₁ = 1/16 + C_p`. -/
private theorem master_real {PV mV mX Sg Ds PR H G PZ Pin Su B η τ δ8 KJ TJ Ag rg g c' CT Cz Cd
    Cp Cinv Dist PX εa' sτ : ℝ}
    (hPV : PV = Sg + Ds + PR)
    (hS : mV + c' * rg * G ≤
      Sg + Ds / 4 + 1 / 16 * η * H + 1 / 16 * τ * PR + CT * rg * TJ * B + mX)
    (hP : mX + η * H / 4 ≤ (1 + Cp * τ) * PR + 3 * PZ + Cp * δ8 * Su)
    (hviol : PV < mV)
    (hZ : PZ ≤ Cz * KJ * Pin + 1 * g ^ 2 * B)
    (hD : Dist ≤ Cd * τ * PR + 2 * PZ + Cd * δ8 * (Su + H))
    (hPX : |PX - PR| ≤ Dist)
    (hinv : B ≤ Cinv * Ag * G)
    (hPin : Pin ≤ Ds) (hSu : Su ≤ Ds) (hDs0 : 0 ≤ Ds) (hH0 : 0 ≤ H) (hG0 : 0 ≤ G) (hB0 : 0 ≤ B)
    (hPR0 : 0 ≤ PR) (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hδ8 : 0 ≤ δ8) (hKJ : 0 ≤ KJ) (hTJ : 0 ≤ TJ)
    (hrg : 0 < rg) (hc' : 0 < c') (hCT : 0 < CT) (hCz : 0 < Cz) (hCd : 0 < Cd) (hCp : 0 < Cp)
    (s1 : 3 * Cz * KJ + Cp * δ8 ≤ 1 / 4)
    (s2 : (CT * rg * TJ + 3 * g ^ 2) * (Cinv * Ag) ≤ c' / 2 * rg)
    (s3a : 4 * Cz * (1 / 16 + Cp) * KJ ≤ 1 / 4)
    (s3b : 16 * (1 / 16 + Cp) * g ^ 2 * Cinv * Ag ≤ c' * rg)
    (s3c : 2 * Cd * (1 / 16 + Cp) * δ8 ≤ 1 / 4)
    (s3d : 16 / 3 * Cd * (1 / 16 + Cp) * δ8 ≤ η / 4)
    (s4 : (Cd + 1) * τ ≤ sτ)
    (s5 : (1 - εa') * (1 + sτ) ≤ 1 - ((1 / 16 + Cp) / 3 + 1 / 16) * τ)
    (hεa : εa' ≤ 1) :
    0 < PR ∧ Dist ≤ sτ * PR ∧ (1 - εa') * PX ≤ mX := by
  have hC₁ : 0 < 1 / 16 + Cp := by positivity
  have t1 : 3 * Cz * KJ * Pin ≤ 3 * Cz * KJ * Ds := mul_le_mul_of_nonneg_left hPin (by positivity)
  have t2 : Cp * δ8 * Su ≤ Cp * δ8 * Ds := mul_le_mul_of_nonneg_left hSu (by positivity)
  have t3 : (3 * Cz * KJ + Cp * δ8) * Ds ≤ 1 / 4 * Ds := mul_le_mul_of_nonneg_right s1 hDs0
  have t4 : (CT * rg * TJ + 3 * g ^ 2) * B ≤ (CT * rg * TJ + 3 * g ^ 2) * (Cinv * Ag * G) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  have t5 : (CT * rg * TJ + 3 * g ^ 2) * (Cinv * Ag) * G ≤ c' / 2 * rg * G :=
    mul_le_mul_of_nonneg_right s2 hG0
  have hηH : 0 ≤ η * H := mul_nonneg hη hH0
  have hg2B : 0 ≤ g ^ 2 * B := by positivity
  have hrG : 0 ≤ c' * rg * G := by positivity
  have key : Ds / 2 + 3 / 16 * (η * H) + c' / 2 * rg * G < (1 / 16 + Cp) * τ * PR := by
    linarith
  have hPR : 0 < PR := by
    by_contra h
    push Not at h
    have : (1 / 16 + Cp) * τ * PR ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hDs : Ds ≤ 2 * ((1 / 16 + Cp) * τ * PR) := by linarith
  have hηH' : η * H ≤ 16 / 3 * ((1 / 16 + Cp) * τ * PR) := by linarith
  have hG' : c' * rg * G ≤ 2 * ((1 / 16 + Cp) * τ * PR) := by linarith
  have hτPR : 0 ≤ τ * PR := mul_nonneg hτ hPR0
  -- `𝒟(X, R) ≤ (C_d + 1) τ 𝒫(R)`
  have u1 : 2 * Cz * KJ * Pin ≤ 2 * Cz * KJ * (2 * ((1 / 16 + Cp) * τ * PR)) :=
    mul_le_mul_of_nonneg_left (hPin.trans hDs) (by positivity)
  have u1' : 4 * Cz * (1 / 16 + Cp) * KJ * (τ * PR) ≤ 1 / 4 * (τ * PR) :=
    mul_le_mul_of_nonneg_right s3a hτPR
  have u2 : 8 * (g ^ 2 * Cinv * Ag * G) ≤ τ * PR := by
    have h := (mul_le_mul_of_nonneg_right s3b hG0).trans hG'
    have h' : (1 / 16 + Cp) * (8 * (g ^ 2 * Cinv * Ag * G)) ≤ (1 / 16 + Cp) * (τ * PR) := by
      linarith
    exact le_of_mul_le_mul_left h' hC₁
  have u2' : g ^ 2 * B ≤ g ^ 2 * (Cinv * Ag * G) := mul_le_mul_of_nonneg_left hinv (sq_nonneg g)
  have u3 : Cd * δ8 * Su ≤ Cd * δ8 * (2 * ((1 / 16 + Cp) * τ * PR)) :=
    mul_le_mul_of_nonneg_left (hSu.trans hDs) (by positivity)
  have u3' : 2 * Cd * (1 / 16 + Cp) * δ8 * (τ * PR) ≤ 1 / 4 * (τ * PR) :=
    mul_le_mul_of_nonneg_right s3c hτPR
  have u4 : 4 * (Cd * δ8 * H) ≤ τ * PR := by
    have h := mul_le_mul_of_nonneg_right s3d hH0
    have h' : (1 / 16 + Cp) * (16 / 3 * (Cd * δ8 * H)) ≤ (1 / 16 + Cp) * (4 / 3 * (τ * PR)) := by
      linarith
    have := le_of_mul_le_mul_left h' hC₁
    linarith
  have hDist : Dist ≤ (Cd + 1) * τ * PR := by linarith
  have hDist' : Dist ≤ sτ * PR := hDist.trans (mul_le_mul_of_nonneg_right s4 hPR0)
  refine ⟨hPR, hDist', ?_⟩
  -- `M_∞(X) ≥ (1 - C₃ τ) 𝒫(R)` and `𝒫(X) ≤ (1 + √τ) 𝒫(R)`
  have hmX : (1 - ((1 / 16 + Cp) / 3 + 1 / 16) * τ) * PR ≤ mX := by linarith
  have hPX' : PX ≤ (1 + sτ) * PR := by linarith [(abs_le.1 hPX).2]
  calc (1 - εa') * PX ≤ (1 - εa') * ((1 + sτ) * PR) :=
        mul_le_mul_of_nonneg_left hPX' (by linarith)
    _ = (1 - εa') * (1 + sτ) * PR := by ring
    _ ≤ (1 - ((1 / 16 + Cp) / 3 + 1 / 16) * τ) * PR := mul_le_mul_of_nonneg_right s5 hPR0
    _ ≤ mX := hmX

/-- **Master inequality** (paper, lines 1977–1984), in the order of constants of Lemma
`spectral`. For a configuration satisfying the hypotheses of Section 7 with a boundary cost
`𝔅 ≤ C_inv (T/J²) G_*` and a violation `M_∞(V) > 𝒫(V)`: `𝒫(R) > 0`, and there is a bounded
compactly supported potential `X ≥ R` with `𝒟(X, R) ≤ √τ 𝒫(R)` and
`M_∞(X) ≥ (1 - εa) 𝒫(X)`. -/
theorem master : ∀ c : ℝ, 0 < c → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∃ c₀s : ℝ, 0 < c₀s ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s → ∀ Cinv : ℝ, 0 < Cinv →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Comparison.Config ι) (B : ℝ),
      cfg.Basic g → cfg.Hyp g c β ν c₀ → cfg.BoundaryBound g B →
      B ≤ Cinv * (Scales.T₀ g / Scales.J g ^ 2) * cfg.Gs g M →
      ENNReal.ofReal (price g cfg.V) < momentSum ⊤ g cfg.V →
      0 < price g (cfg.R g) ∧ ∃ X : Plane → ℝ, (∀ y, cfg.R g y ≤ X y) ∧ IsPot g X ∧
        BddAbove (Set.range X) ∧ HasCompactSupport X ∧
        priceDist g X (cfg.R g) ≤ Real.sqrt (Scales.τ g) * price g (cfg.R g) ∧
        ENNReal.ofReal ((1 - εa g) * price g X) ≤ momentSum ⊤ g X := by
  intro c hc
  obtain ⟨β₀, hβ₀, hspec⟩ := Comparison.spectral_target c hc
  refine ⟨β₀, hβ₀, fun β hβ hββ₀ => ?_⟩
  obtain ⟨ν₀, hν₀, hspec⟩ := hspec β hβ hββ₀
  refine ⟨ν₀, hν₀, fun ν hν hνν₀ => ?_⟩
  obtain ⟨CZ₀, hspec⟩ := hspec ν hν hνν₀
  have hCZ : 0 ≤ max CZ₀ 0 := le_max_right _ _
  obtain ⟨M₀, hspec⟩ := hspec (max CZ₀ 0) (le_max_left _ _)
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨c₀s₁, hc₀s₁, hspec⟩ := hspec M hM
  obtain ⟨Cp, hCp, hpx⟩ := Comparison.priceX Local.holeStatement
  obtain ⟨c₀s₂, hc₀s₂, hpx⟩ := hpx c hc
  refine ⟨min c₀s₁ c₀s₂, lt_min hc₀s₁ hc₀s₂, fun c₀ hc₀ hc₀s Cinv hCinv => ?_⟩
  obtain ⟨c', CT, hc', hCT, hspec⟩ := hspec c₀ hc₀ (hc₀s.trans (min_le_left _ _))
  obtain ⟨Cz, hCz, hz⟩ := Comparison.zcost c hc (max CZ₀ 0) hCZ
  obtain ⟨Cd, hCd, hdx⟩ := Comparison.distX
  set CZ := max CZ₀ 0 with hCZdef
  have hC₁ : 0 < 1 / 16 + Cp := by positivity
  -- the smallness conditions on the scales
  have e1 : ∀ᶠ g in 𝓝[>] 0, 3 * Cz * (Scales.K g / Scales.J g) ^ (2 * p g) +
      Cp * Scales.δ c₀ g ^ (1 / 8 : ℝ) ≤ 1 / 4 :=
    eventually_le_of_tendsto_zero (by
      simpa using (tendsto_KJ.const_mul (3 * Cz)).add ((tendsto_δ8 hc₀).const_mul Cp))
      (by norm_num)
  have e2 : ∀ᶠ g in 𝓝[>] 0, 2 * CT * Cinv *
      ((Scales.T₀ g / Scales.J g) ^ 2 * (Scales.T₀ g / Scales.J g ^ 2)) +
      3 * Cinv * (g * (Scales.T₀ g / Scales.J g ^ 2)) ≤ c' :=
    eventually_le_of_tendsto_zero (by
      simpa using (tendsto_TJ_mul_A.const_mul (2 * CT * Cinv)).add
        (tendsto_g_mul_A.const_mul (3 * Cinv))) hc'
  have e3a : ∀ᶠ g in 𝓝[>] 0,
      4 * Cz * (1 / 16 + Cp) * (Scales.K g / Scales.J g) ^ (2 * p g) ≤ 1 / 4 :=
    eventually_le_of_tendsto_zero (by simpa using tendsto_KJ.const_mul (4 * Cz * (1 / 16 + Cp)))
      (by norm_num)
  have e3b : ∀ᶠ g in 𝓝[>] 0,
      8 * (1 / 16 + Cp) * Cinv * (g * (Scales.T₀ g / Scales.J g ^ 2)) ≤ c' :=
    eventually_le_of_tendsto_zero (by
      simpa using tendsto_g_mul_A.const_mul (8 * (1 / 16 + Cp) * Cinv)) hc'
  have e3c : ∀ᶠ g in 𝓝[>] 0, 2 * Cd * (1 / 16 + Cp) * Scales.δ c₀ g ^ (1 / 8 : ℝ) ≤ 1 / 4 :=
    eventually_le_of_tendsto_zero (by
      simpa using (tendsto_δ8 hc₀).const_mul (2 * Cd * (1 / 16 + Cp))) (by norm_num)
  have e3d := eventually_δ8_le_mul_η hc₀ (ε := 3 / (64 * Cd * (1 / 16 + Cp))) (by positivity)
  have e4 : ∀ᶠ g in 𝓝[>] 0, (Cd + 1) * Real.sqrt (Scales.τ g) ≤ 1 :=
    eventually_le_of_tendsto_zero (by simpa using tendsto_sqrt_τ.const_mul (Cd + 1)) one_pos
  have e5 := eventually_sqrt_τ_le_εa (C := (1 / 16 + Cp) / 3 + 1 / 16) (by positivity)
  filter_upwards [hspec (1 / 16) (by norm_num), hz β ν c₀ hc₀ 2 1 one_pos,
    hdx c β ν c₀ CZ hc hc₀ hCZ, hpx β ν c₀ CZ hc₀ (hc₀s.trans (min_le_right _ _)) hCZ,
    Comparison.Config.eventually_X c₀ CZ hc₀ hCZ, e1, e2, e3a, e3b, e3c, e3d, e4, e5,
    self_mem_nhdsWithin]
    with g hS hZ hD hP hX e1 e2 e3a e3b e3c e3d e4 e5 (hg : 0 < g) ι _ cfg B hb hh hbd hinv hviol
  obtain ⟨-, hRX, hXpot, hXbdd, hXcpt⟩ := hX ι cfg c β ν hb hh
  have hS := hS ι cfg B hb hh hbd
  have hZ := hZ ι cfg B hb hh hbd
  have hD := hD ι cfg hb hh
  have hP := hP ι cfg hb hh
  -- nonnegativity
  have hB0 : 0 ≤ B := by
    refine le_trans (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => ?_)) hbd
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hb.t_pos i).le _) (Real.exp_pos _).le
    · exact le_rfl
  have hZ0 : ∀ y, 0 ≤ 4 * cfg.Z g CZ y := fun y => by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      Set.indicator_nonneg (fun y _ => ?_) y)
    refine add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hCZ (sq_nonneg _))
      (mass_nonneg (cfg.D_nonneg g j))) (by positivity)) ?_
    split_ifs
    · positivity
    · exact le_rfl
  have hPZ0 : 0 ≤ price g (fun y => 4 * cfg.Z g CZ y) := price_nonneg hZ0
  have hPR0 : 0 ≤ price g (cfg.R g) := price_nonneg (cfg.R_nonneg g)
  have hSu0 := cfg.surplus_nonneg g hg hb
  have hDs0 := cfg.Dstar_nonneg g hg hb
  have hH0 := cfg.HH_nonneg g
  have hG0 := cfg.Gs_nonneg g hg.le M
  have hτ0 : 0 ≤ Scales.τ g := (Real.exp_pos _).le
  have hη0 : 0 ≤ Scales.η c₀ g := Real.rpow_nonneg (Real.exp_pos _).le _
  have hδ80 : 0 ≤ Scales.δ c₀ g ^ (1 / 8 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
  have hKJ0 : 0 ≤ (Scales.K g / Scales.J g) ^ (2 * p g) :=
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hg.le _) (Real.rpow_nonneg hg.le _)) _
  have hTJ0 : 0 ≤ (Scales.T₀ g / Scales.J g) ^ 2 := sq_nonneg _
  have hAg0 : 0 ≤ Scales.T₀ g / Scales.J g ^ 2 :=
    div_nonneg (Real.rpow_nonneg hg.le _) (sq_nonneg _)
  have hr : r g = 2 * g := rfl
  have hrg : 0 < r g := by rw [hr]; positivity
  have hsum : 0 ≤ ∑ i, cfg.pl g i ^ r g :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (cfg.pl_nonneg g i) _
  -- from `[0, ∞]` to `ℝ`
  obtain ⟨hXfin, hP⟩ := toReal_add_le (by positivity) (by positivity) hP
  rw [← ENNReal.ofReal_toReal hXfin, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
    at hS
  obtain ⟨hVfin, hS⟩ := toReal_add_le (by positivity) (by positivity) hS
  rw [← ENNReal.ofReal_toReal hVfin, ENNReal.ofReal_lt_ofReal_iff'] at hviol
  -- the scale conditions at `g`
  have s2 : (CT * r g * (Scales.T₀ g / Scales.J g) ^ 2 + 3 * g ^ 2) *
      (Cinv * (Scales.T₀ g / Scales.J g ^ 2)) ≤ c' / 2 * r g :=
    calc _ = g * (2 * CT * Cinv * ((Scales.T₀ g / Scales.J g) ^ 2 *
          (Scales.T₀ g / Scales.J g ^ 2)) + 3 * Cinv * (g * (Scales.T₀ g / Scales.J g ^ 2))) := by
          rw [hr]; ring
      _ ≤ g * c' := mul_le_mul_of_nonneg_left e2 hg.le
      _ = c' / 2 * r g := by rw [hr]; ring
  have s3b : 16 * (1 / 16 + Cp) * g ^ 2 * Cinv * (Scales.T₀ g / Scales.J g ^ 2) ≤ c' * r g :=
    calc _ = 2 * g * (8 * (1 / 16 + Cp) * Cinv * (g * (Scales.T₀ g / Scales.J g ^ 2))) := by ring
      _ ≤ 2 * g * c' := mul_le_mul_of_nonneg_left e3b (by positivity)
      _ = c' * r g := by rw [hr]; ring
  have s3d : 16 / 3 * Cd * (1 / 16 + Cp) * Scales.δ c₀ g ^ (1 / 8 : ℝ) ≤ Scales.η c₀ g / 4 :=
    calc _ ≤ 16 / 3 * Cd * (1 / 16 + Cp) * (3 / (64 * Cd * (1 / 16 + Cp)) * Scales.η c₀ g) :=
          mul_le_mul_of_nonneg_left e3d (by positivity)
      _ = Scales.η c₀ g / 4 := by field_simp; ring
  have hsτ0 := Real.sqrt_nonneg (Scales.τ g)
  have hττ : Scales.τ g = Real.sqrt (Scales.τ g) * Real.sqrt (Scales.τ g) :=
    (Real.mul_self_sqrt hτ0).symm
  have s4 : (Cd + 1) * Scales.τ g ≤ Real.sqrt (Scales.τ g) :=
    calc (Cd + 1) * Scales.τ g = (Cd + 1) * Real.sqrt (Scales.τ g) * Real.sqrt (Scales.τ g) := by
          rw [mul_assoc, ← hττ]
      _ ≤ 1 * Real.sqrt (Scales.τ g) := mul_le_mul_of_nonneg_right e4 hsτ0
      _ = Real.sqrt (Scales.τ g) := one_mul _
  have hsτ1 : Real.sqrt (Scales.τ g) ≤ 1 :=
    (le_mul_of_one_le_left hsτ0 (by linarith)).trans e4
  have hεa0 : 0 ≤ εa g := (Real.exp_pos _).le
  have hεa1 : εa g ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (add_nonneg
    (Real.rpow_nonneg hg.le _) (Real.rpow_nonneg hg.le _)))
  have s5 : (1 - εa g) * (1 + Real.sqrt (Scales.τ g)) ≤
      1 - ((1 / 16 + Cp) / 3 + 1 / 16) * Scales.τ g := by
    refine one_sub_mul_le e5 ?_ (by positivity) hεa0 hsτ0
    calc Scales.τ g = Real.sqrt (Scales.τ g) * Real.sqrt (Scales.τ g) := hττ
      _ ≤ Real.sqrt (Scales.τ g) := mul_le_of_le_one_left hsτ0 hsτ1
  -- the potential `X`
  have hRm : Measurable (cfg.R g) := by
    refine Measurable.indicator ?_ (MeasurableSet.compl (MeasurableSet.iUnion fun i =>
      (hb.core_meas i).union (hb.inner_meas i)))
    refine (hb.V_meas.sub (Measurable.iSup fun i => ?_)).max measurable_const
    unfold Comparison.profile
    fun_prop
  have hRpot : IsPot g (cfg.R g) := hXpot.of_le hRm (cfg.R_nonneg g) hRX
  have hPX := abs_price_sub_le_priceDist hg hXpot.nonneg hXpot.memLp hRpot.nonneg hRpot.memLp
  obtain ⟨hPR, hDist, hmX⟩ := master_real (cfg.price_V_eq g) hS hP hviol.1 hZ hD hPX hinv
    (cfg.Pin_le_Dstar g hg hb) (cfg.surplus_le_Dstar g hg hb) hDs0 hH0 hG0 hB0 hPR0 hη0 hτ0
    hδ80 hKJ0 hTJ0 hrg hc' hCT hCz hCd hCp e1 s2 e3a s3b e3c s3d s4 s5 hεa1
  refine ⟨hPR, cfg.X g c₀ CZ, hRX, hXpot, hXbdd, hXcpt, hDist, ?_⟩
  rw [← ENNReal.ofReal_toReal hXfin]
  exact ENNReal.ofReal_le_ofReal hmX

end LTSmallExp.Selection
