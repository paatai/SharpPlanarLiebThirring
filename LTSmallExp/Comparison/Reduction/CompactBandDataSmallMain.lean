import LTSmallExp.Comparison.Reduction.BandSmallNorms
import LTSmallExp.Comparison.Reduction.BandSmallAux
import LTSmallExp.Comparison.Reduction.CompactBandDataSmallHyp
import LTSmallExp.Comparison.Reduction.CompactBandDataSmall
import LTSmallExp.Comparison.ExtPacking

/-!
# Section 9: smallness of the band data of a compact configuration

(paper, lines 1576–1600, 1794.) The bands of a compact configuration satisfy
`BandSites.SmallHyp` with `d = d₀'`, `R = R' = K/2` and no tails
(`CompactConfig.eventually_bandSites_smallHyp`), so the norm bounds of `Q`, `NᵀN` and `PᵀP` are
`O(e^{−K/64})`, `O(e^{−K/64})` and `O(e^{−K/16})`. (fastF) gives `‖F‖ ≤ Cg^{−C}λ` with
`λ = g^M`, (cubes) gives `‖𝒰ᵀ𝒰‖ ≤ Cg^{−C}`, made small by the factor `C_J e^{−c_J K}` with
`c_J > 0`, and there are no inner weights. Since `K = g^{−.039}`, each `e^{−bK}` is smaller than
any power of `g`, while `d = g^{.03}`; with `M ≥ C + 1` each term of `J₀` is at most `d/(4C_s)`.
-/

open MeasureTheory Set Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Comparison

/-- The spectral norm of a sum of five matrices. -/
theorem specNorm_add_five_le {N : ℕ} (A B C D E : Matrix (Fin N) (Fin N) ℂ) :
    specNorm (A + B + C + D + E) ≤
      specNorm A + specNorm B + specNorm C + specNorm D + specNorm E := by
  have h1 := specNorm_add_le (A + B + C + D) E
  have h2 := specNorm_add_le (A + B + C) D
  have h3 := specNorm_add_le (A + B) C
  have h4 := specNorm_add_le A B
  linarith

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- **The norm of `J₀`** (line 1585), by the triangle inequality. -/
theorem specNorm_J₀m_le (lam : ℝ) (κc : BandConsts) (z : ℂ) :
    specNorm (S.J₀m lam κc z) ≤ 2 * Real.pi * specNorm (S.Fm lam κc z) +
      |κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g))| * specNorm (S.UtU κc z) +
      |κc.CJ| * specNorm (S.NtN κc z) + |κc.CJ / Scales.d₀' S.g| * specNorm (S.PtP κc z) +
      |κc.CI| * specNorm (diagonal fun k => (S.innerW (S.site k) : ℂ)) := by
  have h := specNorm_add_five_le (-((2 * Real.pi : ℝ) : ℂ) • S.Fm lam κc z)
    (((κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) : ℝ) : ℂ) • S.UtU κc z)
    ((κc.CJ : ℂ) • S.NtN κc z) (((κc.CJ / Scales.d₀' S.g : ℝ) : ℂ) • S.PtP κc z)
    ((κc.CI : ℂ) • diagonal fun k => (S.innerW (S.site k) : ℂ))
  have hF := BandSmall.specNorm_smul_le (-((2 * Real.pi : ℝ) : ℂ)) (S.Fm lam κc z)
  have hU := BandSmall.specNorm_smul_le
    (((κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) : ℝ) : ℂ)) (S.UtU κc z)
  have hN := BandSmall.specNorm_smul_le (κc.CJ : ℂ) (S.NtN κc z)
  have hP := BandSmall.specNorm_smul_le (((κc.CJ / Scales.d₀' S.g : ℝ) : ℂ)) (S.PtP κc z)
  have hI := BandSmall.specNorm_smul_le (κc.CI : ℂ)
    (diagonal fun k => (S.innerW (S.site k) : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hF
  rw [Complex.norm_real, Real.norm_eq_abs] at hU
  rw [Complex.norm_real, Real.norm_eq_abs] at hN
  rw [Complex.norm_real, Real.norm_eq_abs] at hP
  rw [Complex.norm_real, Real.norm_eq_abs] at hI
  rw [J₀m]
  linarith

end BandSites

namespace BandSmall

/-- The norm bound of `Q` with `R = K/2`: at most `C C_ξ² · 18 · 17³ · e^{−K/64}` for `K ≥ 4`. -/
theorem Q_term_le {K CQ Cξ : ℝ} (hK : 4 ≤ K) (hCQ : 0 ≤ CQ) :
    CQ * Cξ ^ 2 * (Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3)) ≤
      CQ * Cξ ^ 2 * (18 * 17 ^ 3) * Real.exp (-(1 / 64 * K)) := by
  have hK0 : 0 < K := by linarith
  have h1 : 1 + 32 / (K / 2) ≤ 17 := by
    have : 32 / (K / 2) ≤ 16 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have he : Real.exp (-(K / 2 / 32)) = Real.exp (-(1 / 64 * K)) := by
    congr 1
    ring
  rw [he]
  calc CQ * Cξ ^ 2 * (Real.exp (-(1 / 64 * K)) * (18 * (1 + 32 / (K / 2)) ^ 3))
      ≤ CQ * Cξ ^ 2 * (Real.exp (-(1 / 64 * K)) * (18 * 17 ^ 3)) := by gcongr
    _ = _ := by ring

/-- The norm bound of `NᵀN` with `R = K/2`: at most `C C_ξ² (18 · 33³)² e^{−K/64}` for
`K ≥ 4`. -/
theorem N_term_le {K CN Cξ : ℝ} (hK : 4 ≤ K) (hCN : 0 ≤ CN) :
    CN * Cξ ^ 2 * (Real.exp (-(K / 2 / 64)) * (18 * (1 + 64 / (K / 2)) ^ 3)) ^ 2 ≤
      CN * Cξ ^ 2 * (18 * 33 ^ 3) ^ 2 * Real.exp (-(1 / 64 * K)) := by
  have hK0 : 0 < K := by linarith
  have h1 : 1 + 64 / (K / 2) ≤ 33 := by
    have : 64 / (K / 2) ≤ 32 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have he : Real.exp (-(K / 2 / 64)) ^ 2 = Real.exp (-(1 / 64 * K)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc CN * Cξ ^ 2 * (Real.exp (-(K / 2 / 64)) * (18 * (1 + 64 / (K / 2)) ^ 3)) ^ 2
      = CN * Cξ ^ 2 * (Real.exp (-(K / 2 / 64)) ^ 2 * (18 * (1 + 64 / (K / 2)) ^ 3) ^ 2) := by
        ring
    _ = CN * Cξ ^ 2 * (Real.exp (-(1 / 64 * K)) * (18 * (1 + 64 / (K / 2)) ^ 3) ^ 2) := by
        rw [he]
    _ ≤ CN * Cξ ^ 2 * (Real.exp (-(1 / 64 * K)) * (18 * 33 ^ 3) ^ 2) := by gcongr
    _ = _ := by ring

/-- The norm bound of `PᵀP` with `R = R' = K/2` and no tails: at most
`C C_ξ² · 18 · 9³ · 18 · 17³ · e^{−K/16}` for `K ≥ 4`. -/
theorem P_term_le {K CP Cξ : ℝ} (hK : 4 ≤ K) (hCP : 0 ≤ CP) :
    CP * Cξ ^ 2 * (0 * (1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3)) +
      Real.exp (-(K / 2 / 16)) * (18 * (1 + 16 / (K / 2)) ^ 3) *
        (Real.exp (-(K / 2 / 16)) * (18 * 17 ^ 3))) ≤
      CP * Cξ ^ 2 * (18 * 9 ^ 3 * (18 * 17 ^ 3)) * Real.exp (-(1 / 16 * K)) := by
  have hK0 : 0 < K := by linarith
  have h1 : 1 + 16 / (K / 2) ≤ 9 := by
    have : 16 / (K / 2) ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have he : Real.exp (-(K / 2 / 16)) * Real.exp (-(K / 2 / 16)) = Real.exp (-(1 / 16 * K)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc CP * Cξ ^ 2 * (0 * (1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3)) +
        Real.exp (-(K / 2 / 16)) * (18 * (1 + 16 / (K / 2)) ^ 3) *
          (Real.exp (-(K / 2 / 16)) * (18 * 17 ^ 3)))
      = CP * Cξ ^ 2 * (Real.exp (-(K / 2 / 16)) * Real.exp (-(K / 2 / 16)) *
          (18 * (1 + 16 / (K / 2)) ^ 3) * (18 * 17 ^ 3)) := by ring
    _ = CP * Cξ ^ 2 * (Real.exp (-(1 / 16 * K)) * (18 * (1 + 16 / (K / 2)) ^ 3) *
          (18 * 17 ^ 3)) := by rw [he]
    _ ≤ CP * Cξ ^ 2 * (Real.exp (-(1 / 16 * K)) * (18 * 9 ^ 3) * (18 * 17 ^ 3)) := by gcongr
    _ = _ := by ring

/-- `e^{−bK} ≤ εg^s` for small `g`. -/
theorem eventually_exp_neg_mul_K_le (s : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(b * Scales.K g)) ≤ ε * g ^ s := by
  filter_upwards [(tendsto_rpow_mul_exp_neg_rpow (-s)
      (by norm_num : (0 : ℝ) < 39 / 1000) hb).eventually (ge_mem_nhds hε),
    self_mem_nhdsWithin] with g h hg
  have hg : 0 < g := hg
  have hgs : 0 < g ^ s := Real.rpow_pos_of_pos hg s
  rw [Real.rpow_neg hg.le, inv_mul_le_iff₀ hgs] at h
  rw [Scales.K]
  linarith [mul_comm (g ^ s) ε]

/-- `B ε d ≤ d/c` for `ε = 1/(c(y + 1))` and `0 ≤ B ≤ y`. -/
theorem mul_eps_le {B y d c : ℝ} (hB : 0 ≤ B) (hBy : B ≤ y) (hc : 0 < c) (hd : 0 ≤ d) :
    B * (1 / (c * (y + 1)) * d) ≤ d / c := by
  have hpos : 0 < c * (y + 1) := by nlinarith
  have e : B * (1 / (c * (y + 1)) * d) = B * d / (c * (y + 1)) := by ring
  rw [e, div_le_div_iff₀ hpos hc]
  nlinarith [mul_nonneg (mul_nonneg hd hc.le) (by linarith : 0 ≤ y + 1 - B)]

end BandSmall

open BandSmall in
/-- **Smallness of the band data of a compact configuration** (lines 1576–1600, 1794), from
(fastF) and (cubes) for compact configurations. -/
theorem CompactConfig.bandData_small_of (hF : CompactFastFStatement)
    (hU : CompactCubesStatement) :
    ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → 0 < κc.cJ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ g₀ Kc Cs : ℝ, 0 < g₀ → 0 < Cs → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ n : ℤ, (cc.bandData g M κc n).Small g₀ Kc Cs := by
  intro β ν hβ hν hν2 κc hρ hρ1 hcξ hCξ hcJ
  obtain ⟨CF, hCF, hF'⟩ := hF β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨CU, hCU, hU'⟩ := hU β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨CQ, hCQ, hQn⟩ := exists_specNorm_Qm_le
  obtain ⟨CN, hCN, hNn⟩ := exists_specNorm_NtN_le
  obtain ⟨CP, hCP, hPn⟩ := exists_specNorm_PtP_le
  refine ⟨CF + 1, fun M hM g₀ Kc Cs hg₀ hCs => ?_⟩
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨BQ, hBQ⟩ : ∃ B : ℝ, B = CQ * κc.Cξ ^ 2 * (18 * 17 ^ 3) := ⟨_, rfl⟩
  obtain ⟨BN, hBN⟩ : ∃ B : ℝ, B = |κc.CJ| * (CN * κc.Cξ ^ 2 * (18 * 33 ^ 3) ^ 2) := ⟨_, rfl⟩
  obtain ⟨BP, hBP⟩ : ∃ B : ℝ, B = |κc.CJ| * (CP * κc.Cξ ^ 2 * (18 * 9 ^ 3 * (18 * 17 ^ 3))) :=
    ⟨_, rfl⟩
  obtain ⟨BU, hBU⟩ : ∃ B : ℝ, B = |κc.CJ| * CU := ⟨_, rfl⟩
  have hBQ0 : 0 ≤ BQ := by rw [hBQ]; positivity
  have hBN0 : 0 ≤ BN := by rw [hBN]; positivity
  have hBP0 : 0 ≤ BP := by rw [hBP]; positivity
  have hBU0 : 0 ≤ BU := by rw [hBU]; positivity
  have hpow : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (970 / 1000 : ℝ) ≤ 1 / (8 * Real.pi * CF * Cs) :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 970 / 1000)).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [hF' ν M hν hν2 hM1, hU' ν hν hν2,
    CompactConfig.eventually_bandSites_smallHyp β ν hβ hν2 κc hρ,
    tendsto_K.eventually_ge_atTop 4,
    BandSiteFacts.eventually_d₀'_le (by norm_num : (0 : ℝ) < 1 / 10),
    eventually_mul_one_add_log_le_K Kc,
    eventually_exp_neg_mul_K_le (30 / 1000) (by norm_num : (0 : ℝ) < 1 / 64)
      (show 0 < 1 / (4 * Cs * (BQ + BN + 1)) by positivity),
    eventually_exp_neg_mul_K_le (30 / 1000 + 30 / 1000) (by norm_num : (0 : ℝ) < 1 / 16)
      (show 0 < 1 / (4 * Cs * (BP + 1)) by positivity),
    eventually_exp_neg_mul_K_le (CU + 30 / 1000) hcJ
      (show 0 < 1 / (4 * Cs * (BU + 1)) by positivity),
    hpow, Ioo_mem_nhdsGT (lt_min hg₀ one_pos)]
    with g hFg hUg hSH hK4 hd10 hKge h64 h16 hJ hpow hgI
  obtain ⟨hg, hg1⟩ := hgI
  have hgg₀ : g ≤ g₀ := hg1.le.trans (min_le_left _ _)
  have hg1' : g ≤ 1 := hg1.le.trans (min_le_right _ _)
  have hd : 0 < Scales.d₀' g := Real.rpow_pos_of_pos hg _
  have hdg : Scales.d₀' g = g ^ (30 / 1000 : ℝ) := rfl
  have h4d : Scales.d₀' g / (4 * Cs) ≤ Scales.d₀' g / Cs := by
    rw [div_le_div_iff₀ (by positivity) hCs]
    nlinarith
  have nQ : BQ * Real.exp (-(1 / 64 * Scales.K g)) ≤ Scales.d₀' g / Cs :=
    calc BQ * Real.exp (-(1 / 64 * Scales.K g))
        ≤ BQ * (1 / (4 * Cs * (BQ + BN + 1)) * Scales.d₀' g) :=
          mul_le_mul_of_nonneg_left (by rw [hdg]; exact h64) hBQ0
      _ ≤ Scales.d₀' g / (4 * Cs) := mul_eps_le hBQ0 (by linarith) (by positivity) hd.le
      _ ≤ Scales.d₀' g / Cs := h4d
  have nN : BN * Real.exp (-(1 / 64 * Scales.K g)) ≤ Scales.d₀' g / (4 * Cs) :=
    (mul_le_mul_of_nonneg_left (by rw [hdg]; exact h64) hBN0).trans
      (mul_eps_le hBN0 (by linarith) (by positivity) hd.le)
  have nP : BP / Scales.d₀' g * Real.exp (-(1 / 16 * Scales.K g)) ≤
      Scales.d₀' g / (4 * Cs) := by
    have h2 : g ^ (30 / 1000 + 30 / 1000 : ℝ) = Scales.d₀' g * Scales.d₀' g := by
      rw [Real.rpow_add hg, hdg]
    calc BP / Scales.d₀' g * Real.exp (-(1 / 16 * Scales.K g))
        ≤ BP / Scales.d₀' g * (1 / (4 * Cs * (BP + 1)) * (Scales.d₀' g * Scales.d₀' g)) :=
          mul_le_mul_of_nonneg_left (by rw [← h2]; exact h16) (by positivity)
      _ = BP * (1 / (4 * Cs * (BP + 1)) * Scales.d₀' g) := by
          field_simp
      _ ≤ Scales.d₀' g / (4 * Cs) := mul_eps_le hBP0 le_rfl (by positivity) hd.le
  have nU : BU * g ^ (-CU) * Real.exp (-(κc.cJ * Scales.K g)) ≤ Scales.d₀' g / (4 * Cs) := by
    have h2 : g ^ (-CU) * g ^ (CU + 30 / 1000) = Scales.d₀' g := by
      rw [← Real.rpow_add hg, hdg]
      congr 1
      ring
    calc BU * g ^ (-CU) * Real.exp (-(κc.cJ * Scales.K g))
        ≤ BU * g ^ (-CU) * (1 / (4 * Cs * (BU + 1)) * g ^ (CU + 30 / 1000)) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = BU * (1 / (4 * Cs * (BU + 1)) * (g ^ (-CU) * g ^ (CU + 30 / 1000))) := by ring
      _ = BU * (1 / (4 * Cs * (BU + 1)) * Scales.d₀' g) := by rw [h2]
      _ ≤ Scales.d₀' g / (4 * Cs) := mul_eps_le hBU0 le_rfl (by positivity) hd.le
  have nF : 2 * Real.pi * (CF * g ^ (-CF) * g ^ M) ≤ Scales.d₀' g / (4 * Cs) := by
    have h1 : g ^ (-CF) * g ^ M ≤ g := by
      rw [← Real.rpow_add hg]
      calc g ^ (-CF + M) ≤ g ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hg hg1' (by linarith)
        _ = g := Real.rpow_one g
    have h2 : g ^ (970 / 1000 : ℝ) * Scales.d₀' g = g := by
      rw [hdg, ← Real.rpow_add hg]
      norm_num
    have h3 : 2 * Real.pi * CF * g ^ (970 / 1000 : ℝ) ≤ 1 / (4 * Cs) :=
      calc 2 * Real.pi * CF * g ^ (970 / 1000 : ℝ)
          ≤ 2 * Real.pi * CF * (1 / (8 * Real.pi * CF * Cs)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 1 / (4 * Cs) := by
            field_simp
            ring
    calc 2 * Real.pi * (CF * g ^ (-CF) * g ^ M)
        = 2 * Real.pi * CF * (g ^ (-CF) * g ^ M) := by ring
      _ ≤ 2 * Real.pi * CF * g := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Real.pi * CF * g ^ (970 / 1000 : ℝ) * Scales.d₀' g := by
          rw [mul_assoc (2 * Real.pi * CF), h2]
      _ ≤ 1 / (4 * Cs) * Scales.d₀' g := mul_le_mul_of_nonneg_right h3 hd.le
      _ = Scales.d₀' g / (4 * Cs) := by ring
  intro ι _ cc hh hsv n
  have hSm := hSH ι cc hh hsv n
  refine ⟨hgg₀, hKge, fun z hz => ?_, fun z hz => ?_⟩
  · have hQ1 := hQn ι (cc.bandSites g n) κc _ _ _ _ hSm hCξ.le hd10 (by linarith) z hz
    exact hQ1.trans ((Q_term_le hK4 hCQ.le).trans (by rw [← hBQ]; exact nQ))
  · have hJ0 : specNorm ((cc.bandSites g n).J₀m (g ^ M) κc z) ≤
        2 * Real.pi * specNorm ((cc.bandSites g n).Fm (g ^ M) κc z) +
        |κc.CJ * Real.exp (-(κc.cJ * Scales.K g))| * specNorm ((cc.bandSites g n).UtU κc z) +
        |κc.CJ| * specNorm ((cc.bandSites g n).NtN κc z) +
        |κc.CJ / Scales.d₀' g| * specNorm ((cc.bandSites g n).PtP κc z) +
        |κc.CI| * specNorm (diagonal fun k =>
          ((cc.bandSites g n).innerW ((cc.bandSites g n).site k) : ℂ)) :=
      (cc.bandSites g n).specNorm_J₀m_le (g ^ M) κc z
    have hF1 := (hFg ι cc hh hsv n z hz).1
    have hU1 := ((hUg ι cc hh hsv n).1 z hz).1
    have hN1 := hNn ι (cc.bandSites g n) κc _ _ _ _ hSm hCξ.le hd10 (by linarith) z hz
    have hP1 := hPn ι (cc.bandSites g n) κc _ _ _ _ hSm hCξ.le hd10 (by linarith)
      (by linarith) le_rfl z hz
    have hI1 : specNorm (diagonal fun k =>
        ((cc.bandSites g n).innerW ((cc.bandSites g n).site k) : ℂ)) ≤ 0 :=
      specNorm_diagonal_le le_rfl fun k => by
        show ‖(((0 : ι → ℝ) ((cc.bandSites g n).site k) : ℝ) : ℂ)‖ ≤ 0
        simp
    have t1 : 2 * Real.pi * specNorm ((cc.bandSites g n).Fm (g ^ M) κc z) ≤
        Scales.d₀' g / (4 * Cs) :=
      (mul_le_mul_of_nonneg_left hF1 (by positivity)).trans nF
    have t2 : |κc.CJ * Real.exp (-(κc.cJ * Scales.K g))| *
        specNorm ((cc.bandSites g n).UtU κc z) ≤ Scales.d₀' g / (4 * Cs) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |κc.CJ| * Real.exp (-(κc.cJ * Scales.K g)) * specNorm ((cc.bandSites g n).UtU κc z)
          ≤ |κc.CJ| * Real.exp (-(κc.cJ * Scales.K g)) * (CU * g ^ (-CU)) :=
            mul_le_mul_of_nonneg_left hU1 (by positivity)
        _ = BU * g ^ (-CU) * Real.exp (-(κc.cJ * Scales.K g)) := by rw [hBU]; ring
        _ ≤ _ := nU
    have t3 : |κc.CJ| * specNorm ((cc.bandSites g n).NtN κc z) ≤ Scales.d₀' g / (4 * Cs) :=
      calc |κc.CJ| * specNorm ((cc.bandSites g n).NtN κc z)
          ≤ |κc.CJ| * (CN * κc.Cξ ^ 2 * (18 * 33 ^ 3) ^ 2 *
              Real.exp (-(1 / 64 * Scales.K g))) :=
            mul_le_mul_of_nonneg_left (hN1.trans (N_term_le hK4 hCN.le)) (abs_nonneg _)
        _ = BN * Real.exp (-(1 / 64 * Scales.K g)) := by rw [hBN]; ring
        _ ≤ _ := nN
    have t4 : |κc.CJ / Scales.d₀' g| * specNorm ((cc.bandSites g n).PtP κc z) ≤
        Scales.d₀' g / (4 * Cs) := by
      rw [abs_div, abs_of_pos hd]
      calc |κc.CJ| / Scales.d₀' g * specNorm ((cc.bandSites g n).PtP κc z)
          ≤ |κc.CJ| / Scales.d₀' g * (CP * κc.Cξ ^ 2 * (18 * 9 ^ 3 * (18 * 17 ^ 3)) *
              Real.exp (-(1 / 16 * Scales.K g))) :=
            mul_le_mul_of_nonneg_left (hP1.trans (P_term_le hK4 hCP.le)) (by positivity)
        _ = BP / Scales.d₀' g * Real.exp (-(1 / 16 * Scales.K g)) := by rw [hBP]; ring
        _ ≤ _ := nP
    have t5 : |κc.CI| * specNorm (diagonal fun k =>
        ((cc.bandSites g n).innerW ((cc.bandSites g n).site k) : ℂ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hI1
    have e4 : Scales.d₀' g / (4 * Cs) * 4 = Scales.d₀' g / Cs := by
      field_simp
    show specNorm ((cc.bandSites g n).J₀m (g ^ M) κc z) ≤ Scales.d₀' g / Cs
    linarith only [hJ0, t1, t2, t3, t4, t5, e4]

end LTSmallExp.Comparison
