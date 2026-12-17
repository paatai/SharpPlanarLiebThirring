import LTSmallExp.Comparison.TraceExp.AssemblyCoreDefs
import LTSmallExp.Comparison.TraceExp.AssemblyBand
import LTSmallExp.Comparison.TraceExp.AssemblySum
import LTSmallExp.Selection.Asymp

/-!
# Section 10: the remainder of one band in the summation over the bands

(paper, lines 1853–1865.) `AssemblyCore.band_le`: for a family of bands with
`AssemblyCore.Inputs`, the trace remainder of the band `n` is at most
`C(n_exc + Σ|A'_i|) − πc_Fλ Σ_i w(z_i)e_{iℓ} + Σ_{k<l}(w Re(Q_kl Q_lk))[z_k, z_l] +
C(1 + T)Σ_i(b_i + ch_i) + (2C_I + 1)Σ_i I_i + Cd^{−7} off_n + Cg^{−C_F}d^{−5}λ^{3/2}Σ_i e_{iℓ} +
Ce^{−c₂K}Σ_i(b_i + cb_i)`, where `off_n` is the band term of (offsum) and `ch_i`, `cb_i` are the
suprema of the right side of (col) on `ℛ_i` and on the band rectangle.

## Proof
`RealFormData.traceRem_le_band` with `Sq = off_n`, `J3` from `BandSites.schattenPow_J₀m_le`,
(fastF), (cubes) and (offsum), and `cb_i`, `ch_i`, finite by (oneside) and its full version.
* The diagonal of `J₀` (`AssemblyCore.diag_le`): at a mark with `w(z_i) ≠ 0`, `|z_i| ≤ 11d/20`,
  `−2π Re F_ii ≤ −2πc_Fλe_{iℓ} + 2πC_Fλb_i`, and `Ce^{−cK} Re(𝒰ᵀ𝒰)_ii ≤ πc_Fλe_{iℓ}` once
  `Ce^{−cK}C_F g^{−C_F} ≤ πc_Fλ`; `0 ≤ w ≤ 2`. Only the marks with `|z_i| ≤ 11d/20` enter, so
  the diagonal of `PᵀP` is needed only there, as in the band term of (offsum).
* `|A'_i| ≤ C₁e^{−(c₁−ε')K}` (`m_i ≥ 0`), so `|A'_i|^{3/2} ≤ (C₁e^{−(c₁−ε')K})^{1/2}|A'_i|`;
  `I_i^{3/2} ≤ e^{−c_iJ/2} I_i`; `x^{3/2} ≤ 1 + x²`.
* The powers `d^{−5}`, `g^{−C_F}` are beaten by `e^{−cK}` and `e^{−cJ}`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)
open LTFixedRank.Exps (r)

namespace AssemblyCore

/-! ### Real and extended real inequalities -/

theorem ne_top_of_tsum_le {a : ℤ → ℝ} {X : ℤ → ℝ≥0∞} {E : ℝ} (ha : ∀ n, 0 < a n)
    (h : ∑' n, ENNReal.ofReal (a n) * X n ≤ ENNReal.ofReal E) (n : ℤ) : X n ≠ ⊤ := by
  intro hX
  have h1 := le_tsum (fun m => ENNReal.ofReal (a m) * X m) n
  simp only [hX, ENNReal.mul_top (ENNReal.ofReal_pos.2 (ha n)).ne'] at h1
  exact ENNReal.ofReal_ne_top (top_le_iff.1 (h1.trans h))

theorem le_toReal_biSup {s : Set ℂ} {f : ℂ → ℝ} (hs : (⨆ z ∈ s, ENNReal.ofReal (f z)) ≠ ⊤)
    {z : ℂ} (hz : z ∈ s) : f z ≤ (⨆ z ∈ s, ENNReal.ofReal (f z)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hs).1
    (le_iSup₂ (f := fun z (_ : z ∈ s) => ENNReal.ofReal (f z)) z hz)

theorem rpow_three_halves_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (3 / 2 : ℝ) ≤ a * b ^ (1 / 2 : ℝ) := by
  have e : a ^ (3 / 2 : ℝ) = a * a ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one]
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (by norm_num)) ha

theorem rpow_three_halves_le_one_add_sq {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith [sq_nonneg x]
  · have h2 : x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    linarith

/-! ### The scales -/

theorem d₀'_pos {g : ℝ} (hg : 0 < g) : 0 < Scales.d₀' g := Real.rpow_pos_of_pos hg _

theorem inv_d₀'_pow {g : ℝ} (hg : 0 < g) (m : ℕ) :
    (Scales.d₀' g ^ m)⁻¹ = g ^ (-(30 / 1000 * m : ℝ)) := by
  unfold Scales.d₀'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg hg.le]

theorem d₀'_mul_K {g : ℝ} (hg : 0 < g) : Scales.d₀' g * Scales.K g = g ^ (-(9 / 1000 : ℝ)) := by
  unfold Scales.d₀' Scales.K
  rw [← Real.rpow_add hg]
  norm_num

theorem eventually_d₀'_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, Scales.d₀' g ≤ ε := by
  have h : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (30 / 1000 : ℝ) ≠ 0)] using this.tendsto
  exact h.eventually (ge_mem_nhds hε)

theorem absorb_of_le {B N x y : ℝ} (hB : 0 < B) (hx : 0 < x) (h : y ≤ B⁻¹ * x ^ N) :
    B * x ^ (-N) * y ≤ 1 := by
  have hxN := Real.rpow_pos_of_pos hx N
  rw [Real.rpow_neg hx.le]
  calc B * (x ^ N)⁻¹ * y ≤ B * (x ^ N)⁻¹ * (B⁻¹ * x ^ N) := by gcongr
    _ = 1 := by field_simp

/-- `B g^{−N} e^{−cK} ≤ 1` for all small `g`. -/
theorem eventually_rpow_exp_neg_K_le (B N : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, B * g ^ (-N) * Real.exp (-(c * Scales.K g)) ≤ 1 := by
  rcases le_or_gt B 0 with hB | hB
  · filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hB (Real.rpow_pos_of_pos hg (-N)).le)
      (Real.exp_pos (-(c * Scales.K g))).le
    linarith
  · filter_upwards [Selection.eventually_exp_neg_le (a := 39 / 1000) (C := B⁻¹) (N := N)
      (by norm_num) hc (inv_pos.2 hB), self_mem_nhdsWithin] with g h (hg : 0 < g)
    exact absorb_of_le hB hg h

/-- `B g^{−N} e^{−cJ} ≤ 1` for all small `g`. -/
theorem eventually_rpow_exp_neg_J_le (B N : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, B * g ^ (-N) * Real.exp (-(c * Scales.J g)) ≤ 1 := by
  rcases le_or_gt B 0 with hB | hB
  · filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hB (Real.rpow_pos_of_pos hg (-N)).le)
      (Real.exp_pos (-(c * Scales.J g))).le
    linarith
  · filter_upwards [Selection.eventually_exp_neg_le (a := 50 / 1000) (C := B⁻¹) (N := N)
      (by norm_num) hc (inv_pos.2 hB), self_mem_nhdsWithin] with g h (hg : 0 < g)
    exact absorb_of_le hB hg h

/-- `B g^{−N} e^{−cdK} ≤ 1` for all small `g`. -/
theorem eventually_rpow_exp_neg_dK_le (B N : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, B * g ^ (-N) * Real.exp (-(c * Scales.d₀' g * Scales.K g)) ≤ 1 := by
  rcases le_or_gt B 0 with hB | hB
  · filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hB (Real.rpow_pos_of_pos hg (-N)).le)
      (Real.exp_pos (-(c * Scales.d₀' g * Scales.K g))).le
    linarith
  · filter_upwards [Selection.eventually_exp_neg_le (a := 9 / 1000) (C := B⁻¹) (N := N)
      (by norm_num) hc (inv_pos.2 hB), self_mem_nhdsWithin] with g h (hg : 0 < g)
    rw [mul_assoc c, d₀'_mul_K hg]
    exact absorb_of_le hB hg h

/-! ### The diagonal of `J₀` at the marks -/

variable {ι : Type*} [Fintype ι]

/-- **The diagonal of `J₀` at the marks** (lines 1857–1862): for a weight `0 ≤ w ≤ 2` vanishing
for `|x| > 11d/20`, with the diagonal of `F` and the diagonal of `𝒰ᵀ𝒰` bounded by `C_U e_{iℓ}`,
`Σ_i w(z_i) Re(J₀)_ii(z_i) ≤ −πc_Fλ Σ_i w(z_i)e_{iℓ} + 4πC_F Σ_i b_i +
2C(1 + d⁻¹) Σ_i (|(NᵀN)_ii(z_i)| + 1_{|z_i| ≤ 11d/20}|(PᵀP)_ii(z_i)|) + 2C_I Σ_i I_i` once
`Ce^{−cK}C_U ≤ πc_Fλ`. -/
theorem diag_le (S : BandSites ι) (lam : ℝ) (κc : BandConsts) {d cF CF CU : ℝ} (w : ℝ → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw2 : ∀ x, w x ≤ 2) (hwz : ∀ x, 11 / 20 * d < |x| → w x = 0)
    (b : Fin S.nAct → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hF : ∀ k, |S.zmk k| ≤ 11 / 20 * d →
      cF * lam * S.eBand κc (S.site k) - CF * lam * b k ≤ (S.Fm lam κc (S.zmk k) k k).re)
    (hU : ∀ k, ‖S.UtU κc (S.zmk k) k k‖ ≤ CU * S.eBand κc (S.site k))
    (he : ∀ k, 0 ≤ S.eBand κc (S.site k)) (hI : ∀ k, 0 ≤ S.innerW (S.site k))
    (hCJ : 0 ≤ κc.CJ) (hCI : 0 ≤ κc.CI) (hCF : 0 ≤ CF) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hd : 0 < Scales.d₀' S.g)
    (habs : κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * CU ≤ Real.pi * cF * lam) :
    ∑ k, w (S.zmk k) * (S.J₀m lam κc (S.zmk k) k k).re ≤
      -(Real.pi * cF * lam) * ∑ k, w (S.zmk k) * S.eBand κc (S.site k) +
        4 * Real.pi * CF * ∑ k, b k +
        2 * κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) *
          ∑ k, (‖S.NtN κc (S.zmk k) k k‖ +
            if |S.zmk k| ≤ 11 / 20 * d then ‖S.PtP κc (S.zmk k) k k‖ else 0) +
        2 * κc.CI * ∑ k, S.innerW (S.site k) := by
  have hdi : 0 ≤ (Scales.d₀' S.g)⁻¹ := inv_nonneg.2 hd.le
  have key : ∀ k, w (S.zmk k) * (S.J₀m lam κc (S.zmk k) k k).re ≤
      -(Real.pi * cF * lam) * (w (S.zmk k) * S.eBand κc (S.site k)) +
        4 * Real.pi * CF * b k +
        2 * κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) *
          (‖S.NtN κc (S.zmk k) k k‖ +
            if |S.zmk k| ≤ 11 / 20 * d then ‖S.PtP κc (S.zmk k) k k‖ else 0) +
        2 * κc.CI * S.innerW (S.site k) := by
    intro k
    set wk := w (S.zmk k)
    set e := S.eBand κc (S.site k)
    set nN := ‖S.NtN κc (S.zmk k) k k‖
    set nP := ‖S.PtP κc (S.zmk k) k k‖
    set I := S.innerW (S.site k)
    have hN0 : 0 ≤ nN := norm_nonneg _
    have hP0 : 0 ≤ nP := norm_nonneg _
    have hP0' : 0 ≤ if |S.zmk k| ≤ 11 / 20 * d then nP else 0 := by
      split_ifs
      · exact hP0
      · exact le_rfl
    have hrest : 0 ≤ 4 * Real.pi * CF * b k +
        2 * κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) * (nN + if |S.zmk k| ≤ 11 / 20 * d then nP else 0) +
        2 * κc.CI * I := by
      have := hb k
      have := hI k
      positivity
    by_cases hw : wk = 0
    · rw [hw, zero_mul, zero_mul, mul_zero, zero_add]
      linarith
    have hz : |S.zmk k| ≤ 11 / 20 * d := by
      by_contra hc
      exact hw (hwz _ (not_le.1 hc))
    rw [ite_eq_left hz]
    have hwk0 : 0 ≤ wk := hw0 _
    have hwk2 : wk ≤ 2 := hw2 _
    have hFk := hF k hz
    have hU1 : (S.UtU κc (S.zmk k) k k).re ≤ CU * e := (Complex.re_le_norm _).trans (hU k)
    have hN1 : (S.NtN κc (S.zmk k) k k).re ≤ nN := Complex.re_le_norm _
    have hP1 : (S.PtP κc (S.zmk k) k k).re ≤ nP := Complex.re_le_norm _
    have hE0 : 0 ≤ κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) := by positivity
    have hUe : κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * (S.UtU κc (S.zmk k) k k).re ≤
        Real.pi * cF * lam * e := by
      calc κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * (S.UtU κc (S.zmk k) k k).re
          ≤ κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * (CU * e) :=
            mul_le_mul_of_nonneg_left hU1 hE0
        _ = κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * CU * e := by ring
        _ ≤ Real.pi * cF * lam * e := mul_le_mul_of_nonneg_right habs (he k)
    have hbr : (S.J₀m lam κc (S.zmk k) k k).re ≤ -(Real.pi * cF * lam) * e +
        (2 * Real.pi * CF * lam * b k + κc.CJ * nN + κc.CJ / Scales.d₀' S.g * nP +
          κc.CI * I) := by
      rw [S.re_J₀m_diag lam κc (S.zmk k) k]
      have h1 : κc.CJ * (S.NtN κc (S.zmk k) k k).re ≤ κc.CJ * nN :=
        mul_le_mul_of_nonneg_left hN1 hCJ
      have h2 : κc.CJ / Scales.d₀' S.g * (S.PtP κc (S.zmk k) k k).re ≤
          κc.CJ / Scales.d₀' S.g * nP :=
        mul_le_mul_of_nonneg_left hP1 (div_nonneg hCJ hd.le)
      nlinarith [Real.pi_pos]
    have hR0 : 0 ≤ 2 * Real.pi * CF * lam * b k + κc.CJ * nN + κc.CJ / Scales.d₀' S.g * nP +
        κc.CI * I := by
      have := hb k
      have := hI k
      have : 0 ≤ κc.CJ / Scales.d₀' S.g := div_nonneg hCJ hd.le
      positivity
    have hR2 : 2 * (2 * Real.pi * CF * lam * b k + κc.CJ * nN + κc.CJ / Scales.d₀' S.g * nP +
        κc.CI * I) ≤ 4 * Real.pi * CF * b k +
        2 * κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) * (nN + nP) + 2 * κc.CI * I := by
      have h1 : 2 * Real.pi * CF * lam * b k ≤ 2 * Real.pi * CF * b k := by
        have : 0 ≤ 2 * Real.pi * CF * b k := by have := hb k; positivity
        nlinarith
      have h2 : κc.CJ * nN ≤ κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) * nN := by
        have : 0 ≤ κc.CJ * (Scales.d₀' S.g)⁻¹ * nN := by positivity
        nlinarith
      have h3 : κc.CJ / Scales.d₀' S.g * nP ≤ κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) * nP := by
        rw [div_eq_mul_inv]
        have : 0 ≤ κc.CJ * nP := by positivity
        nlinarith
      nlinarith
    calc wk * (S.J₀m lam κc (S.zmk k) k k).re
        ≤ wk * (-(Real.pi * cF * lam) * e +
          (2 * Real.pi * CF * lam * b k + κc.CJ * nN + κc.CJ / Scales.d₀' S.g * nP +
            κc.CI * I)) := mul_le_mul_of_nonneg_left hbr hwk0
      _ = -(Real.pi * cF * lam) * (wk * e) +
          wk * (2 * Real.pi * CF * lam * b k + κc.CJ * nN + κc.CJ / Scales.d₀' S.g * nP +
            κc.CI * I) := by ring
      _ ≤ -(Real.pi * cF * lam) * (wk * e) +
          2 * (2 * Real.pi * CF * lam * b k + κc.CJ * nN + κc.CJ / Scales.d₀' S.g * nP +
            κc.CI * I) := by gcongr
      _ ≤ _ := by linarith
  calc ∑ k, w (S.zmk k) * (S.J₀m lam κc (S.zmk k) k k).re
      ≤ ∑ k, (-(Real.pi * cF * lam) * (w (S.zmk k) * S.eBand κc (S.site k)) +
          4 * Real.pi * CF * b k +
          2 * κc.CJ * (1 + (Scales.d₀' S.g)⁻¹) *
            (‖S.NtN κc (S.zmk k) k k‖ +
              if |S.zmk k| ≤ 11 / 20 * d then ‖S.PtP κc (S.zmk k) k k‖ else 0) +
          2 * κc.CI * S.innerW (S.site k)) := Finset.sum_le_sum fun k _ => key k
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### One band -/

set_option maxHeartbeats 400000 in
/-- **The remainder of one band in the summation** (lines 1853–1865): for a family of bands with
`AssemblyCore.Inputs`, the trace remainder of the band `n` is at most
`C(n_exc + Σ|A'_i|) − πc_Fλ Σ_i w(z_i)e_{iℓ} + (pairs) + C(1 + T)Σ_i(b_i + ch_i) +
(2C_I + 1)Σ_i I_i + Cd^{−7} off_n + Cg^{−C_F}d^{−5}λ^{3/2}Σ_i e_{iℓ} + Ce^{−c₂K}Σ_i(b_i + cb_i)`. -/
theorem band_le : ∀ (κc : BandConsts) (Cu Cψ CM C₁ c₁ ε' K W Cb Mc cu Cu' R₀ CF cF cQ co ci : ℝ),
    0 ≤ κc.CI → 0 ≤ κc.CJ → 0 < κc.cJ → 0 < C₁ → 0 < c₁ → 0 < ε' → 2 * ε' < c₁ →
    0 ≤ K → 0 ≤ W → 0 ≤ Cb → 0 ≤ CF → 0 < cF → 0 < ci →
    ∃ C₀ c₂ : ℝ, 0 < C₀ ∧ 0 < c₂ ∧ ∀ M : ℝ, 0 ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (S : ℤ → BandSites ι) (pl : ι → ℝ) (x : ι → Plane)
        (Cc u : ι → Plane → ℝ) (P : ℤ → ElimChoice) (A : Finset ℤ) (Ein Eexc Eh Eb Dp : ℝ),
        Inputs g M κc Cu Cψ CM C₁ c₁ ε' Mc cu Cu' R₀ CF cF cQ co ci S pl x Cc u P A
          Ein Eexc Eh Eb Dp → ∀ n : ℤ,
        ((S n).bandData (g ^ M) κc).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb ≤
          C₀ * excN g M κc S P n - Real.pi * cF * g ^ M * gainN g κc S pl n +
            pairN g M κc S n + C₀ * (1 + Scales.T₀ g) * hN g S pl n +
            (2 * κc.CI + 1) * inN S n + C₀ * (Scales.d₀' g)⁻¹ ^ 7 * offN κc S n +
            C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc +
            C₀ * Real.exp (-(c₂ * Scales.K g)) * bN g S pl n := by
  intro κc Cu Cψ CM C₁ c₁ ε' K W Cb Mc cu Cu' R₀ CF cF cQ co ci hCI hCJ hcJ hC₁ hc₁ hε' hεc
    hK hW hCb hCF hcF hci
  obtain ⟨C₀, c₂, g₀, K₀, hC₀, hc₂, hg₀, hband⟩ := RealFormData.traceRem_le_band Cu Cψ CM
  obtain ⟨Cbig, hCbig⟩ : ∃ Cbig : ℝ, Cbig = 2 + C₀ + 4 * Real.pi * CF + C₀ * (1 + K * W) +
      4 * κc.CJ + C₀ * K * W + 6 * C₀ * (K * W * (1 + Cb) ^ 2) * (1 + κc.CJ ^ 2) +
      3 * C₀ * (K * W * (1 + Cb) ^ 2) * ((2 * Real.pi) ^ (3 / 2 : ℝ) + 1) * CF +
      C₀ * (K * W * (1 + Cb) ^ 2) := ⟨_, rfl⟩
  have hKW : 0 ≤ K * W := mul_nonneg hK hW
  have hB : 0 ≤ K * W * (1 + Cb) ^ 2 := by positivity
  have hpi32 : 0 ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) := by positivity
  have hCbig0 : 0 < Cbig := by rw [hCbig]; positivity
  refine ⟨Cbig, c₂ / 2, hCbig0, half_pos hc₂, fun M hM => ?_⟩
  have hc' : 0 < (c₁ - ε') / 2 := by linarith
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (lt_min hg₀ one_pos),
      eventually_d₀'_le (show (0 : ℝ) < 1 / 10 by norm_num),
      Scales.tendsto_K.eventually_ge_atTop K₀,
      eventually_rpow_exp_neg_K_le (κc.CJ * CF / (Real.pi * cF)) (CF + M) hcJ,
      eventually_rpow_exp_neg_K_le κc.CJ M hcJ,
      eventually_rpow_exp_neg_J_le (3 * C₀ * (K * W * (1 + Cb) ^ 2) * |κc.CI| ^ (3 / 2 : ℝ))
        (3 / 20) (half_pos hci),
      eventually_rpow_exp_neg_K_le (C₀ * (K * W * (1 + Cb) ^ 2) * C₁ ^ (1 / 2 : ℝ)) (3 / 20) hc',
      eventually_rpow_exp_neg_K_le 1 (3 / 20) (half_pos hc₂)]
    with g (hg : 0 < g) hgI hd10 hK₀ hE1 hE1' hE2 hE3 hE4
  intro ι _ S pl x Cc u P A Ein Eexc Eh Eb Dp h n
  have hg1 : g ≤ 1 := hgI.2.trans (min_le_right _ _)
  have hgg₀ : g ≤ g₀ := hgI.2.trans (min_le_left _ _)
  have hd : 0 < Scales.d₀' g := d₀'_pos hg
  have hd1 : Scales.d₀' g ≤ 1 := by linarith
  have hu1 : 1 ≤ (Scales.d₀' g)⁻¹ := (one_le_inv₀ hd).2 hd1
  have hu5 : (Scales.d₀' g)⁻¹ ^ 5 = g ^ (-(3 / 20 : ℝ)) := by
    rw [inv_pow, inv_d₀'_pow hg]; norm_num
  have hT0 : 0 ≤ Scales.T₀ g := (Real.rpow_pos_of_pos hg _).le
  have hr0 : 0 ≤ r g := by show 0 ≤ 2 * g; linarith
  have hrd : r g * Scales.d₀' g ≤ 1 := by show 2 * g * Scales.d₀' g ≤ 1; nlinarith
  have hlam0 : 0 ≤ g ^ M := Real.rpow_nonneg hg.le M
  have hlam1 : g ^ M ≤ 1 := Real.rpow_le_one hg.le hg1 hM
  have hgn := h.g_eq n
  have hpl : ∀ i, 0 < pl i := fun i => (h.core i).pos
  have hw0 : ∀ y, 0 ≤ bandWeight (r g) (Scales.d₀' g) y := bandWeight_nonneg _ _
  have hw2 : ∀ y, bandWeight (r g) (Scales.d₀' g) y ≤ 2 :=
    AssemblySum.bandWeight_le_two hr0 hd hrd
  have hwz : ∀ y, 11 / 20 * Scales.d₀' g < |y| → bandWeight (r g) (Scales.d₀' g) y = 0 :=
    fun y hy => AssemblySum.bandWeight_eq_zero hd hy
  have hDd : ((S n).bandData (g ^ M) κc).d = Scales.d₀' g := by
    show Scales.d₀' (S n).g = _
    rw [hgn]
  have hDT : ((S n).bandData (g ^ M) κc).T = Scales.T₀ g := by
    show Scales.T₀ (S n).g = _
    rw [hgn]
  have hDK : ((S n).bandData (g ^ M) κc).K = Scales.K g := h.ext_K n
  have hDg : ((S n).bandData (g ^ M) κc).g = g := h.ext_g n
  -- finiteness of the band terms
  have hκ : ∀ m : ℤ, 0 < Real.exp (r g * (Scales.d₀' g * m)) := fun m => Real.exp_pos _
  have hoff_ne : (S n).offTerm κc ≠ ⊤ := ne_top_of_tsum_le hκ h.offsum n
  have hos_ne := ne_top_of_tsum_le hκ h.oneside n
  have hosf_ne := ne_top_of_tsum_le hκ h.oneside_full n
  obtain ⟨bR, hbR⟩ : ∃ f : ↥(S n).active → ℝ,
      ∀ i, f i = (S n).ext.bSum (fun j => pl j.1 / bandMom g n) i := ⟨_, fun _ => rfl⟩
  obtain ⟨chY, hchY⟩ : ∃ f : ↥(S n).active → ℝ≥0∞, ∀ i, f i =
      ⨆ z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (Real.log (pl i.1 / bandMom g n)),
        ENNReal.ofReal ((S n).ext.colBound i z) := ⟨_, fun _ => rfl⟩
  obtain ⟨cbY, hcbY⟩ : ∃ f : ↥(S n).active → ℝ≥0∞, ∀ i, f i =
      ⨆ z ∈ bandRect (Scales.d₀' g), ENNReal.ofReal ((S n).ext.colBound i z) :=
    ⟨_, fun _ => rfl⟩
  have hbR0 : ∀ i, 0 ≤ bR i := fun i => by
    rw [hbR]
    exact tsum_nonneg fun _ => sq_nonneg _
  have hch_ne : ∀ i, chY i ≠ ⊤ := by
    intro i
    rw [hchY]
    refine ne_top_of_le_ne_top hos_ne (le_trans ?_ (Finset.single_le_sum
      (f := fun j : ↥(S n).active =>
        ENNReal.ofReal ((S n).ext.bSum (fun j => pl j.1 / bandMom g n) j) +
          ⨆ z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (Real.log (pl j.1 / bandMom g n)),
            ENNReal.ofReal ((S n).ext.colBound j z)) (fun _ _ => zero_le) (Finset.mem_univ i)))
    exact le_add_self
  have hcb_ne : ∀ i, cbY i ≠ ⊤ := by
    intro i
    rw [hcbY]
    refine ne_top_of_le_ne_top hosf_ne (le_trans ?_ (Finset.single_le_sum
      (f := fun j : ↥(S n).active =>
        ENNReal.ofReal ((S n).ext.bSum (fun j => pl j.1 / bandMom g n) j) +
          ⨆ z ∈ bandRect (Scales.d₀' g), ENNReal.ofReal ((S n).ext.colBound j z))
      (fun _ _ => zero_le) (Finset.mem_univ i)))
    exact le_add_self
  -- the band term of (offsum)
  have hoff0 : 0 ≤ offN κc S n := ENNReal.toReal_nonneg
  have hoffQ : ∀ z ∈ bandRect (Scales.d₀' g), schattenPow 3 ((S n).Qm κc z) +
      schattenPow (3 / 2) ((S n).NtN κc z) + schattenPow (3 / 2) ((S n).PtP κc z) ≤
      offN κc S n := by
    intro z hz
    refine (ENNReal.ofReal_le_iff_le_toReal hoff_ne).1 ?_
    have hz' : z ∈ bandRect (Scales.d₀' (S n).g) := by rwa [hgn]
    exact le_trans (le_iSup₂ (f := fun z (_ : z ∈ bandRect (Scales.d₀' (S n).g)) =>
      ENNReal.ofReal (schattenPow 3 ((S n).Qm κc z) + schattenPow (3 / 2) ((S n).NtN κc z) +
        schattenPow (3 / 2) ((S n).PtP κc z))) z hz') le_self_add
  have hoffD : ∑ k, (‖(S n).NtN κc ((S n).zmk k) k k‖ +
      if |(S n).zmk k| ≤ 11 / 20 * Scales.d₀' g then ‖(S n).PtP κc ((S n).zmk k) k k‖ else 0) ≤
      offN κc S n := by
    refine (ENNReal.ofReal_le_iff_le_toReal hoff_ne).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> positivity)]
    refine le_trans (le_of_eq ?_) le_add_self
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hgn]
    split_ifs
    · exact ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    · rw [add_zero, add_zero]
  -- energies and inner weights
  have heB : ∀ i, 0 ≤ (S n).eBand κc i := by
    intro i
    refine respEnergy_nonneg (fun y => ?_) _
    show 0 ≤ fastWeight (S n).g (S n).C (S n).fast y
    rw [h.C_eq n, hgn]
    exact fastWeight_nonneg hg.le h.core _ y
  have heS : 0 ≤ (S n).eSum κc := Finset.sum_nonneg fun i _ => heB i
  have hI0 : ∀ k : Fin (S n).nAct, 0 ≤ (S n).innerW ((S n).site k) :=
    fun k => h.inner_nonneg n _ ((S n).enum k).2
  have hIle : ∀ k : Fin (S n).nAct,
      (S n).innerW ((S n).site k) ≤ Real.exp (-(ci * Scales.J g)) :=
    fun k => h.inner_le n _ ((S n).enum k).2
  have hIn0 : 0 ≤ ∑ k, (S n).innerW ((S n).site k) := Finset.sum_nonneg fun k _ => hI0 k
  -- the size `J3` of `J₀`
  obtain ⟨J3, hJ3def⟩ : ∃ J3 : ℝ, J3 = 3 * ((2 * Real.pi) ^ (3 / 2 : ℝ) *
      (CF * g ^ (-CF) * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc) +
      |κc.CJ * Real.exp (-(κc.cJ * Scales.K g))| ^ (3 / 2 : ℝ) *
        (CF * g ^ (-CF) * (S n).eSum κc) +
      |κc.CJ| ^ (3 / 2 : ℝ) * offN κc S n + |κc.CJ / Scales.d₀' g| ^ (3 / 2 : ℝ) * offN κc S n +
      |κc.CI| ^ (3 / 2 : ℝ) * ∑ k, |(S n).innerW ((S n).site k)| ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hgCF : 0 ≤ g ^ (-CF) := Real.rpow_nonneg hg.le _
  have hJ30 : 0 ≤ J3 := by
    rw [hJ3def]
    have : 0 ≤ CF * g ^ (-CF) * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc :=
      mul_nonneg (by positivity) heS
    have : 0 ≤ CF * g ^ (-CF) * (S n).eSum κc := mul_nonneg (by positivity) heS
    have : 0 ≤ ∑ k, |(S n).innerW ((S n).site k)| ^ (3 / 2 : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    positivity
  have hupper : ∀ z ∈ upperRect ((S n).bandData (g ^ M) κc).d, z ∈ bandRect (Scales.d₀' g) := by
    intro z hz
    rw [hDd] at hz
    exact ⟨hz.1, abs_lt.2 ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hSq : ∀ z ∈ upperRect ((S n).bandData (g ^ M) κc).d,
      schattenPow 3 (((S n).bandData (g ^ M) κc).Q z) ≤ offN κc S n := by
    intro z hz
    have h1 := hoffQ z (hupper z hz)
    have := schattenPow_nonneg (3 / 2) ((S n).NtN κc z)
    have := schattenPow_nonneg (3 / 2) ((S n).PtP κc z)
    show schattenPow 3 ((S n).Qm κc z) ≤ _
    linarith
  have hJ3 : ∀ z ∈ upperRect ((S n).bandData (g ^ M) κc).d,
      schattenPow (3 / 2) (((S n).bandData (g ^ M) κc).J₀ z) ≤ J3 := by
    intro z hz
    have hzb := hupper z hz
    have h1 := (S n).schattenPow_J₀m_le (g ^ M) κc z
    rw [hgn] at h1
    have hF := h.fastF n z hzb
    have hU := (h.cubes n).1 z hzb
    have hQNP := hoffQ z hzb
    have := schattenPow_nonneg 3 ((S n).Qm κc z)
    have := schattenPow_nonneg (3 / 2) ((S n).NtN κc z)
    have := schattenPow_nonneg (3 / 2) ((S n).PtP κc z)
    have hN : schattenPow (3 / 2) ((S n).NtN κc z) ≤ offN κc S n := by linarith
    have hP : schattenPow (3 / 2) ((S n).PtP κc z) ≤ offN κc S n := by linarith
    rw [hJ3def]
    refine h1.trans ?_
    gcongr
  have hcb : ∀ k, ∀ z ∈ bandRect ((S n).bandData (g ^ M) κc).d,
      ((S n).bandData (g ^ M) κc).colBound k z ≤ (cbY ((S n).enum k)).toReal := by
    intro k z hz
    rw [hDd] at hz
    have hne := hcb_ne ((S n).enum k)
    rw [hcbY] at hne ⊢
    exact le_toReal_biSup (f := fun z => (S n).ext.colBound ((S n).enum k) z) hne hz
  have hch : ∀ k, ∀ z ∈ halfRect ((S n).bandData (g ^ M) κc).d ((S n).bandData (g ^ M) κc).T
      (((S n).bandData (g ^ M) κc).zm k),
      ((S n).bandData (g ^ M) κc).colBound k z ≤ (chY ((S n).enum k)).toReal := by
    intro k z hz
    have hzm : ((S n).bandData (g ^ M) κc).zm k =
        Real.log (pl ((S n).enum k).1 / bandMom g n) := by
      show Real.log ((S n).pl ((S n).site k) / (S n).κ) = _
      rw [h.pl_eq n, h.κ_eq n]
      rfl
    rw [hDd, hDT, hzm] at hz
    have hne := hch_ne ((S n).enum k)
    rw [hchY] at hne ⊢
    exact le_toReal_biSup (f := fun z => (S n).ext.colBound ((S n).enum k) z) hne hz
  -- the remainder of the band
  have hmain := hband (S n).nAct ((S n).bandData (g ^ M) κc) (P n) (h.hyp n) (h.cutoffs n)
    (by rw [hDg]; exact hgg₀) (by rw [hDK]; exact hK₀)
    (fun z hz => h.middle n z (by rwa [hDd] at hz))
    (bandWeight (r g) (Scales.d₀' g)) K W Cb (offN κc S n) J3
    (fun k => (cbY ((S n).enum k)).toReal) (fun k => (chY ((S n).enum k)).toReal)
    hw0 hw2 (by rw [hDd]; exact hwz) hK hW hCb hoff0 hJ30
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hSq hJ3 hcb hch
  rw [hDd, hDT, hDK, ← inv_pow] at hmain
  -- sums over the indices of the band and over the active sites
  have hzk : ∀ k, (S n).zmk k = Real.log (pl ((S n).site k)) - Scales.d₀' g * n := by
    intro k
    show Real.log ((S n).pl ((S n).site k) / (S n).κ) = _
    rw [h.pl_eq n, h.κ_eq n, bandMom, Real.log_div (hpl _).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have hgainN : ∑ k, bandWeight (r g) (Scales.d₀' g) ((S n).zmk k) *
      (S n).eBand κc ((S n).site k) = gainN g κc S pl n := by
    rw [gainN, ← Finset.sum_coe_sort (S n).active, ← Equiv.sum_comp (S n).enum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hzk]
    rfl
  have hin : ∑ k, (S n).innerW ((S n).site k) = inN S n := by
    rw [inN, ← Finset.sum_coe_sort (S n).active, ← Equiv.sum_comp (S n).enum]
    rfl
  have hb_sum : ∑ k, bR ((S n).enum k) = ∑ i, bR i := Equiv.sum_comp (S n).enum bR
  have hch_sum : ∑ k, (chY ((S n).enum k)).toReal = ∑ i, (chY i).toReal :=
    Equiv.sum_comp (S n).enum (fun i => (chY i).toReal)
  have hcb_sum : ∑ k, (cbY ((S n).enum k)).toReal = ∑ i, (cbY i).toReal :=
    Equiv.sum_comp (S n).enum (fun i => (cbY i).toReal)
  have hhN : hN g S pl n = ∑ i, bR i + ∑ i, (chY i).toReal := by
    rw [← Finset.sum_add_distrib]
    simp only [hbR, hchY]
    rfl
  have hbN : bN g S pl n = ∑ i, bR i + ∑ i, (cbY i).toReal := by
    rw [← Finset.sum_add_distrib]
    simp only [hbR, hcbY]
    rfl
  have hexcN : excN g M κc S P n = ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) +
      ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| := rfl
  have hpair : (∑ i, ∑ j ∈ Finset.Ioi i,
      divDiff (fun y : ℝ => bandWeight (r g) (Scales.d₀' g) y *
          (((S n).bandData (g ^ M) κc).Q y i j * ((S n).bandData (g ^ M) κc).Q y j i).re)
        (((S n).bandData (g ^ M) κc).zm i) (((S n).bandData (g ^ M) κc).zm j)) =
      pairN g M κc S n := rfl
  simp only [hch_sum, hcb_sum] at hmain
  have hSb0 : 0 ≤ ∑ i, bR i := Finset.sum_nonneg fun i _ => hbR0 i
  have hSch0 : 0 ≤ ∑ i, (chY i).toReal := Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hScb0 : 0 ≤ ∑ i, (cbY i).toReal := Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hY0 : 0 ≤ ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hX0 : 0 ≤ ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) := Nat.cast_nonneg _
  have hinN0 : 0 ≤ inN S n := by rw [← hin]; exact hIn0
  -- the diagonal of `J₀`
  have habs : κc.CJ * Real.exp (-(κc.cJ * Scales.K (S n).g)) * (CF * g ^ (-CF)) ≤
      Real.pi * cF * g ^ M := by
    rw [hgn]
    have hgM := Real.rpow_pos_of_pos hg M
    have e : g ^ (-CF) = g ^ (-(CF + M)) * g ^ M := by
      rw [← Real.rpow_add hg]
      ring_nf
    have hpc : 0 < Real.pi * cF := by positivity
    calc κc.CJ * Real.exp (-(κc.cJ * Scales.K g)) * (CF * g ^ (-CF))
        = Real.pi * cF * g ^ M * (κc.CJ * CF / (Real.pi * cF) * g ^ (-(CF + M)) *
            Real.exp (-(κc.cJ * Scales.K g))) := by
          rw [e]
          field_simp
      _ ≤ Real.pi * cF * g ^ M * 1 := by gcongr
      _ = _ := mul_one _
  have hdiag : ∑ k, bandWeight (r g) (Scales.d₀' g) (((S n).bandData (g ^ M) κc).zm k) *
      (((S n).bandData (g ^ M) κc).J₀ (((S n).bandData (g ^ M) κc).zm k) k k).re ≤
      -(Real.pi * cF * g ^ M) * gainN g κc S pl n + 4 * Real.pi * CF * ∑ i, bR i +
        2 * κc.CJ * (1 + (Scales.d₀' g)⁻¹) * offN κc S n + 2 * κc.CI * inN S n := by
    have h1 := diag_le (S n) (g ^ M) κc (d := Scales.d₀' g) (cF := cF) (CF := CF)
      (CU := CF * g ^ (-CF)) (bandWeight (r g) (Scales.d₀' g)) hw0 hw2 hwz
      (fun k => bR ((S n).enum k)) (fun k => hbR0 _)
      (fun k hk => by rw [hbR]; exact h.fDiag n k hk) (fun k => (h.cubes n).2 k)
      (fun k => heB _) hI0 hCJ hCI hCF hlam0 hlam1 (by rw [hgn]; exact hd) habs
    rw [hgn, hgainN, hb_sum, hin] at h1
    have h2 : 2 * κc.CJ * (1 + (Scales.d₀' g)⁻¹) *
        ∑ k, (‖(S n).NtN κc ((S n).zmk k) k k‖ +
          if |(S n).zmk k| ≤ 11 / 20 * Scales.d₀' g then ‖(S n).PtP κc ((S n).zmk k) k k‖
          else 0) ≤
        2 * κc.CJ * (1 + (Scales.d₀' g)⁻¹) * offN κc S n :=
      mul_le_mul_of_nonneg_left hoffD (by positivity)
    exact le_trans h1 (by linarith only [h2])
  -- the powers `3/2`
  obtain ⟨hC₁e, hc₁e, hε'e⟩ := h.choice n
  have hA'le : ∀ k, |((S n).bandData (g ^ M) κc).excA (P n) k| ≤
      C₁ * Real.exp (-((c₁ - ε') * Scales.K g)) := by
    intro k
    have hm := h.siteMass_nonneg n k
    have hpos : 0 ≤ C₁ * Real.exp (-((c₁ - ε') * Scales.K g)) := by positivity
    unfold RealFormData.excA
    split_ifs with hmk
    · rw [hC₁e, hc₁e, hDK]
      rw [hε'e, hDK] at hmk
      rw [abs_of_nonneg (mul_nonneg (by positivity) hm)]
      calc C₁ * Real.exp (-(c₁ * Scales.K g)) * ((S n).bandData (g ^ M) κc).siteMass k
          ≤ C₁ * Real.exp (-(c₁ * Scales.K g)) * Real.exp (ε' * Scales.K g) := by gcongr
        _ = C₁ * Real.exp (-((c₁ - ε') * Scales.K g)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    · rw [abs_zero]
      exact hpos
  have hA'32 : ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| ^ (3 / 2 : ℝ) ≤
      (C₁ * Real.exp (-((c₁ - ε') * Scales.K g))) ^ (1 / 2 : ℝ) *
        ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact rpow_three_halves_le (abs_nonneg _) (hA'le k)
  have hsqA : (C₁ * Real.exp (-((c₁ - ε') * Scales.K g))) ^ (1 / 2 : ℝ) =
      C₁ ^ (1 / 2 : ℝ) * Real.exp (-((c₁ - ε') / 2 * Scales.K g)) := by
    rw [Real.mul_rpow hC₁.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have hI32 : ∑ k, |(S n).innerW ((S n).site k)| ^ (3 / 2 : ℝ) ≤
      Real.exp (-(ci / 2 * Scales.J g)) * inN S n := by
    rw [← hin, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_of_nonneg (hI0 k)]
    have h1 := rpow_three_halves_le (hI0 k) (hIle k)
    have h2 : Real.exp (-(ci * Scales.J g)) ^ (1 / 2 : ℝ) = Real.exp (-(ci / 2 * Scales.J g)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [h2] at h1
    linarith only [h1]
  have hu2 : 1 ≤ (Scales.d₀' g)⁻¹ ^ 2 := one_le_pow₀ hu1
  have hCJ32 : |κc.CJ| ^ (3 / 2 : ℝ) ≤ (1 + κc.CJ ^ 2) * (Scales.d₀' g)⁻¹ ^ 2 := by
    have h1 := rpow_three_halves_le_one_add_sq (abs_nonneg κc.CJ)
    rw [sq_abs] at h1
    calc |κc.CJ| ^ (3 / 2 : ℝ) ≤ (1 + κc.CJ ^ 2) * 1 := by rw [mul_one]; exact h1
      _ ≤ _ := mul_le_mul_of_nonneg_left hu2 (by positivity)
  have hCJd32 : |κc.CJ / Scales.d₀' g| ^ (3 / 2 : ℝ) ≤
      (1 + κc.CJ ^ 2) * (Scales.d₀' g)⁻¹ ^ 2 := by
    have h1 := rpow_three_halves_le_one_add_sq (abs_nonneg (κc.CJ / Scales.d₀' g))
    rw [sq_abs, div_pow, div_eq_mul_inv (κc.CJ ^ 2), ← inv_pow] at h1
    have h2 : κc.CJ ^ 2 * (Scales.d₀' g)⁻¹ ^ 2 ≤ κc.CJ ^ 2 * (Scales.d₀' g)⁻¹ ^ 2 := le_rfl
    have h3 : (1 : ℝ) ≤ 1 * (Scales.d₀' g)⁻¹ ^ 2 := by rw [one_mul]; exact hu2
    calc |κc.CJ / Scales.d₀' g| ^ (3 / 2 : ℝ) ≤ 1 + κc.CJ ^ 2 * (Scales.d₀' g)⁻¹ ^ 2 := h1
      _ ≤ 1 * (Scales.d₀' g)⁻¹ ^ 2 + κc.CJ ^ 2 * (Scales.d₀' g)⁻¹ ^ 2 := by linarith only [h3]
      _ = _ := by ring
  have hCJe1 : κc.CJ * Real.exp (-(κc.cJ * Scales.K g)) ≤ g ^ M := by
    have hgM := Real.rpow_pos_of_pos hg M
    have e : κc.CJ * g ^ (-M) * Real.exp (-(κc.cJ * Scales.K g)) * g ^ M =
        κc.CJ * Real.exp (-(κc.cJ * Scales.K g)) := by
      rw [Real.rpow_neg hg.le]
      field_simp
    have := mul_le_mul_of_nonneg_right hE1' hgM.le
    linarith only [this, e]
  have hCJe32 : |κc.CJ * Real.exp (-(κc.cJ * Scales.K g))| ^ (3 / 2 : ℝ) ≤
      (g ^ M) ^ (3 / 2 : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hCJe1 (by norm_num)
  have heS1 : 0 ≤ CF * g ^ (-CF) * (S n).eSum κc := mul_nonneg (by positivity) heS
  have hJ3le : J3 ≤ 3 * ((2 * Real.pi) ^ (3 / 2 : ℝ) + 1) * CF *
        (g ^ (-CF) * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc) +
      6 * (1 + κc.CJ ^ 2) * ((Scales.d₀' g)⁻¹ ^ 2 * offN κc S n) +
      3 * |κc.CI| ^ (3 / 2 : ℝ) * Real.exp (-(ci / 2 * Scales.J g)) * inN S n := by
    rw [hJ3def]
    have h1 := mul_le_mul_of_nonneg_right hCJe32 heS1
    have h2 := mul_le_mul_of_nonneg_right hCJ32 hoff0
    have h3 := mul_le_mul_of_nonneg_right hCJd32 hoff0
    have h4 := mul_le_mul_of_nonneg_left hI32 (by positivity : (0 : ℝ) ≤ |κc.CI| ^ (3 / 2 : ℝ))
    linarith only [h1, h2, h3, h4]
  -- the terms of the remainder
  have hcoef0 : 0 ≤ C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 := by positivity
  have hP1 : ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) *
      ∫ y, bandWeight (r g) (Scales.d₀' g) y ≤ ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) := by
    have h1 : ∫ y, bandWeight (r g) (Scales.d₀' g) y ≤ 1 := by
      have := AssemblySum.integral_bandWeight_le hr0 hd hrd
      linarith only [this, hd10]
    calc _ ≤ ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 hX0
      _ = _ := mul_one _
  have hP2 : C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 * offN κc S n ≤
      C₀ * K * W * ((Scales.d₀' g)⁻¹ ^ 7 * offN κc S n) := by
    have h57 : (Scales.d₀' g)⁻¹ ^ 5 ≤ (Scales.d₀' g)⁻¹ ^ 7 := pow_le_pow_right₀ hu1 (by norm_num)
    have : 0 ≤ C₀ * K * W := by positivity
    calc C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 * offN κc S n
        ≤ C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 7 * offN κc S n := by gcongr
      _ = _ := by ring
  have hP3 : C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 * ((1 + Cb) ^ 2 * J3) ≤
      C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 * ((1 + Cb) ^ 2 *
        (3 * ((2 * Real.pi) ^ (3 / 2 : ℝ) + 1) * CF *
            (g ^ (-CF) * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc) +
          6 * (1 + κc.CJ ^ 2) * ((Scales.d₀' g)⁻¹ ^ 2 * offN κc S n) +
          3 * |κc.CI| ^ (3 / 2 : ℝ) * Real.exp (-(ci / 2 * Scales.J g)) * inN S n)) := by
    gcongr
  have hInP : 3 * C₀ * (K * W * (1 + Cb) ^ 2) * |κc.CI| ^ (3 / 2 : ℝ) * (Scales.d₀' g)⁻¹ ^ 5 *
      Real.exp (-(ci / 2 * Scales.J g)) * inN S n ≤ inN S n := by
    rw [hu5]
    exact mul_le_of_le_one_left hinN0 hE2
  have hP4 : C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 *
      ((1 + Cb) ^ 2 * ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| ^ (3 / 2 : ℝ)) ≤
      ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| := by
    calc _ ≤ C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 * ((1 + Cb) ^ 2 *
          ((C₁ * Real.exp (-((c₁ - ε') * Scales.K g))) ^ (1 / 2 : ℝ) *
            ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k|)) := by gcongr
      _ = C₀ * (K * W * (1 + Cb) ^ 2) * C₁ ^ (1 / 2 : ℝ) * (Scales.d₀' g)⁻¹ ^ 5 *
          Real.exp (-((c₁ - ε') / 2 * Scales.K g)) *
            ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| := by
          rw [hsqA]
          ring
      _ ≤ _ := by
          rw [hu5]
          exact mul_le_of_le_one_left hY0 hE3
  have hP5 : C₀ * K * W * (Scales.d₀' g)⁻¹ ^ 5 *
      ((1 + Cb) ^ 2 * (Real.exp (-(c₂ * Scales.K g)) * ∑ i, (cbY i).toReal)) ≤
      C₀ * (K * W * (1 + Cb) ^ 2) *
        (Real.exp (-(c₂ / 2 * Scales.K g)) * ∑ i, (cbY i).toReal) := by
    have h1 : (Scales.d₀' g)⁻¹ ^ 5 * Real.exp (-(c₂ * Scales.K g)) ≤
        Real.exp (-(c₂ / 2 * Scales.K g)) := by
      have e : Real.exp (-(c₂ * Scales.K g)) =
          Real.exp (-(c₂ / 2 * Scales.K g)) * Real.exp (-(c₂ / 2 * Scales.K g)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 : (Scales.d₀' g)⁻¹ ^ 5 * Real.exp (-(c₂ / 2 * Scales.K g)) ≤ 1 := by
        rw [hu5]
        simpa only [one_mul] using hE4
      rw [e, ← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h2
    calc _ = C₀ * (K * W * (1 + Cb) ^ 2) *
          ((Scales.d₀' g)⁻¹ ^ 5 * Real.exp (-(c₂ * Scales.K g))) * ∑ i, (cbY i).toReal := by
          ring
      _ ≤ C₀ * (K * W * (1 + Cb) ^ 2) * Real.exp (-(c₂ / 2 * Scales.K g)) *
          ∑ i, (cbY i).toReal := by gcongr
      _ = _ := by ring
  have hP6 : C₀ * ((1 + K * Scales.T₀ g * W) * ∑ i, (chY i).toReal) ≤
      C₀ * (1 + K * W) * ((1 + Scales.T₀ g) * ∑ i, (chY i).toReal) := by
    have h1 : 1 + K * Scales.T₀ g * W ≤ (1 + K * W) * (1 + Scales.T₀ g) := by
      have h0 : 0 ≤ Scales.T₀ g + K * W := by positivity
      have e : (1 + K * W) * (1 + Scales.T₀ g) =
          1 + K * Scales.T₀ g * W + (Scales.T₀ g + K * W) := by ring
      rw [e]
      linarith only [h0]
    calc C₀ * ((1 + K * Scales.T₀ g * W) * ∑ i, (chY i).toReal)
        ≤ C₀ * ((1 + K * W) * (1 + Scales.T₀ g) * ∑ i, (chY i).toReal) := by gcongr
      _ = _ := by ring
  have hP7 : 2 * κc.CJ * (1 + (Scales.d₀' g)⁻¹) * offN κc S n ≤
      4 * κc.CJ * ((Scales.d₀' g)⁻¹ ^ 7 * offN κc S n) := by
    have h7 : 1 ≤ (Scales.d₀' g)⁻¹ ^ 7 := one_le_pow₀ hu1
    have h17 : (Scales.d₀' g)⁻¹ ≤ (Scales.d₀' g)⁻¹ ^ 7 := by
      calc (Scales.d₀' g)⁻¹ = (Scales.d₀' g)⁻¹ ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hu1 (by norm_num)
    have h1 : 1 + (Scales.d₀' g)⁻¹ ≤ 2 * (Scales.d₀' g)⁻¹ ^ 7 := by linarith only [h7, h17]
    calc 2 * κc.CJ * (1 + (Scales.d₀' g)⁻¹) * offN κc S n
        ≤ 2 * κc.CJ * (2 * (Scales.d₀' g)⁻¹ ^ 7) * offN κc S n := by gcongr
      _ = _ := by ring
  -- the constant
  have s1 : 0 ≤ 4 * Real.pi * CF := by positivity
  have s2 : 0 ≤ C₀ * (1 + K * W) := by positivity
  have s3 : 0 ≤ 4 * κc.CJ := by positivity
  have s4 : 0 ≤ C₀ * K * W := by positivity
  have s5 : 0 ≤ 6 * C₀ * (K * W * (1 + Cb) ^ 2) * (1 + κc.CJ ^ 2) := by positivity
  have s6 : 0 ≤ 3 * C₀ * (K * W * (1 + Cb) ^ 2) * ((2 * Real.pi) ^ (3 / 2 : ℝ) + 1) * CF := by
    positivity
  have s7 : 0 ≤ C₀ * (K * W * (1 + Cb) ^ 2) := by positivity
  have m7 : 0 ≤ (Scales.d₀' g)⁻¹ ^ 7 * offN κc S n := by positivity
  have meS : 0 ≤ g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc :=
    mul_nonneg (by positivity) heS
  have mcb : 0 ≤ Real.exp (-(c₂ / 2 * Scales.K g)) * ∑ i, (cbY i).toReal := by positivity
  have mb : 0 ≤ Cbig * Real.exp (-(c₂ / 2 * Scales.K g)) * ∑ i, bR i := by positivity
  have cX : ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) +
      (C₀ + 1) * ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k| ≤
      Cbig * (((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) +
        ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k|) := by
    have k1 : 1 ≤ Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
    have k2 : C₀ + 1 ≤ Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
    have h1 := mul_le_mul_of_nonneg_right k1 hX0
    have h2 := mul_le_mul_of_nonneg_right k2 hY0
    linarith only [h1, h2]
  have cSb : 4 * Real.pi * CF * ∑ i, bR i ≤ Cbig * (1 + Scales.T₀ g) * ∑ i, bR i := by
    have k1 : 4 * Real.pi * CF ≤ Cbig * (1 + Scales.T₀ g) := by
      have h1 : 4 * Real.pi * CF ≤ Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
      have h2 : Cbig ≤ Cbig * (1 + Scales.T₀ g) :=
        le_mul_of_one_le_right hCbig0.le (by linarith only [hT0])
      linarith only [h1, h2]
    exact mul_le_mul_of_nonneg_right k1 hSb0
  have cSch : C₀ * (1 + K * W) * ((1 + Scales.T₀ g) * ∑ i, (chY i).toReal) ≤
      Cbig * ((1 + Scales.T₀ g) * ∑ i, (chY i).toReal) := by
    have k1 : C₀ * (1 + K * W) ≤ Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
    exact mul_le_mul_of_nonneg_right k1 (by positivity)
  have coff : (4 * κc.CJ + C₀ * K * W + 6 * C₀ * (K * W * (1 + Cb) ^ 2) * (1 + κc.CJ ^ 2)) *
      ((Scales.d₀' g)⁻¹ ^ 7 * offN κc S n) ≤ Cbig * ((Scales.d₀' g)⁻¹ ^ 7 * offN κc S n) := by
    have k1 : 4 * κc.CJ + C₀ * K * W + 6 * C₀ * (K * W * (1 + Cb) ^ 2) * (1 + κc.CJ ^ 2) ≤
        Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
    exact mul_le_mul_of_nonneg_right k1 m7
  have ceS : 3 * C₀ * (K * W * (1 + Cb) ^ 2) * ((2 * Real.pi) ^ (3 / 2 : ℝ) + 1) * CF *
      (g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc) ≤
      Cbig * (g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc) := by
    have k1 : 3 * C₀ * (K * W * (1 + Cb) ^ 2) * ((2 * Real.pi) ^ (3 / 2 : ℝ) + 1) * CF ≤
        Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
    exact mul_le_mul_of_nonneg_right k1 meS
  have cScb : C₀ * (K * W * (1 + Cb) ^ 2) *
      (Real.exp (-(c₂ / 2 * Scales.K g)) * ∑ i, (cbY i).toReal) ≤
      Cbig * (Real.exp (-(c₂ / 2 * Scales.K g)) * ∑ i, (cbY i).toReal) := by
    have k1 : C₀ * (K * W * (1 + Cb) ^ 2) ≤ Cbig := by linarith only [hCbig, hC₀, s1, s2, s3, s4, s5, s6, s7]
    exact mul_le_mul_of_nonneg_right k1 mcb
  rw [hexcN, hhN, hbN, ← hpair]
  linarith only [hmain, hdiag, hP1, hP2, hP3, hInP, hP4, hP5, hP6, hP7, cX, cSb, cSch, coff, ceS, cScb,
    mb]

end AssemblyCore

end LTSmallExp.Comparison
