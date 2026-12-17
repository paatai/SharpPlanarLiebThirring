import LTSmallExp.Comparison.Reduction.BandGaps.GapHyp
import LTSmallExp.Selection.Asymp

/-!
# The gaps of the band form: the numerical conditions

(paper, lines 1561–1573.) With `C_J = 2π(Cs + 1) + 16/min(c₁, 1) + 16/c₂` and `c_J = cs`, the
numerical conditions of `ScreenLeRealStatement` hold for all small `g` when `M ≥ Cs + 2`:

* `16g/min(c₁, 1) ≤ C_J` and `16g/(c₂dg) ≤ C_J/d` for `g ≤ 1`;
* `2π(Cs e^{−cs K} + g^M e^{−cs/g}) ≤ C_J e^{−cs K}` since `K ≤ 1/g`;
* the off-site constant, `Cs e^{−cs K}` and `g^M Cs g^{−Cs} ≤ Cs g²` are each at most
  `c₂ g^{103/100}/10 = c₂ dg/10`, and `c₂ dg ≤ min(c₁, 1, 1/2)`;
* `(32πg/min(c₁, 1) + 32π/(c₂ d) + 8)g ≤ 1/20` since `g/d = g^{97/100}`;
* `e^{−cs/g}(1 + g^M) ≤ τ/20` since `cs/g ≥ 2H₀ ≥ H₀ + log 40`.

`screen_le_real_eventually`: hence, for `M ≥ M₁ = Cs + 2` and all small `g`, the estimate at one
band holds with `λ = g^M` on every band with `S.g = g` satisfying `GapHyp` with the gaps and the
off-site constant of `GapHypStatement` and an inner coupling constant at most `κc.CI/16π`; the
constants `C_J`, `c_J` and `M₁` depend only on `c₁`, `c₂`, `Cs` and `cs`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.GapsConst

open LTSmallExp.Selection

theorem eventually_le_const {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ ε :=
  Filter.mem_of_superset (Ioo_mem_nhdsGT hε) fun _ hg => hg.2.le

theorem eventually_rpow_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ p ≤ ε := by
  have h : Tendsto (fun g : ℝ => g ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact h.eventually (ge_mem_nhds hε)

/-- The numerical conditions of `ScreenLeRealStatement` at the band of a configuration with
`λ = g^M`, `γA = min(c₁, 1)`, `γS = c₂ d g`, `γM = 1/2`, the off-site constant of
`GapHypStatement` and `ηR = g`, for all small `g`. -/
theorem eventually_numerics {c₁ c₂ C₀ c'' Cs cs M : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hC₀ : 0 < C₀) (hc'' : 0 < c'') (hCs : 0 < Cs) (hcs : 0 < cs) (hM : Cs + 2 ≤ M) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g ∧ g ≤ 1 / 2 ∧ 0 < c₂ * Scales.d₀' g * g ∧ 0 ≤ g ^ M ∧
      16 * g / min c₁ 1 ≤ 2 * Real.pi * (Cs + 1) + 16 / min c₁ 1 + 16 / c₂ ∧
      16 * g / (c₂ * Scales.d₀' g * g) ≤
        (2 * Real.pi * (Cs + 1) + 16 / min c₁ 1 + 16 / c₂) / Scales.d₀' g ∧
      2 * Real.pi * (Cs * Real.exp (-(cs * Scales.K g)) + g ^ M * Real.exp (-(cs / g))) ≤
        (2 * Real.pi * (Cs + 1) + 16 / min c₁ 1 + 16 / c₂) * Real.exp (-(cs * Scales.K g)) ∧
      C₀ * (Real.exp (-(Scales.K g / 32)) + 2 * Real.exp (-(1 / (2 * g))) +
          Real.exp (-(c'' * Scales.J g / 2))) + Cs * Real.exp (-(cs * Scales.K g)) +
          g ^ M * (Cs * g ^ (-Cs)) ≤
        min (min (min c₁ 1) (c₂ * Scales.d₀' g * g)) (1 / 2) / 2 ∧
      (32 * Real.pi * g / min c₁ 1 + 32 * Real.pi * g / (c₂ * Scales.d₀' g * g) + 8) * g ≤
        1 / 20 ∧
      Real.exp (-(cs / g)) * (1 + g ^ M) ≤ Scales.τ g / 20 := by
  obtain ⟨m, hm⟩ : ∃ m, m = min c₁ 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : 0 < m := hm ▸ lt_min hc₁ one_pos
  have hm1 : m ≤ 1 := hm ▸ min_le_right _ _
  have hπ := Real.pi_pos
  have hM0 : 0 ≤ M := by linarith
  have E1 := eventually_le_const (ε := min (min (1 / 480) (m / (1920 * Real.pi)))
    (min (m / c₂) (1 / (2 * c₂)))) (by positivity)
  have E2 := eventually_rpow_le (p := 97 / 100)
    (ε := min (c₂ / (1920 * Real.pi)) (c₂ / (10 * Cs))) (by norm_num) (by positivity)
  have E3 := eventually_exp_neg_le (a := 39 / 1000) (c := 1 / 32) (C := c₂ / (10 * C₀))
    (N := 103 / 100) (by norm_num) (by norm_num) (by positivity)
  have E4 := eventually_exp_neg_le (a := 1) (c := 1 / 2) (C := c₂ / (20 * C₀))
    (N := 103 / 100) one_pos (by norm_num) (by positivity)
  have E5 := eventually_exp_neg_le (a := 50 / 1000) (c := c'' / 2) (C := c₂ / (10 * C₀))
    (N := 103 / 100) (by norm_num) (by positivity) (by positivity)
  have E6 := eventually_exp_neg_le (a := 39 / 1000) (c := cs) (C := c₂ / (10 * Cs))
    (N := 103 / 100) (by norm_num) hcs (by positivity)
  have E7 := eventually_mul_rpow_neg_le (a := 54 / 1000) (a' := 1) (C := 2 / cs) (by norm_num)
  have E8 := (Scales.tendsto_rpow_neg_atTop (a := 54 / 1000) (by norm_num)).eventually_ge_atTop
    (Real.log 40)
  filter_upwards [self_mem_nhdsWithin, E1, E2, E3, E4, E5, E6, E7, E8] with g (hg : 0 < g)
    h1 h2 h3 h4 h5 h6 h7 h8
  have hg480 : g ≤ 1 / 480 := h1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgm : g ≤ m / (1920 * Real.pi) := h1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgc : g ≤ m / c₂ := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgh : g ≤ 1 / (2 * c₂) := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg1 : g ≤ 1 := by linarith
  have hr1 : g ^ (97 / 100 : ℝ) ≤ c₂ / (1920 * Real.pi) := h2.trans (min_le_left _ _)
  have hr2 : g ^ (97 / 100 : ℝ) ≤ c₂ / (10 * Cs) := h2.trans (min_le_right _ _)
  have hd : 0 < Scales.d₀' g := Scales.d₀'_pos hg
  have hgd : g = g ^ (97 / 100 : ℝ) * Scales.d₀' g := by
    rw [Scales.d₀', ← Real.rpow_add hg]; norm_num
  have hdg : Scales.d₀' g * g = g ^ (103 / 100 : ℝ) := by
    rw [Scales.d₀', ← Real.rpow_add_one hg.ne']; norm_num
  have h103 : g ^ (103 / 100 : ℝ) ≤ g := by
    have := Real.rpow_le_rpow_of_exponent_ge hg hg1 (show (1 : ℝ) ≤ 103 / 100 by norm_num)
    rwa [Real.rpow_one] at this
  have h103' : 0 < g ^ (103 / 100 : ℝ) := Real.rpow_pos_of_pos hg _
  have hgM1 : g ^ M ≤ 1 := Real.rpow_le_one hg.le hg1 hM0
  have hgM0 : 0 ≤ g ^ M := (Real.rpow_pos_of_pos hg M).le
  have hγS : 0 < c₂ * Scales.d₀' g * g := by positivity
  have hCJ0 : 0 ≤ 2 * Real.pi * (Cs + 1) := by positivity
  have hc16 : 0 ≤ 16 / c₂ := by positivity
  have hm16 : 0 ≤ 16 / m := by positivity
  refine ⟨hg, by linarith, hγS, hgM0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `16g/γA ≤ C_J`
    have : 16 * g / m ≤ 16 / m := div_le_div_of_nonneg_right (by linarith) hm0.le
    linarith
  · -- `16g/γS ≤ C_J/d`
    have e : 16 * g / (c₂ * Scales.d₀' g * g) = 16 / c₂ / Scales.d₀' g := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · -- `2π(Cs e^{−csK} + λe^{−cs/g}) ≤ C_J e^{−csK}`
    have hK : Scales.K g ≤ g⁻¹ := by
      rw [Scales.K, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    have hexp : Real.exp (-(cs / g)) ≤ Real.exp (-(cs * Scales.K g)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hK hcs.le
    have hE := Real.exp_pos (-(cs * Scales.K g))
    have h1' : g ^ M * Real.exp (-(cs / g)) ≤ Real.exp (-(cs * Scales.K g)) :=
      calc g ^ M * Real.exp (-(cs / g)) ≤ 1 * Real.exp (-(cs * Scales.K g)) :=
            mul_le_mul hgM1 hexp (Real.exp_pos _).le zero_le_one
        _ = _ := one_mul _
    have h2' : 0 ≤ (16 / m + 16 / c₂) * Real.exp (-(cs * Scales.K g)) := by positivity
    nlinarith
  · -- the off-site constant and the costs against half of the smallest gap
    have hK32 : Scales.K g / 32 = 1 / 32 * g ^ (-(39 / 1000 : ℝ)) := by rw [Scales.K]; ring
    have hg2 : 1 / (2 * g) = 1 / 2 * g ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    have hJ2 : c'' * Scales.J g / 2 = c'' / 2 * g ^ (-(50 / 1000 : ℝ)) := by rw [Scales.J]; ring
    have hKc : cs * Scales.K g = cs * g ^ (-(39 / 1000 : ℝ)) := by rw [Scales.K]
    rw [hK32, hg2, hJ2, hKc]
    have b3 : C₀ * Real.exp (-(1 / 32 * g ^ (-(39 / 1000 : ℝ)))) ≤
        c₂ / 10 * g ^ (103 / 100 : ℝ) := by
      calc C₀ * Real.exp (-(1 / 32 * g ^ (-(39 / 1000 : ℝ))))
          ≤ C₀ * (c₂ / (10 * C₀) * g ^ (103 / 100 : ℝ)) := mul_le_mul_of_nonneg_left h3 hC₀.le
        _ = c₂ / 10 * g ^ (103 / 100 : ℝ) := by field_simp
    have b4 : C₀ * (2 * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))) ≤
        c₂ / 10 * g ^ (103 / 100 : ℝ) := by
      calc C₀ * (2 * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ)))))
          ≤ C₀ * (2 * (c₂ / (20 * C₀) * g ^ (103 / 100 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₀.le
        _ = c₂ / 10 * g ^ (103 / 100 : ℝ) := by field_simp; ring
    have b5 : C₀ * Real.exp (-(c'' / 2 * g ^ (-(50 / 1000 : ℝ)))) ≤
        c₂ / 10 * g ^ (103 / 100 : ℝ) := by
      calc C₀ * Real.exp (-(c'' / 2 * g ^ (-(50 / 1000 : ℝ))))
          ≤ C₀ * (c₂ / (10 * C₀) * g ^ (103 / 100 : ℝ)) := mul_le_mul_of_nonneg_left h5 hC₀.le
        _ = c₂ / 10 * g ^ (103 / 100 : ℝ) := by field_simp
    have b6 : Cs * Real.exp (-(cs * g ^ (-(39 / 1000 : ℝ)))) ≤ c₂ / 10 * g ^ (103 / 100 : ℝ) := by
      calc Cs * Real.exp (-(cs * g ^ (-(39 / 1000 : ℝ))))
          ≤ Cs * (c₂ / (10 * Cs) * g ^ (103 / 100 : ℝ)) := mul_le_mul_of_nonneg_left h6 hCs.le
        _ = c₂ / 10 * g ^ (103 / 100 : ℝ) := by field_simp
    have b7 : g ^ M * (Cs * g ^ (-Cs)) ≤ c₂ / 10 * g ^ (103 / 100 : ℝ) := by
      have e1 : g ^ M * (Cs * g ^ (-Cs)) = Cs * g ^ (M - Cs) := by
        rw [Real.rpow_sub hg, Real.rpow_neg hg.le]; field_simp
      have e2 : g ^ (M - Cs) ≤ g ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
      have e3 : g ^ (2 : ℝ) = g ^ (97 / 100 : ℝ) * g ^ (103 / 100 : ℝ) := by
        rw [← Real.rpow_add hg]; norm_num
      rw [e1]
      calc Cs * g ^ (M - Cs) ≤ Cs * (g ^ (97 / 100 : ℝ) * g ^ (103 / 100 : ℝ)) := by
            rw [← e3]; exact mul_le_mul_of_nonneg_left e2 hCs.le
        _ ≤ Cs * (c₂ / (10 * Cs) * g ^ (103 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2 h103'.le) hCs.le
        _ = c₂ / 10 * g ^ (103 / 100 : ℝ) := by field_simp
    have hγ : c₂ * Scales.d₀' g * g = c₂ * g ^ (103 / 100 : ℝ) := by rw [mul_assoc, hdg]
    have hγm : c₂ * Scales.d₀' g * g ≤ m := by
      rw [hγ]
      calc c₂ * g ^ (103 / 100 : ℝ) ≤ c₂ * (m / c₂) :=
            mul_le_mul_of_nonneg_left (h103.trans hgc) hc₂.le
        _ = m := by field_simp
    have hγh : c₂ * Scales.d₀' g * g ≤ 1 / 2 := by
      rw [hγ]
      calc c₂ * g ^ (103 / 100 : ℝ) ≤ c₂ * (1 / (2 * c₂)) :=
            mul_le_mul_of_nonneg_left (h103.trans hgh) hc₂.le
        _ = 1 / 2 := by field_simp
    rw [min_eq_right hγm, min_eq_left hγh, hγ]
    have : C₀ * (Real.exp (-(1 / 32 * g ^ (-(39 / 1000 : ℝ)))) +
        2 * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ)))) +
        Real.exp (-(c'' / 2 * g ^ (-(50 / 1000 : ℝ))))) =
        C₀ * Real.exp (-(1 / 32 * g ^ (-(39 / 1000 : ℝ)))) +
          C₀ * (2 * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))) +
          C₀ * Real.exp (-(c'' / 2 * g ^ (-(50 / 1000 : ℝ)))) := by ring
    rw [this]
    linarith
  · -- the residual estimate against the exterior couplings
    have e : 32 * Real.pi * g / (c₂ * Scales.d₀' g * g) * g =
        32 * Real.pi / c₂ * g ^ (97 / 100 : ℝ) := by
      have hd' := hd.ne'
      have hg' := hg.ne'
      have hc₂' := hc₂.ne'
      calc 32 * Real.pi * g / (c₂ * Scales.d₀' g * g) * g
          = 32 * Real.pi * (g ^ (97 / 100 : ℝ) * Scales.d₀' g) / (c₂ * Scales.d₀' g) := by
            rw [← hgd]; field_simp
        _ = 32 * Real.pi / c₂ * g ^ (97 / 100 : ℝ) := by field_simp
    have t1 : 32 * Real.pi * g / m * g ≤ 1 / 60 := by
      have hgg : g * g ≤ m / (1920 * Real.pi) := by
        calc g * g ≤ 1 * (m / (1920 * Real.pi)) := mul_le_mul hg1 hgm hg.le zero_le_one
          _ = m / (1920 * Real.pi) := one_mul _
      calc 32 * Real.pi * g / m * g = 32 * Real.pi / m * (g * g) := by ring
        _ ≤ 32 * Real.pi / m * (m / (1920 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hgg (by positivity)
        _ = 1 / 60 := by field_simp; ring
    have t2 : 32 * Real.pi / c₂ * g ^ (97 / 100 : ℝ) ≤ 1 / 60 := by
      calc 32 * Real.pi / c₂ * g ^ (97 / 100 : ℝ) ≤ 32 * Real.pi / c₂ * (c₂ / (1920 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = 1 / 60 := by field_simp; ring
    have : (32 * Real.pi * g / m + 32 * Real.pi * g / (c₂ * Scales.d₀' g * g) + 8) * g =
        32 * Real.pi * g / m * g + 32 * Real.pi * g / (c₂ * Scales.d₀' g * g) * g + 8 * g := by
      ring
    rw [this, e]
    linarith
  · -- `e^{−cs/g}(1 + λ) ≤ τ/20`
    have hH : Scales.H₀ g = g ^ (-(54 / 1000 : ℝ)) := rfl
    have hinv : cs / g = cs * g ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    have hcs2 : 2 * Scales.H₀ g ≤ cs / g := by
      rw [hinv, hH]
      calc 2 * g ^ (-(54 / 1000 : ℝ)) = cs * (2 / cs * g ^ (-(54 / 1000 : ℝ))) := by
            field_simp
        _ ≤ cs * g ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left h7 hcs.le
    have hlog : Real.log 40 ≤ Scales.H₀ g := h8
    have hexp : Real.exp (-(cs / g)) ≤ Real.exp (-Scales.H₀ g) / 40 := by
      rw [show Real.exp (-Scales.H₀ g) / 40 = Real.exp (-Scales.H₀ g - Real.log 40) by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.2 (by linarith)
    have hτ : Scales.τ g = Real.exp (-Scales.H₀ g) := rfl
    rw [hτ]
    have h0 := Real.exp_pos (-(cs / g))
    calc Real.exp (-(cs / g)) * (1 + g ^ M) ≤ Real.exp (-(cs / g)) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) h0.le
      _ ≤ Real.exp (-Scales.H₀ g) / 40 * 2 := mul_le_mul_of_nonneg_right hexp (by norm_num)
      _ = Real.exp (-Scales.H₀ g) / 20 := by ring

end LTSmallExp.Comparison.BandGaps.GapsConst

namespace LTSmallExp.Comparison.BandGaps

open MeasureTheory
open LTFixedRank (L2)

/-- **The estimate at one band for small `g`** (lines 1561–1573): with `C_J`, `c_J = cs` and
`M₁ = Cs + 2` depending only on `c₁`, `c₂`, `Cs` and `cs`, for `M ≥ M₁` and all small `g` the
estimate at one band holds with `λ = g^M` on every band with `S.g = g` satisfying `GapHyp` with the
gaps `min(c₁, 1)`, `c₂ d g`, `1/2`, the off-site constant of `GapHypStatement` and `ηR = g`, and
with an inner coupling constant at most `κc.CI/16π`. -/
theorem screen_le_real_eventually (h₁ : ScreenLeRealStatement) {c₁ c₂ C₀ c'' : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₀ : 0 < C₀) (hc'' : 0 < c'') {κc : BandConsts}
    (hCI : 0 < κc.CI) {Cs cs : ℝ} (hCs : 0 < Cs) (hcs : 0 < cs) :
    ∃ CJ cJ M₁ : ℝ, 0 < CJ ∧ 0 < cJ ∧ ∀ M : ℝ, M₁ ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ {ι : Type} [Fintype ι] (S : BandSites ι) (ν β x : ℝ), S.g = g →
        GapHyp S κc ν β x (min c₁ 1) (c₂ * Scales.d₀' g * g) (1 / 2)
          (C₀ * (Real.exp (-(Scales.K g / 32)) + 2 * Real.exp (-(1 / (2 * g))) +
            Real.exp (-(c'' * Scales.J g / 2)))) g →
        (∃ C' : ℝ, C' ≤ 1 / (16 * Real.pi) * κc.CI ∧ ∀ cc : ι → ℝ,
          ∫ y, S.midPiece y *
            ((∑ i ∈ S.active, cc i • reL2 (S.actField κc i x) : L2) : Plane → ℝ) y ^ 2 ≤
          C' * ∑ i ∈ S.active, S.innerW i * cc i ^ 2) →
        ∀ f : BandSrc ι,
          S.screenForm (g ^ M) κc Cs cs x f ≤
            (S.bandData (g ^ M) { κc with CJ := CJ, cJ := cJ }).realForm Finset.univ x
              (S.Φ κc x f) (S.Φ κc x f) := by
  refine ⟨2 * Real.pi * (Cs + 1) + 16 / min c₁ 1 + 16 / c₂, cs, Cs + 2, by positivity, hcs,
    fun M hM => ?_⟩
  filter_upwards [GapsConst.eventually_numerics hc₁ hc₂ hC₀ hc'' hCs hcs hM] with g hnum
  intro ι _ S ν β x hSg hgap hinner f
  obtain ⟨hg0, hg12, hγS, hlam, n1, n2, n3, n4, n5, n6⟩ := hnum
  subst hSg
  exact h₁ S κc ν β x (S.g ^ M) Cs cs (2 * Real.pi * (Cs + 1) + 16 / min c₁ 1 + 16 / c₂) cs
    (1 / (16 * Real.pi)) (min c₁ 1) (c₂ * Scales.d₀' S.g * S.g) (1 / 2)
    (C₀ * (Real.exp (-(Scales.K S.g / 32)) + 2 * Real.exp (-(1 / (2 * S.g))) +
      Real.exp (-(c'' * Scales.J S.g / 2)))) S.g
    hgap hg0 hg12 (lt_min hc₁ one_pos) hγS le_rfl hlam hCI n1 n2
    (le_of_eq (mul_one_div_cancel (by positivity))) n3 n4 n5 n6 hinner f

end LTSmallExp.Comparison.BandGaps
