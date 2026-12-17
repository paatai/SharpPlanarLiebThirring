import LTSmallExp.Comparison.TraceExp.ElimOnesideSib

/-!
# Section 10, (oneside): the bad squares of the residual near an active site

Paper, lines 1694–1700. Fix a band `κ = κ_n`, an active site `i` and `ρ ≥ λ a_i` with
`19/20 ≤ λ ≤ 1`. A bad square `Q` of the residual within `T/3` of `κ x_i` meets a band sibling
disk: otherwise `R ≤ R_d` on `Q` by (iii.c), and `R_d` is too cheap to have a bad square
(`exists_gt_of_bad`). For `β > 0` the band sibling disks have radius at most one (`Small.disk_le`),
so each meets at most `9π` squares, and a square meeting the disk of `(y_s, τ_s)` is at band
distance at least `κ|x_i - y_s| - 3 ≥ (L_i + 9)/a_i - 3` from `κ x_i`. The siblings are
`cJ/t_i`-separated, so the shells `L_i + 9 + k ≤ p_i |y_s - x_i| < L_i + 10 + k` hold
`O(T/J)` of them (`sum_level_annulus_le`). When `L_i = T` the siblings are at band distance
`> T/3 + 3` and there is nothing to count.

* `Small c β c₀ cL g`: the smallness conditions on `g` used in the proof of (oneside).
* `site_bounds`: for an active site, `p_i ≤ 1.1 κ`, `κ ≤ 1.1 p_i`, `p_i, t_i` within `2%`, and
  `p_i ≥ (1 - e^{-cJ}) t_i`.
* `near_bad_le`: `Σ_{Q bad for R, d(κx_i, Q) < T/3} L(ρ d(κx_i, Q))²
  ≤ Csib e^{(1-λ)T} (T/J²) 1_{L_i < T} e^{-2L_i}`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

namespace Oneside

/-- The smallness conditions on `g` used in the proof of (oneside); `cL` is the constant of
`c/g ≤ L₁`. -/
structure Small (c β c₀ cL g : ℝ) : Prop where
  g_pos : 0 < g
  g_le : g ≤ 1 / 2
  d_le : Scales.d₀' g ≤ 1 / 40
  T_ge : 100 ≤ Scales.T₀ g
  eps_le : Real.exp (-(c * Scales.J g)) * (Scales.T₀ g + 10) ≤ 1
  cJ_ge : 2 ≤ c * Scales.J g
  disk_le : 2 * Real.exp (-(4 * β) / g) * Scales.T₀ g ≤ c * Scales.J g
  Rd_small : 8 * Scales.δ c₀ g * (g / cL) < g ^ 40
  g_tiny : 150000 * g ≤ 1 / 20

namespace Small

variable {c β c₀ cL g : ℝ}

theorem g_lt_one (hs : Small c β c₀ cL g) : g < 1 := by linarith [hs.g_le]

theorem eps_le' (hs : Small c β c₀ cL g) : Real.exp (-(c * Scales.J g)) ≤ 1 / 110 := by
  have h1 := hs.eps_le
  have h2 := hs.T_ge
  have h3 := Real.exp_pos (-(c * Scales.J g))
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem exp_eps_le (hs : Small c β c₀ cL g) :
    Real.exp (Real.exp (-(c * Scales.J g))) ≤ 51 / 50 := by
  have h1 := hs.eps_le'
  have h0 := Real.exp_pos (-(c * Scales.J g))
  have h2 := Real.abs_exp_sub_one_le (x := Real.exp (-(c * Scales.J g)))
    (by rw [abs_of_pos h0]; linarith)
  rw [abs_of_pos h0] at h2
  linarith [le_abs_self (Real.exp (Real.exp (-(c * Scales.J g))) - 1)]

theorem exp_two_d_le (hs : Small c β c₀ cL g) : Real.exp (2 * Scales.d₀' g) ≤ 11 / 10 := by
  have h0 := Scales.d₀'_pos hs.g_pos
  have h1 := hs.d_le
  have h2 := Real.abs_exp_sub_one_le (x := 2 * Scales.d₀' g) (by rw [abs_of_pos (by positivity)]; linarith)
  rw [abs_of_pos (by positivity : 0 < 2 * Scales.d₀' g)] at h2
  linarith [le_abs_self (Real.exp (2 * Scales.d₀' g) - 1)]

end Small

/-- Bounds for an active site: `p_i ≤ 1.1 κ`, `κ ≤ 1.1 p_i`, `p_i ≤ 1.02 t_i`, `t_i ≤ 1.02 p_i` and
`(1 - e^{-cJ}) t_i ≤ p_i`. -/
theorem site_bounds {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hs : Small c β c₀ cL g) {κ : ℝ} (hκ : 0 < κ)
    {i : ι} (hi : cfg.IsActive g κ i) :
    cfg.pl g i ≤ 11 / 10 * κ ∧ κ ≤ 11 / 10 * cfg.pl g i ∧ cfg.pl g i ≤ 51 / 50 * cfg.t i ∧
      cfg.t i ≤ 51 / 50 * cfg.pl g i ∧
      (1 - Real.exp (-(c * Scales.J g))) * cfg.t i ≤ cfg.pl g i := by
  have hp := cfg.pl_pos hs.g_pos hb h i
  have ht := hb.t_pos i
  have hd := hs.exp_two_d_le
  have he := hs.exp_eps_le
  have hact : |Real.log (cfg.pl g i / κ)| ≤ 2 * Scales.d₀' g := hi
  have hpc := h.pole_close i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := (Real.log_le_iff_le_exp (div_pos hp hκ)).1 ((le_abs_self _).trans hact)
    rw [div_le_iff₀ hκ] at this
    nlinarith
  · have h1 : Real.log (κ / cfg.pl g i) ≤ 2 * Scales.d₀' g := by
      rw [← inv_div, Real.log_inv]; exact (neg_le_abs _).trans hact
    have := (Real.log_le_iff_le_exp (div_pos hκ hp)).1 h1
    rw [div_le_iff₀ hp] at this
    nlinarith
  · have := (Real.log_le_iff_le_exp (div_pos hp ht)).1 ((le_abs_self _).trans hpc)
    rw [div_le_iff₀ ht] at this
    nlinarith
  · have h1 : Real.log (cfg.t i / cfg.pl g i) ≤ Real.exp (-(c * Scales.J g)) := by
      rw [← inv_div, Real.log_inv]; exact (neg_le_abs _).trans hpc
    have := (Real.log_le_iff_le_exp (div_pos ht hp)).1 h1
    rw [div_le_iff₀ hp] at this
    nlinarith
  · have h1 : -Real.exp (-(c * Scales.J g)) ≤ Real.log (cfg.pl g i / cfg.t i) :=
      neg_le_of_abs_le hpc
    have h2 : Real.exp (-Real.exp (-(c * Scales.J g))) ≤ cfg.pl g i / cfg.t i := by
      rw [← Real.exp_log (div_pos hp ht)]; exact Real.exp_le_exp.2 h1
    have h3 := Real.add_one_le_exp (-Real.exp (-(c * Scales.J g)))
    rw [le_div_iff₀ ht] at h2
    nlinarith

/-- The constant of the near bad squares of the residual. -/
def Csib (c : ℝ) : ℝ := 1200 * Real.pi * Real.exp (-10) / c ^ 2

theorem Csib_pos {c : ℝ} (hc : 0 < c) : 0 < Csib c := by
  unfold Csib; positivity

/-- The final arithmetic of `near_bad_le`. -/
theorem near_arith {σ L T J c E F : ℝ} (hc : 0 < c) (hJ : 0 < J) (hσ : c * J / 2 ≤ σ)
    (hL : c * J ≤ L) (hT : 24 ≤ T) (hE : 0 < E) (hF : 0 < F) :
    (1 + 2) ^ 2 * Real.pi * (2 * Real.exp 8 * E *
      (2 * (8 * (2 * (T / 2) + 1) / σ * (Real.exp (-18) * F) / (10 + L)))) ≤
      Csib c * E * (T / J ^ 2) * F := by
  have hcJ : 0 < c * J := mul_pos hc hJ
  have hσ0 : 0 < σ := by linarith
  have hL0 : 0 < 10 + L := by linarith
  have he : Real.exp 8 * Real.exp (-18) = Real.exp (-10) := by
    rw [← Real.exp_add]; norm_num
  have hπ := Real.pi_pos
  have h10 := Real.exp_pos (-10)
  have h1 : c ^ 2 * J ^ 2 ≤ 2 * (σ * (10 + L)) := by
    have : c * J * (c * J) ≤ 2 * σ * (10 + L) := by nlinarith
    nlinarith
  have hX : 0 < σ * (10 + L) := by positivity
  have key : (T + 1) * (c ^ 2 * J ^ 2) ≤ (1200 / 288) * T * (σ * (10 + L)) := by
    have h2 : (T + 1) * (c ^ 2 * J ^ 2) ≤ (T + 1) * (2 * (σ * (10 + L))) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (T + 1) * (2 * (σ * (10 + L))) ≤ (1200 / 288) * T * (σ * (10 + L)) := by
      nlinarith
    linarith
  unfold Csib
  rw [show (1 + 2 : ℝ) ^ 2 * Real.pi * (2 * Real.exp 8 * E *
      (2 * (8 * (2 * (T / 2) + 1) / σ * (Real.exp (-18) * F) / (10 + L)))) =
      288 * Real.pi * (Real.exp 8 * Real.exp (-18)) * E * F * ((T + 1) / (σ * (10 + L))) by
    field_simp; ring, he]
  rw [show 1200 * Real.pi * Real.exp (-10) / c ^ 2 * E * (T / J ^ 2) * F =
      288 * Real.pi * Real.exp (-10) * E * F * ((1200 / 288) * T / (c ^ 2 * J ^ 2)) by
    field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith


/-- The weights of the siblings of an active site (the last step of `near_bad_le`). -/
theorem near_weights_le (sib : Finset (Plane × ℝ)) (x : Plane) {κ pl t L T J c lam ε : ℝ}
    (hκ : 0 < κ) (hp : 0 < pl) (ht : 0 < t) (hc : 0 < c) (hJ : 0 < J)
    (hpk : pl ≤ 11 / 10 * κ) (hpt : pl ≤ 51 / 50 * t) (htp : t ≤ 51 / 50 * pl)
    (htp' : (1 - ε) * t ≤ pl) (hT : 100 ≤ T) (hε0 : 0 < ε) (hε : ε ≤ 1 / 110)
    (hεT : ε * (T + 10) ≤ 1) (hcJ : 2 ≤ c * J) (hLge : c * J ≤ L) (hLle : L ≤ T)
    (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1)
    (hsep : ∀ s ∈ sib, ∀ s' ∈ sib, s ≠ s' → c * J / t ≤ dist s.1 s'.1)
    (hdist : ∀ s ∈ sib, (if L < T then L + 10 else T) / t ≤ dist s.1 x) :
    ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * ∑ s ∈ sib, (if κ * dist x s.1 - 3 < T / 3 then
      ENNReal.ofReal (Lfun (lam * (pl / κ) * (κ * dist x s.1 - 3)) ^ 2) else 0) ≤
    ENNReal.ofReal (Csib c * Real.exp ((1 - lam) * T) * (T / J ^ 2) *
      (if L < T then Real.exp (-(2 * L)) else 0)) := by
  classical
  set a := pl / κ with ha
  have ha0 : 0 < a := div_pos hp hκ
  have haκ : a * κ = pl := by rw [ha]; field_simp
  have ha1 : a ≤ 11 / 10 := by rw [ha, div_le_iff₀ hκ]; linarith
  have hl00 : 0 ≤ lam := by linarith
  set G : Plane × ℝ → ℝ≥0∞ := fun s => if κ * dist x s.1 - 3 < T / 3 then
    ENNReal.ofReal (Lfun (lam * a * (κ * dist x s.1 - 3)) ^ 2) else 0 with hG
  by_cases hL : L < T
  swap
  · -- `L_i = T`: the siblings are too far
    have ht' : t ≤ 561 / 500 * κ := by linarith
    have hz : ∀ s ∈ sib, G s = 0 := by
      intro s hs'
      have h1 := hdist s hs'
      simp only [hL, ite_false] at h1
      rw [div_le_iff₀ ht, dist_comm] at h1
      have h4 : T ≤ 561 / 500 * (κ * dist x s.1) :=
        calc T ≤ dist x s.1 * t := h1
          _ ≤ dist x s.1 * (561 / 500 * κ) :=
            mul_le_mul_of_nonneg_left ht' dist_nonneg
          _ = 561 / 500 * (κ * dist x s.1) := by ring
      have h2 : ¬ (κ * dist x s.1 - 3 < T / 3) := by
        rw [not_lt]
        linarith
      simp only [hG, h2, ite_false]
    rw [Finset.sum_eq_zero hz, mul_zero]
    exact zero_le
  simp only [hL, ite_true]
  set K₁ := 2 * Real.exp 8 * Real.exp ((1 - lam) * T) with hK₁
  set w : Plane × ℝ → ℝ := fun s => pl * dist s.1 (x) with hw
  have hw9 : ∀ s ∈ sib, L + 9 ≤ w s := fun s hs' => by
    have h1 := hdist s hs'
    simp only [hL, ite_true] at h1
    rw [div_le_iff₀ ht] at h1
    have h2 : (1 - ε) * (L + 10) ≤ w s :=
      calc (1 - ε) * (L + 10)
          ≤ (1 - ε) * (dist s.1 (x) * t) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = dist s.1 (x) * ((1 - ε) * t) := by ring
        _ ≤ dist s.1 (x) * pl := mul_le_mul_of_nonneg_left htp' dist_nonneg
        _ = w s := by simp only [hw]; ring
    have h3 : ε * (L + 10) ≤ ε * (T + 10) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0.le
    linear_combination h2 + h3 + hεT
  have hGle : ∀ s ∈ sib, G s ≤ if w s ≤ T / 2 then
      ENNReal.ofReal (K₁ * (Real.exp (-(2 * w s)) / (1 + w s))) else 0 := fun s hs' => by
    simp only [hG]
    split_ifs with h1 h2
    · refine ENNReal.ofReal_le_ofReal ?_
      have e : lam * a * (κ * dist x s.1 - 3) = lam * (w s - 3 * a) := by
        simp only [hw]; rw [← haκ, dist_comm]; ring
      rw [e]
      exact Lfun_sq_sib_le (by linarith [hw9 s hs']) (by linarith) hl0 hl1 h2
    · exfalso
      apply h2
      have e : w s = a * (κ * dist x s.1) := by
        simp only [hw]; rw [← haκ, dist_comm]; ring
      rw [e]
      nlinarith
    · exact zero_le
    · exact zero_le
  have hsum1 : ∑ s ∈ sib, G s ≤ ENNReal.ofReal (K₁ * ∑ s ∈ sib.filter (fun s => w s ≤ T / 2),
      Real.exp (-(2 * w s)) / (1 + w s)) := by
    calc ∑ s ∈ sib, G s ≤ ∑ s ∈ sib, (if w s ≤ T / 2 then
          ENNReal.ofReal (K₁ * (Real.exp (-(2 * w s)) / (1 + w s))) else 0) :=
          Finset.sum_le_sum hGle
      _ = ∑ s ∈ sib.filter (fun s => w s ≤ T / 2),
          ENNReal.ofReal (K₁ * (Real.exp (-(2 * w s)) / (1 + w s))) :=
          (Finset.sum_filter _ _).symm
      _ = ENNReal.ofReal (∑ s ∈ sib.filter (fun s => w s ≤ T / 2),
          K₁ * (Real.exp (-(2 * w s)) / (1 + w s))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro s hs'
          have := hw9 s (Finset.mem_filter.1 hs').1
          have : 0 < 1 + w s := by linarith
          positivity
      _ = _ := by rw [Finset.mul_sum]
  -- the level sum
  set σ := c * J * pl / t with hσ
  have hσge : c * J / 2 ≤ σ := by
    rw [hσ, le_div_iff₀ ht]
    have : (1 - ε) * t ≤ pl := htp'
    nlinarith
  have hσle : σ / 2 ≤ L + 9 := by
    rw [hσ, div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hlev := sum_level_annulus_le (sib.filter (fun s => w s ≤ T / 2))
    (fun s => pl • s.1) (pl • x) (σ := σ) (L := L)
    (Tm := T / 2) (by linarith) hσle (by linarith) (by linarith)
    (fun s hs' => by
      have hdd : dist (pl • s.1) (pl • x) = w s := by
        simp only [hw]; rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
      rw [hdd]
      exact ⟨hw9 s (Finset.mem_filter.1 hs').1, (Finset.mem_filter.1 hs').2⟩)
    (fun s hs' s' hs'' hne => by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
      have h1 := hsep s (Finset.mem_filter.1 hs').1 s' (Finset.mem_filter.1 hs'').1 hne
      rw [div_le_iff₀ ht] at h1
      rw [hσ, div_le_iff₀ ht]
      calc c * J * pl = pl * (c * J) := by ring
        _ ≤ pl * (dist s.1 s'.1 * t) := mul_le_mul_of_nonneg_left h1 hp.le
        _ = pl * dist s.1 s'.1 * t := by ring)
  have hdd : ∀ s, dist (pl • s.1) (pl • x) = w s := fun s => by
    simp only [hw]; rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
  simp only [hdd] at hlev
  calc ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * ∑ s ∈ sib, G s
      ≤ ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * ENNReal.ofReal (K₁ *
          ∑ s ∈ sib.filter (fun s => w s ≤ T / 2), Real.exp (-(2 * w s)) / (1 + w s)) :=
        mul_le_mul_right hsum1 _
    _ ≤ ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * ENNReal.ofReal (K₁ *
          (2 * (8 * (2 * (T / 2) + 1) / σ * Real.exp (-(2 * (L + 9))) /
            (10 + L)))) := by
        gcongr
    _ = ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi * (K₁ *
          (2 * (8 * (2 * (T / 2) + 1) / σ * (Real.exp (-18) * Real.exp (-(2 * L))) /
            (10 + L))))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        congr 2; ring_nf
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hK₁]
        exact near_arith hc hJ hσge (by linarith) (by linarith) (Real.exp_pos _) (Real.exp_pos _)

/-- **The bad squares of the residual near an active site** (paper, lines 1694–1700). -/
theorem near_bad_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hcL : 0 < cL)
    (hL1 : cL / g ≤ L1 g) (hs : Small c β c₀ cL g)
    (n : ℤ) {i : ι} (hi : cfg.IsActive g (bandMom g n) i) {lam : ℝ}
    (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1) :
    ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2)
        (Config.bandScale (bandMom g n) (cfg.R g)) Q ∧
        infDist (bandMom g n • cfg.x i) (unitSquare Q) < Scales.T₀ g / 3 then
      ENNReal.ofReal (Lfun (lam * (cfg.pl g i / bandMom g n) *
        infDist (bandMom g n • cfg.x i) (unitSquare Q)) ^ 2) else 0) ≤
    ENNReal.ofReal (Csib c * Real.exp ((1 - lam) * Scales.T₀ g) *
      (Scales.T₀ g / Scales.J g ^ 2) *
      (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0)) := by
  classical
  obtain ⟨sib, Rd, hRd, hprice, hcover, hτ, hsep, hdist⟩ := h.siblings i
  have hg := hs.g_pos
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set κ := bandMom g n with hκdef
  set T := Scales.T₀ g with hTdef
  set J := Scales.J g with hJdef
  have hJ : 0 < J := Scales.J_pos hg
  have hp : 0 < cfg.pl g i := cfg.pl_pos hg hb h i
  have ht : 0 < cfg.t i := hb.t_pos i
  obtain ⟨hpk, hkp, hpt, htp, htp'⟩ := site_bounds cfg hb h hs hκ hi
  have hT := hs.T_ge
  have hε := hs.eps_le'
  have hεT := hs.eps_le
  have hε0 := Real.exp_pos (-(c * J))
  have hcJ := hs.cJ_ge
  have hLge := h.aper_ge i
  have hLle := h.aper_le i
  set a := cfg.pl g i / κ with ha
  have ha0 : 0 < a := div_pos hp hκ
  have ha1 : a ≤ 11 / 10 := by rw [ha, div_le_iff₀ hκ]; linarith
  have haκ : a * κ = cfg.pl g i := by rw [ha]; field_simp
  have hl00 : 0 ≤ lam := by linarith
  -- the weight of one sibling
  set G : Plane × ℝ → ℝ≥0∞ := fun s => if κ * dist (cfg.x i) s.1 - 3 < T / 3 then
    ENNReal.ofReal (Lfun (lam * a * (κ * dist (cfg.x i) s.1 - 3)) ^ 2) else 0 with hG
  -- the siblings are at band distance at least `3`
  have hfar : ∀ s ∈ sib, 10 / cfg.t i ≤ dist s.1 (cfg.x i) := fun s hs' => by
    refine le_trans ?_ (hdist s hs')
    refine div_le_div_of_nonneg_right ?_ ht.le
    split_ifs <;> linarith
  have hfar3 : ∀ s ∈ sib, 3 ≤ κ * dist (cfg.x i) s.1 := fun s hs' => by
    have h1 := hfar s hs'
    rw [div_le_iff₀ ht, dist_comm] at h1
    nlinarith
  -- the band price of `R_d`
  have hP : ∫⁻ x, ENNReal.ofReal (Rd x ^ (1 + g)) ≤
      ENNReal.ofReal (Scales.δ c₀ g * cfg.t i ^ r g / L1 g) := by
    have hL1pos : 0 < L1 g := (div_pos hcL hg).trans_le hL1
    have hint := integrable_rpow_p hg hRd.nonneg hRd.memLp
    show ∫⁻ x, ENNReal.ofReal (Rd x ^ p g) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (hRd.nonneg x) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hL1pos, mul_comm]
    rw [price_eq] at hprice
    exact hprice
  have hsmall : (κ ^ (2 * g))⁻¹ * (Scales.δ c₀ g * cfg.t i ^ r g / L1 g) <
      (g ^ 20) ^ (1 + g) / 4 := by
    have hL1pos : 0 < L1 g := (div_pos hcL hg).trans_le hL1
    have h1 : (κ ^ (2 * g))⁻¹ * cfg.t i ^ (2 * g) ≤ 2 := by
      rw [inv_mul_eq_div, ← Real.div_rpow ht.le hκ.le]
      have h2 : cfg.t i / κ ≤ 2 := by rw [div_le_iff₀ hκ]; nlinarith
      calc (cfg.t i / κ) ^ (2 * g) ≤ 2 ^ (2 * g) :=
            Real.rpow_le_rpow (by positivity) h2 (by linarith)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.g_le])
        _ = 2 := Real.rpow_one 2
    have h3 : 1 / L1 g ≤ g / cL := by
      rw [div_le_div_iff₀ hL1pos hcL]; rw [div_le_iff₀ hg] at hL1; linarith
    have h4 : g ^ (40 : ℝ) ≤ (g ^ 20) ^ (1 + g) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      exact Real.rpow_le_rpow_of_exponent_ge hg (by linarith [hs.g_le])
        (by push_cast; nlinarith [hs.g_le])
    have h5 := hs.Rd_small
    rw [show (g : ℝ) ^ 40 = g ^ (40 : ℝ) by norm_cast] at h5
    have hδ := Scales.δ_pos c₀ g
    calc (κ ^ (2 * g))⁻¹ * (Scales.δ c₀ g * cfg.t i ^ r g / L1 g)
        = Scales.δ c₀ g * ((κ ^ (2 * g))⁻¹ * cfg.t i ^ (2 * g)) * (1 / L1 g) := by
          rw [show r g = 2 * g from rfl]; ring
      _ ≤ Scales.δ c₀ g * 2 * (g / cL) := by gcongr
      _ < g ^ (40 : ℝ) / 4 := by linarith
      _ ≤ (g ^ 20) ^ (1 + g) / 4 := by gcongr
  -- Step 1: a near bad square is dominated by the siblings meeting it
  have hQ : ∀ Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (Config.bandScale κ (cfg.R g)) Q ∧
      infDist (κ • cfg.x i) (unitSquare Q) < T / 3 then
      ENNReal.ofReal (Lfun (lam * a * infDist (κ • cfg.x i) (unitSquare Q)) ^ 2) else 0) ≤
      ∑ s ∈ sib, (if (unitSquare Q ∩ ball (κ • s.1) 1).Nonempty then (1 : ℝ≥0∞) else 0) * G s := by
    intro Q
    split_ifs with hQ'
    swap
    · exact zero_le
    obtain ⟨hbad, hnear⟩ := hQ'
    have hP₀ : 0 ≤ Scales.δ c₀ g * cfg.t i ^ r g / L1 g := by
      have := Scales.δ_pos c₀ g
      have := (div_pos hcL hg).trans_le hL1
      positivity
    obtain ⟨y, hyQ, hy⟩ := exists_gt_of_bad (cfg.R_nonneg g) hRd.nonneg hκ (by positivity) hg
      (by linarith [hs.g_le]) hP₀ hP hsmall hbad
    have hyx : dist (κ⁻¹ • y) (cfg.x i) < 2 * T / cfg.t i := by
      have h1 := dist_lt_of_infDist_lt hnear hyQ
      rw [← dist_inv_smul hκ] at h1
      rw [lt_div_iff₀ ht]
      have h2 : 0 ≤ dist (κ⁻¹ • y) (cfg.x i) := dist_nonneg
      nlinarith
    obtain ⟨s, hs_mem, hys⟩ : ∃ s ∈ sib, dist (κ⁻¹ • y) s.1 < Real.exp (-(4 * β) / g) / s.2 := by
      by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      exact absurd (hcover _ hyx hcon) (not_le.2 hy)
    have hτs := (hτ s hs_mem).1
    have hτpos : 0 < s.2 := lt_of_lt_of_le (by positivity) hτs
    have hys1 : dist y (κ • s.1) < 1 := by
      rw [← dist_inv_smul hκ]
      have hdisk := hs.disk_le
      have he4 := Real.exp_pos (-(4 * β) / g)
      have h1 : κ * Real.exp (-(4 * β) / g) ≤ s.2 := by
        have h2 : c * J * cfg.t i / T ≤ s.2 := hτs
        rw [div_le_iff₀ (by linarith)] at h2
        have h3 : κ * Real.exp (-(4 * β) / g) * T ≤ c * J * cfg.t i := by nlinarith
        have h4 : κ * Real.exp (-(4 * β) / g) * T ≤ s.2 * T := by linarith
        exact le_of_mul_le_mul_right h4 (by linarith)
      calc κ * dist (κ⁻¹ • y) s.1 < κ * (Real.exp (-(4 * β) / g) / s.2) :=
            mul_lt_mul_of_pos_left hys hκ
        _ = κ * Real.exp (-(4 * β) / g) / s.2 := by ring
        _ ≤ 1 := by rw [div_le_one hτpos]; exact h1
    have hD : κ * dist (cfg.x i) s.1 - 3 ≤ infDist (κ • cfg.x i) (unitSquare Q) := by
      have h1 := infDist_unitSquare_ge hyQ (κ • cfg.x i)
      have h2 : dist (κ • cfg.x i) (κ • s.1) = κ * dist (cfg.x i) s.1 := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hκ]
      have h3 := dist_triangle (κ • cfg.x i) y (κ • s.1)
      linarith
    have hGs : ENNReal.ofReal (Lfun (lam * a * infDist (κ • cfg.x i) (unitSquare Q)) ^ 2) ≤ G s := by
      have hc3 : κ * dist (cfg.x i) s.1 - 3 < T / 3 := lt_of_le_of_lt hD hnear
      simp only [hG, hc3, ite_true]
      refine ENNReal.ofReal_le_ofReal (Lfun_sq_anti ?_ ?_)
      · exact mul_nonneg (mul_nonneg hl00 ha0.le) (by linarith [hfar3 s hs_mem])
      · exact mul_le_mul_of_nonneg_left hD (mul_nonneg hl00 ha0.le)
    calc _ ≤ G s := hGs
      _ = (if (unitSquare Q ∩ ball (κ • s.1) 1).Nonempty then (1 : ℝ≥0∞) else 0) * G s := by
          have hne : (unitSquare Q ∩ ball (κ • s.1) 1).Nonempty := ⟨y, hyQ, mem_ball.2 hys1⟩
          simp only [hne, ite_true, one_mul]
      _ ≤ _ := Finset.single_le_sum (f := fun s' =>
          (if (unitSquare Q ∩ ball (κ • s'.1) 1).Nonempty then (1 : ℝ≥0∞) else 0) * G s')
          (fun _ _ => zero_le) hs_mem
  -- Step 3: the weights of the siblings
  have hGsum : ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * ∑ s ∈ sib, G s ≤
      ENNReal.ofReal (Csib c * Real.exp ((1 - lam) * T) * (T / J ^ 2) *
        (if cfg.aper i < T then Real.exp (-(2 * cfg.aper i)) else 0)) :=
    near_weights_le sib (cfg.x i) hκ hp ht hc hJ hpk hpt htp htp' hT hε0 hε hεT hcJ hLge hLle
      hl0 hl1 hsep hdist
  -- Step 2: swap the sums and count the squares meeting each disk
  calc _ = ∑' Q : Fin 2 → ℤ, (if g ^ 20 < sqLpNorm (1 + g / 2) (Config.bandScale κ (cfg.R g)) Q ∧
        infDist (κ • cfg.x i) (unitSquare Q) < T / 3 then
        ENNReal.ofReal (Lfun (lam * a * infDist (κ • cfg.x i) (unitSquare Q)) ^ 2) else 0) := by
        rfl
    _ ≤ ∑' Q : Fin 2 → ℤ, ∑ s ∈ sib,
        (if (unitSquare Q ∩ ball (κ • s.1) 1).Nonempty then (1 : ℝ≥0∞) else 0) * G s :=
        tsum_le_tsum hQ
    _ = ∑ s ∈ sib, ∑' Q : Fin 2 → ℤ,
        (if (unitSquare Q ∩ ball (κ • s.1) 1).Nonempty then (1 : ℝ≥0∞) else 0) * G s :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = ∑ s ∈ sib, (∑' Q : Fin 2 → ℤ,
        (if (unitSquare Q ∩ ball (κ • s.1) 1).Nonempty then (1 : ℝ≥0∞) else 0)) * G s := by
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ ∑ s ∈ sib, ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * G s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_left (tsum_unitSquare_meet_le _ zero_le_one) _
    _ = ENNReal.ofReal ((1 + 2) ^ 2 * Real.pi) * ∑ s ∈ sib, G s := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := hGsum

end Oneside

end LTSmallExp.Comparison
