import LTSmallExp.Comparison.Reduction.BandOffsumP
import LTSmallExp.Comparison.Reduction.BandOffsumBands
import LTSmallExp.Comparison.Fields.SiteVecUniform

/-!
# Section 10: (offsum) from its parts (lines 1711–1775)

The band term `offTerm` is at most `offQN` plus the `PᵀP` part: the supremum of a sum is at most
the sum of the suprema, and the diagonal of `PᵀP` enters only at the marks `|z_k| ≤ 11d/20`.
The slow receivers give `e^{−c'dK}(G + D')` (`OffsumPStatement`). The active pairs give
`e^{−K/16} Σ_{i ≠ j active} L(v_ij)²` in every band (`PairPartStatement`, `PairHypStatement`),
and summed over the bands at most `10 e^{−K/16}` times the pair part of `2G`
(`PairBandSumStatement`). Since `G, D' ≥ 0` and `dK = g^{−0.009} → ∞`, both are absorbed in
`e^{−c'dK}(G + D')` with `c' = min(c'_P, 1/32)/2`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumParts

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The band term is at most `offQN` plus the `PᵀP` part. -/
theorem offTerm_le (S : BandSites ι) (κc : BandConsts) :
    S.offTerm κc ≤ S.offQN κc +
      ((⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z))) +
        ∑ k ∈ Finset.univ.filter fun k => |S.zmk k| ≤ 11 / 20 * Scales.d₀' S.g,
          ENNReal.ofReal ‖S.PtP κc (S.zmk k) k k‖) := by
  have h : (⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow 3 (S.Qm κc z) +
      schattenPow (3 / 2) (S.NtN κc z) + schattenPow (3 / 2) (S.PtP κc z))) ≤
      (⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow 3 (S.Qm κc z) +
        schattenPow (3 / 2) (S.NtN κc z))) +
      ⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z)) :=
    iSup₂_le fun z hz => ENNReal.ofReal_add_le.trans (add_le_add
      (le_iSup₂ (f := fun z (_ : z ∈ bandRect (Scales.d₀' S.g)) =>
        ENNReal.ofReal (schattenPow 3 (S.Qm κc z) + schattenPow (3 / 2) (S.NtN κc z))) z hz)
      (le_iSup₂ (f := fun z (_ : z ∈ bandRect (Scales.d₀' S.g)) =>
        ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z))) z hz))
  rw [BandSites.offTerm, BandSites.offQN, Finset.sum_filter, Finset.sum_add_distrib]
  exact (add_le_add h le_rfl).trans_eq (add_add_add_comm _ _ _ _)

/-- The weighted band sums of `X_n ≤ Q_n + P_n` with `Q_n ≤ e p_n`. -/
theorem tsum_le_of_parts {w X Q P : ℤ → ℝ≥0∞} (p : ℤ → ℝ) (e a b : ℝ≥0∞)
    (hX : ∀ n, X n ≤ Q n + P n) (hQ : ∀ n, Q n ≤ e * ENNReal.ofReal (p n))
    (hs : ∑' n, w n * ENNReal.ofReal (p n) ≤ a) (hP : ∑' n, w n * P n ≤ b) :
    ∑' n, w n * X n ≤ e * a + b := by
  calc ∑' n, w n * X n ≤ ∑' n, (e * (w n * ENNReal.ofReal (p n)) + w n * P n) := by
        refine tsum_le_tsum fun n => ?_
        calc w n * X n ≤ w n * (e * ENNReal.ofReal (p n) + P n) := by
              gcongr
              exact (hX n).trans (add_le_add (hQ n) le_rfl)
          _ = e * (w n * ENNReal.ofReal (p n)) + w n * P n := by ring
    _ = e * ∑' n, w n * ENNReal.ofReal (p n) + ∑' n, w n * P n := by
        rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ e * a + b := by gcongr

/-- `rd ≤ 1/10` and `e^{−c₁dK} + 20e^{−K/16} ≤ e^{−c'dK}`, `c' = min(c₁, 1/32)/2`, as `g → 0`. -/
theorem eventually_consts {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∀ᶠ g in 𝓝[>] 0, r g * Scales.d₀' g ≤ 1 / 10 ∧
      Real.exp (-(c₁ * Scales.d₀' g * Scales.K g)) + 20 * Real.exp (-(Scales.K g / 16)) ≤
        Real.exp (-(min c₁ (1 / 32) / 2 * Scales.d₀' g * Scales.K g)) := by
  have hm1 := min_le_left c₁ (1 / 32)
  have hm2 := min_le_right c₁ (1 / 32)
  have hc₂ : 0 < min c₁ (1 / 32) / 2 := by positivity
  filter_upwards [(Scales.tendsto_rpow_neg_atTop (a := 9 / 1000) (by norm_num)).eventually_ge_atTop
      (1 / (min c₁ (1 / 32) / 2)), Scales.tendsto_K.eventually_ge_atTop 1000,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num)] with g hT hK hg
  obtain ⟨hg0, hg1⟩ := hg
  set c₂ := min c₁ (1 / 32) / 2 with hc₂def
  have hd0 : 0 < Scales.d₀' g := Real.rpow_pos_of_pos hg0 _
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg0.le (by linarith) (by norm_num)
  have hdK : Scales.d₀' g * Scales.K g = g ^ (-(9 / 1000 : ℝ)) := by
    unfold Scales.d₀' Scales.K
    rw [← Real.rpow_add hg0]
    norm_num
  refine ⟨?_, ?_⟩
  · show 2 * g * Scales.d₀' g ≤ 1 / 10
    nlinarith [mul_le_mul_of_nonneg_left hd1 (by linarith : (0 : ℝ) ≤ 2 * g)]
  have hdK0 : 0 ≤ Scales.d₀' g * Scales.K g := mul_nonneg hd0.le (by linarith)
  have hT1 : 1 ≤ c₂ * Scales.d₀' g * Scales.K g := by
    rw [mul_assoc, hdK]
    have := (div_le_iff₀ hc₂).1 hT
    linarith
  set E := Real.exp (-(c₂ * Scales.d₀' g * Scales.K g)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : 2 * E ≤ 1 := by
    have h1 := Real.add_one_le_exp (c₂ * Scales.d₀' g * Scales.K g)
    have h2 : Real.exp (c₂ * Scales.d₀' g * Scales.K g) * E = 1 := by
      rw [hE, ← Real.exp_add]
      simp
    nlinarith [mul_le_mul_of_nonneg_right
      (show 2 ≤ Real.exp (c₂ * Scales.d₀' g * Scales.K g) by linarith) hE0.le]
  have h1 : Real.exp (-(c₁ * Scales.d₀' g * Scales.K g)) ≤ E * E := by
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * c₂ ≤ c₁ by linarith) hdK0]
  have h2 : 40 * Real.exp (-(Scales.K g / 16)) ≤ E := by
    have h3 : 40 ≤ Real.exp (3 / 64 * Scales.K g) := by
      have := Real.add_one_le_exp (3 / 64 * Scales.K g)
      linarith
    have h4 : Real.exp (3 / 64 * Scales.K g) * Real.exp (-(Scales.K g / 16)) =
        Real.exp (-(Scales.K g / 64)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h5 : Real.exp (-(Scales.K g / 64)) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.2 ?_
      have : c₂ * Scales.d₀' g ≤ 1 / 64 := by
        nlinarith [mul_le_mul_of_nonneg_left hd1 hc₂.le]
      nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ Scales.K g by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(Scales.K g / 16))).le]
  nlinarith [mul_le_mul_of_nonneg_left hE2 hE0.le]

open Classical in
theorem pairG_nonneg (pl : ι → ℝ) (x : ι → Plane) (r d : ℝ) (hpl : ∀ i, 0 ≤ pl i) :
    0 ≤ ∑ i, ∑ j, if i ≠ j ∧ sgap pl i j ≤ 4 * d then
      min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 else 0 :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (le_min (hpl i) (hpl j)) _) (sq_nonneg _)
    · exact le_rfl

/-- The absorption: `e₂ · 10W + e₁ Z ≤ e Z` for `s, W ≥ 0`, `s + W/2 ≤ Z`, `e₁ + 20e₂ ≤ e`. -/
theorem absorb {X : ℝ≥0∞} {s W Z e₁ e₂ e : ℝ} (hs : 0 ≤ s) (hW : 0 ≤ W)
    (hZ : s + 1 / 2 * W ≤ Z) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he : e₁ + 20 * e₂ ≤ e)
    (hX : X ≤ ENNReal.ofReal e₂ * ENNReal.ofReal (10 * W) + ENNReal.ofReal (e₁ * Z)) :
    X ≤ ENNReal.ofReal (e * Z) := by
  have hZ0 : 0 ≤ Z := by linarith
  refine hX.trans ?_
  rw [← ENNReal.ofReal_mul he₂, ← ENNReal.ofReal_add (by positivity) (mul_nonneg he₁ hZ0)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_right he hZ0, mul_le_mul_of_nonneg_left hZ he₂,
    mul_nonneg he₂ hs]

end OffsumParts

open Classical OffsumParts in
/-- **(offsum) from its parts** (lines 1711–1775). -/
theorem band_offsum_of_parts (hP : OffsumPStatement) (hpair : PairPartStatement)
    (hhyp : PairHypStatement) (hsum : PairBandSumStatement) : OffsumStatement := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c₁, hc₁, hP'⟩ := hP c β hc hβ κc hρ hρ1 hcξ hCξ
  refine ⟨min c₁ (1 / 32) / 2, by positivity, fun ν c₀ CZ hν hν2 hc₀ hCZ => ?_⟩
  filter_upwards [hP' ν c₀ CZ hν hν2 hc₀ hCZ, hpair β ν hβ hν hν2 κc hρ hρ1 hCξ,
    hhyp c β ν c₀ CZ hc hβ hν hν2 hc₀ hCZ κc, PairEntry.siteDens_of_siteHyp hβ hν hν2,
    eventually_consts hc₁, self_mem_nhdsWithin] with g hPg hQN hPH hSD hE (hg : 0 < g)
  intro ι _ cfg hb hh hsv
  have hPHn := hPH ι cfg hb hh hsv
  have hpl : ∀ i, 0 < cfg.pl g i := fun i => by
    have h : 0 < pole ((cfg.bandSites g c₀ CZ β 0).Y i) :=
      (hSD _ _ _ _ ((hPHn 0).site i)).pole_pos
    rw [← (hPHn 0).pl_eq i] at h
    exact h
  have hact : ∀ (n : ℤ) (i : ι), i ∈ (cfg.bandSites g c₀ CZ β n).active ↔
      |Real.log (cfg.pl g i) - Scales.d₀' g * n| ≤ 2 * Scales.d₀' g := fun n i => by
    show i ∈ cfg.active g (bandMom g n) ↔ _
    rw [Config.active, Finset.mem_filter, Config.IsActive, Config.mark, bandMom,
      Real.log_div (hpl i).ne' (Real.exp_pos _).ne', Real.log_exp]
    simp
  have hs := hsum ι (cfg.pl g) cfg.x (r g) (Scales.d₀' g)
    (fun n => (cfg.bandSites g c₀ CZ β n).active) hpl (LTFixedRank.Exps.r_pos hg).le
    (Real.rpow_pos_of_pos hg _) hE.1 hact
  have key := tsum_le_of_parts
    (w := fun n : ℤ => ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))))
    (X := fun n => (cfg.bandSites g c₀ CZ β n).offTerm κc)
    (fun n => (cfg.bandSites g c₀ CZ β n).pairSum)
    (ENNReal.ofReal (Real.exp (-(Scales.K g / 16)))) _ _ (fun n => offTerm_le _ κc)
    (fun n => (hQN ι (cfg.bandSites g c₀ CZ β n) rfl (hPHn n)).trans_eq
      (ENNReal.ofReal_mul (Real.exp_pos _).le)) hs (hPg ι cfg hb hh hsv)
  have hD : 0 ≤ cfg.Dprime g :=
    add_nonneg (cfg.surplus_nonneg g hg hb) (Finset.sum_nonneg fun i _ => cfg.dfc_nonneg g hg hb i)
  have heS : ∀ i, 0 ≤ cfg.eSelf g κc i := fun i =>
    respEnergy_nonneg (fun y => mul_nonneg hg.le (Finset.sum_nonneg fun j _ =>
      div_nonneg (cfg.C_nonneg g j y) (integral_nonneg (cfg.C_nonneg g j)))) _
  have hself : 0 ≤ ∑ i, cfg.pl g i ^ r g * cfg.eSelf g κc i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (cfg.pl_nonneg g i) _) (heS i)
  exact absorb hself (pairG_nonneg (cfg.pl g) cfg.x (r g) (Scales.d₀' g) (cfg.pl_nonneg g))
    (le_add_of_nonneg_right hD) (Real.exp_pos _).le (Real.exp_pos _).le hE.2 key

open Classical OffsumParts in
/-- **(offsum) from its parts, compact case** (lines 1711–1775, 1712). -/
theorem CompactConfig.band_offsum_of_parts (hP : CompactOffsumPStatement)
    (hpair : PairPartStatement) (hhyp : CompactPairHypStatement) (hsum : PairBandSumStatement) :
    CompactOffsumStatement := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c₁, hc₁, hP'⟩ := hP β hβ κc hρ hρ1 hcξ hCξ
  refine ⟨min c₁ (1 / 32) / 2, by positivity, fun ν hν hν2 => ?_⟩
  filter_upwards [hP' ν hν hν2, hpair β ν hβ hν hν2 κc hρ hρ1 hCξ, hhyp β ν hβ hν hν2 κc,
    eventually_consts hc₁, self_mem_nhdsWithin] with g hPg hQN hPH hE (hg : 0 < g)
  intro ι _ cc hh hsv
  have hPHn := hPH ι cc hh hsv
  have hact : ∀ (n : ℤ) (i : ι), i ∈ (cc.bandSites g n).active ↔
      |Real.log (cc.t i) - Scales.d₀' g * n| ≤ 2 * Scales.d₀' g := fun n i => by
    show i ∈ cc.active g (bandMom g n) ↔ _
    rw [CompactConfig.active, Finset.mem_filter, bandMom,
      Real.log_div (hh.t_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]
    simp
  have hs := hsum ι cc.t cc.x (r g) (Scales.d₀' g) (fun n => (cc.bandSites g n).active)
    hh.t_pos (LTFixedRank.Exps.r_pos hg).le (Real.rpow_pos_of_pos hg _) hE.1 hact
  have key := tsum_le_of_parts
    (w := fun n : ℤ => ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))))
    (X := fun n => (cc.bandSites g n).offTerm κc) (fun n => (cc.bandSites g n).pairSum)
    (ENNReal.ofReal (Real.exp (-(Scales.K g / 16)))) _ _ (fun n => offTerm_le _ κc)
    (fun n => (hQN ι (cc.bandSites g n) rfl (hPHn n)).trans_eq
      (ENNReal.ofReal_mul (Real.exp_pos _).le)) hs (hPg ι cc hh hsv)
  have heS : ∀ i, 0 ≤ cc.eSelf g κc i := fun i =>
    respEnergy_nonneg (fun y => mul_nonneg hg.le (Finset.sum_nonneg fun j _ =>
      div_nonneg ((cc.siteHyp hh j).core_nonneg y)
        (integral_nonneg (cc.siteHyp hh j).core_nonneg))) _
  have hself : 0 ≤ ∑ i, cc.t i ^ r g * cc.eSelf g κc i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hh.t_pos i).le _) (heS i)
  exact absorb hself (pairG_nonneg cc.t cc.x (r g) (Scales.d₀' g) fun i => (hh.t_pos i).le)
    le_rfl (Real.exp_pos _).le (Real.exp_pos _).le hE.2 key

end LTSmallExp.Comparison
