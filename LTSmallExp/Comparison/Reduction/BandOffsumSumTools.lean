import LTSmallExp.Comparison.Reduction.BandOffsumPair

/-!
# Section 10: (offsum), the active pairs summed over the bands

(paper, lines 1707–1725.) Tools for summing the bound `e^{−K/16} Σ_{i ≠ j active} L(v_ij)²` of
one band over the bands `κ_n = e^{dn}`, where the active sites are those with
`|log p_i − dn| ≤ 2d`: an ordered pair is active in at most five bands, in each of them
`κ_n^r ≤ 2 min(p_i, p_j)^r` (for `rd ≤ 1/4`), and both sites active forces `s_ij ≤ 4d`.

* `mem_Icc_of_band`, `card_filter_band_le`: the `n` with `|y − dn| ≤ 2d` lie in five consecutive
  integers.
* `exp_band_le`: `e^{r dn} ≤ 2p^r` when `|log p − dn| ≤ 2d`.
* `sgap_le_of_band`: `s_ij ≤ 4d` when both sites are active in one band.
* `sum_band_pairs_le`: `Σ_{n ∈ A} e^{r dn} Σ_{i ≠ j ∈ act n} F_ij ≤
  10 Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r F_ij` for `F ≥ 0`.
* `tsum_band_pairs_le`: its form over all bands in `ℝ≥0∞`.
* `tsum_pairSum_le`: the same for `BandSites.pairSum` of a family of bands, and its forms
  `Config.tsum_pairSum_le`, `CompactConfig.tsum_pairSum_le` for the bands of a configuration and
  of a compact configuration.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace OffsumBands

/-! ### Counting bands -/

/-- If `|y − dn| ≤ 2d`, then `n` lies within two of `⌊y/d⌋`. -/
theorem mem_Icc_of_band {d y : ℝ} (hd : 0 < d) {n : ℤ} (hn : |y - d * n| ≤ 2 * d) :
    n ∈ Finset.Icc (⌊y / d⌋ - 2) (⌊y / d⌋ + 2) := by
  have h1 := Int.floor_le (y / d)
  have h2 := Int.lt_floor_add_one (y / d)
  have h3 := abs_le.1 hn
  have h4 : y / d - 2 ≤ (n : ℝ) := by
    have : (y / d - 2) * d ≤ n * d := by
      rw [sub_mul, div_mul_cancel₀ y hd.ne']
      linarith
    exact le_of_mul_le_mul_right this hd
  have h5 : (n : ℝ) ≤ y / d + 2 := by
    have : (n : ℝ) * d ≤ (y / d + 2) * d := by
      rw [add_mul, div_mul_cancel₀ y hd.ne']
      linarith
    exact le_of_mul_le_mul_right this hd
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊y / d⌋ - 2 : ℤ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast this
  · have : (n : ℝ) < ((⌊y / d⌋ + 3 : ℤ) : ℝ) := by
      push_cast
      linarith
    have : n < ⌊y / d⌋ + 3 := by exact_mod_cast this
    omega

/-- At most five integers `n` have `|y − dn| ≤ 2d`. -/
theorem card_filter_band_le {d : ℝ} (hd : 0 < d) (y : ℝ) (A : Finset ℤ) :
    (A.filter fun n : ℤ => |y - d * n| ≤ 2 * d).card ≤ 5 := by
  calc (A.filter fun n : ℤ => |y - d * n| ≤ 2 * d).card
      ≤ (Finset.Icc (⌊y / d⌋ - 2) (⌊y / d⌋ + 2)).card := by
        refine Finset.card_le_card fun n hn => ?_
        exact mem_Icc_of_band hd (Finset.mem_filter.1 hn).2
    _ = 5 := by
        rw [Int.card_Icc, show ⌊y / d⌋ + 2 + 1 - (⌊y / d⌋ - 2) = 5 by ring]
        rfl

/-- `e^{r dn} ≤ 2p^r` when `|log p − dn| ≤ 2d`, `0 ≤ r` and `rd ≤ 1/4`. -/
theorem exp_band_le {r d p : ℝ} (hr : 0 ≤ r) (hrd : r * d ≤ 1 / 4) (hp : 0 < p) {n : ℤ}
    (hn : |Real.log p - d * n| ≤ 2 * d) : Real.exp (r * (d * n)) ≤ 2 * p ^ r := by
  rw [Real.rpow_def_of_pos hp]
  have h1 : r * (d * n) ≤ Real.log p * r + 2 * (r * d) := by
    have h := mul_le_mul_of_nonneg_left
      (show d * n ≤ Real.log p + 2 * d by linarith [(abs_le.1 hn).1]) hr
    linarith
  have h2 : Real.exp (2 * (r * d)) ≤ 2 := by
    have := Real.log_two_gt_d9
    calc Real.exp (2 * (r * d)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log two_pos
  calc Real.exp (r * (d * n)) ≤ Real.exp (Real.log p * r + 2 * (r * d)) := Real.exp_le_exp.2 h1
    _ = Real.exp (2 * (r * d)) * Real.exp (Real.log p * r) := by rw [Real.exp_add, mul_comm]
    _ ≤ 2 * Real.exp (Real.log p * r) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- Two sites active in one band have `s_ij ≤ 4d`. -/
theorem sgap_le_of_band {ι : Type*} {pl : ι → ℝ} (hpos : ∀ i, 0 < pl i) {d : ℝ} {n : ℤ}
    {i j : ι} (hi : |Real.log (pl i) - d * n| ≤ 2 * d) (hj : |Real.log (pl j) - d * n| ≤ 2 * d) :
    sgap pl i j ≤ 4 * d := by
  rw [sgap, Real.log_div (hpos i).ne' (hpos j).ne']
  have := abs_sub_le (Real.log (pl i)) (d * n) (Real.log (pl j))
  rw [abs_sub_comm (d * n)] at this
  linarith

/-! ### The sum over the bands -/

variable {ι : Type*} [Fintype ι]

open Classical in
theorem sum_sum_mem (s : Finset ι) (F : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, F i j = ∑ i, ∑ j, if i ∈ s ∧ j ∈ s then F i j else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have h1 : Finset.univ.filter (· ∈ s) = s := by
    ext i
    simp
  have h2 : ∑ i ∈ Finset.univ.filter (· ∉ s), ∑ j, (if i ∈ s ∧ j ∈ s then F i j else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => (Finset.mem_filter.1 hi).2 h.1
  rw [h1, h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have h3 : ∑ j ∈ Finset.univ.filter (· ∉ s), (if i ∈ s ∧ j ∈ s then F i j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => ite_eq_right fun h => (Finset.mem_filter.1 hj).2 h.2
  rw [h1, h3, add_zero]
  exact Finset.sum_congr rfl fun j hj => (ite_eq_left ⟨hi, hj⟩).symm

open Classical in
/-- **The ordered active pairs summed over a finite set of bands**: if `i ∈ act n` implies
`|log p_i − dn| ≤ 2d`, then for `F ≥ 0`
`Σ_{n ∈ A} e^{r dn} Σ_{i ≠ j ∈ act n} F_ij ≤ 10 Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r F_ij`. -/
theorem sum_band_pairs_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hrd : r * d ≤ 1 / 4)
    (pl : ι → ℝ) (hpos : ∀ i, 0 < pl i) (act : ℤ → Finset ι)
    (hact : ∀ n i, i ∈ act n → |Real.log (pl i) - d * n| ≤ 2 * d)
    (F : ι → ι → ℝ) (hF : ∀ i j, 0 ≤ F i j) (A : Finset ℤ) :
    ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0) ≤
      10 * ∑ i, ∑ j,
        (if i ≠ j ∧ sgap pl i j ≤ 4 * d then min (pl i) (pl j) ^ r * F i j else 0) := by
  have hL : ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0) =
      ∑ i, ∑ j, ∑ n ∈ A, (if i ∈ act n ∧ j ∈ act n then
        Real.exp (r * (d * n)) * (if i ≠ j then F i j else 0) else 0) := by
    calc _ = ∑ n ∈ A, ∑ i, ∑ j, (if i ∈ act n ∧ j ∈ act n then
          Real.exp (r * (d * n)) * (if i ≠ j then F i j else 0) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sum_sum_mem, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hL, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · rw [ite_eq_right (show ¬(i ≠ j) from fun h => h hij)]
    have h0 : ∀ n ∈ A, (if i ∈ act n ∧ j ∈ act n then
        Real.exp (r * (d * n)) * 0 else 0) = 0 := fun n _ => by
      rw [mul_zero, ite_self]
    rw [Finset.sum_eq_zero h0,
      ite_eq_right (show ¬(i ≠ j ∧ sgap pl i j ≤ 4 * d) from fun h => h.1 hij), mul_zero]
  rw [ite_eq_left (show i ≠ j from hij)]
  by_cases hs : sgap pl i j ≤ 4 * d
  · rw [ite_eq_left (show i ≠ j ∧ sgap pl i j ≤ 4 * d from ⟨hij, hs⟩)]
    obtain ⟨m, hm⟩ : ∃ m, m = min (pl i) (pl j) ^ r * F i j := ⟨_, rfl⟩
    have hterm : ∀ n ∈ A.filter fun n => i ∈ act n ∧ j ∈ act n,
        Real.exp (r * (d * n)) * F i j ≤ 2 * m := by
      intro n hn
      obtain ⟨hni, hnj⟩ := (Finset.mem_filter.1 hn).2
      have he : Real.exp (r * (d * n)) ≤ 2 * min (pl i) (pl j) ^ r := by
        rcases min_choice (pl i) (pl j) with h | h
        · rw [h]
          exact exp_band_le hr hrd (hpos i) (hact n i hni)
        · rw [h]
          exact exp_band_le hr hrd (hpos j) (hact n j hnj)
      have := mul_le_mul_of_nonneg_right he (hF i j)
      rw [hm]
      linarith
    have hcard : (A.filter fun n => i ∈ act n ∧ j ∈ act n).card ≤ 5 := by
      refine le_trans (Finset.card_le_card fun n hn => ?_)
        (card_filter_band_le hd (Real.log (pl i)) A)
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hact n i hn.2.1⟩
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact mul_nonneg (Real.rpow_nonneg (le_min (hpos i).le (hpos j).le) _) (hF i j)
    calc ∑ n ∈ A, (if i ∈ act n ∧ j ∈ act n then Real.exp (r * (d * n)) * F i j else 0)
        = ∑ n ∈ A.filter fun n => i ∈ act n ∧ j ∈ act n, Real.exp (r * (d * n)) * F i j := by
          rw [Finset.sum_filter]
      _ ≤ ∑ _n ∈ A.filter fun n => i ∈ act n ∧ j ∈ act n, 2 * m := Finset.sum_le_sum hterm
      _ = (A.filter fun n => i ∈ act n ∧ j ∈ act n).card * (2 * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (2 * m) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = 10 * (min (pl i) (pl j) ^ r * F i j) := by rw [hm]; ring
  · rw [ite_eq_right (show ¬(i ≠ j ∧ sgap pl i j ≤ 4 * d) from fun h => hs h.2), mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun n _ => ite_eq_right fun h => ?_)
    exact absurd (sgap_le_of_band hpos (hact n i h.1) (hact n j h.2)) hs

open Classical in
/-- **The ordered active pairs summed over all bands**, in `ℝ≥0∞`: with `c ≥ 0`,
`Σ_n e^{r dn} c Σ_{i ≠ j ∈ act n} F_ij ≤ 10c Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r F_ij`. -/
theorem tsum_band_pairs_le {r d c : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hrd : r * d ≤ 1 / 4)
    (hc : 0 ≤ c) (pl : ι → ℝ) (hpos : ∀ i, 0 < pl i) (act : ℤ → Finset ι)
    (hact : ∀ n i, i ∈ act n → |Real.log (pl i) - d * n| ≤ 2 * d)
    (F : ι → ι → ℝ) (hF : ∀ i j, 0 ≤ F i j) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r * (d * n))) *
        ENNReal.ofReal (c * ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0)) ≤
      ENNReal.ofReal (10 * c * ∑ i, ∑ j,
        (if i ≠ j ∧ sgap pl i j ≤ 4 * d then min (pl i) (pl j) ^ r * F i j else 0)) := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = Finset.univ.biUnion fun i =>
      Finset.Icc (⌊Real.log (pl i) / d⌋ - 2) (⌊Real.log (pl i) / d⌋ + 2) := ⟨_, rfl⟩
  have hact0 : ∀ n ∉ T, act n = ∅ := by
    intro n hn
    refine Finset.eq_empty_of_forall_notMem fun i hi => hn ?_
    rw [hT, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, mem_Icc_of_band hd (hact n i hi)⟩
  have hb0 : ∀ n, 0 ≤ ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0) := fun n =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hF i j
      · exact le_rfl
  rw [tsum_eq_sum (s := T) fun n hn => by rw [hact0 n hn]; simp]
  have e : ∀ n ∈ T, ENNReal.ofReal (Real.exp (r * (d * n))) *
      ENNReal.ofReal (c * ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0)) =
      ENNReal.ofReal (Real.exp (r * (d * n)) *
        (c * ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0))) := fun n _ =>
    (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg fun n _ =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg hc (hb0 n))]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := sum_band_pairs_le hr hd hrd pl hpos act hact F hF T
  calc ∑ n ∈ T, Real.exp (r * (d * n)) *
        (c * ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0))
      = c * ∑ n ∈ T, Real.exp (r * (d * n)) *
          ∑ i ∈ act n, ∑ j ∈ act n, (if i ≠ j then F i j else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ c * (10 * ∑ i, ∑ j,
          (if i ≠ j ∧ sgap pl i j ≤ 4 * d then min (pl i) (pl j) ^ r * F i j else 0)) :=
        mul_le_mul_of_nonneg_left key hc
    _ = _ := by ring

open Classical in
/-- **`BandSites.pairSum` summed over the bands**: for a family of bands `κ_n = e^{dn}` with
common poles and centers whose active sites have `|log(p_i/κ_n)| ≤ 2d`,
`Σ_n κ_n^r c Σ_{i ≠ j active} L(v_ij)² ≤ 10c Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r L(v_ij)²`. -/
theorem tsum_pairSum_le {r d c : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hrd : r * d ≤ 1 / 4)
    (hc : 0 ≤ c) (S : ℤ → BandSites ι) (pl : ι → ℝ) (x : ι → Plane) (hpos : ∀ i, 0 < pl i)
    (hκ : ∀ n, (S n).κ = Real.exp (d * n)) (hpl : ∀ n, (S n).pl = pl) (hx : ∀ n, (S n).x = x)
    (hact : ∀ n i, i ∈ (S n).active → |Real.log (pl i / (S n).κ)| ≤ 2 * d) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r * (d * n))) * ENNReal.ofReal (c * (S n).pairSum) ≤
      ENNReal.ofReal (10 * c * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * d then
        min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 else 0)) := by
  have hact' : ∀ n i, i ∈ (S n).active → |Real.log (pl i) - d * n| ≤ 2 * d := by
    intro n i hi
    have h := hact n i hi
    rwa [hκ, Real.log_div (hpos i).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have e : ∀ n, (S n).pairSum = ∑ i ∈ (S n).active, ∑ j ∈ (S n).active,
      (if i ≠ j then Lfun (vdist pl x i j) ^ 2 else 0) := fun n => by
    rw [BandSites.pairSum, hpl, hx]
  simp_rw [e]
  exact tsum_band_pairs_le hr hd hrd hc pl hpos (fun n => (S n).active) hact'
    (fun i j => Lfun (vdist pl x i j) ^ 2) (fun i j => sq_nonneg _)

end OffsumBands

open LTFixedRank.Exps (r)

open Classical in
/-- **`BandSites.pairSum` summed over the bands of a configuration**:
`Σ_n κ_n^r c Σ_{i ≠ j active} L(v_ij)² ≤ 10c Σ_{i ≠ j, s_ij ≤ 4d} min(p_i, p_j)^r L(v_ij)²`. -/
theorem Config.tsum_pairSum_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c : ℝ}
    (c₀ CZ β : ℝ) (hr : 0 ≤ r g) (hd : 0 < Scales.d₀' g) (hrd : r g * Scales.d₀' g ≤ 1 / 4)
    (hc : 0 ≤ c) (hpos : ∀ i, 0 < cfg.pl g i) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
        ENNReal.ofReal (c * (cfg.bandSites g c₀ CZ β n).pairSum) ≤
      ENNReal.ofReal (10 * c * ∑ i, ∑ j,
        (if i ≠ j ∧ sgap (cfg.pl g) i j ≤ 4 * Scales.d₀' g then
          min (cfg.pl g i) (cfg.pl g j) ^ r g * Lfun (vdist (cfg.pl g) cfg.x i j) ^ 2 else 0)) :=
  OffsumBands.tsum_pairSum_le hr hd hrd hc (fun n => cfg.bandSites g c₀ CZ β n) (cfg.pl g) cfg.x
    hpos (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ hi => (Finset.mem_filter.1 hi).2

open Classical in
/-- **`BandSites.pairSum` summed over the bands of a compact configuration** (`p_i = t_i`). -/
theorem CompactConfig.tsum_pairSum_le {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g c : ℝ}
    (hr : 0 ≤ r g) (hd : 0 < Scales.d₀' g) (hrd : r g * Scales.d₀' g ≤ 1 / 4) (hc : 0 ≤ c)
    (hpos : ∀ i, 0 < cc.t i) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
        ENNReal.ofReal (c * (cc.bandSites g n).pairSum) ≤
      ENNReal.ofReal (10 * c * ∑ i, ∑ j,
        (if i ≠ j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g then
          min (cc.t i) (cc.t j) ^ r g * Lfun (vdist cc.t cc.x i j) ^ 2 else 0)) :=
  OffsumBands.tsum_pairSum_le hr hd hrd hc (fun n => cc.bandSites g n) cc.t cc.x hpos
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ hi => (Finset.mem_filter.1 hi).2

end LTSmallExp.Comparison
