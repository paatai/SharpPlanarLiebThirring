import LTSmallExp.Comparison.TraceExp.Summation
import LTSmallExp.Comparison.TraceExp.PairSaving
import LTSmallExp.Comparison.TraceExp.PairSavingKernel

/-!
# Section 10: the summation over the bands, bookkeeping

(paper, lines 1847–1885.) The parts of the summation that do not depend on the band data.

* The band weight `w(x) = e^{rx} χ₀(x/d)` is at most `2` for `rd ≤ 1`, vanishes for
  `|x| > 11d/20`, and at the marks `z = log p − dn` of a pole `p` it sums to
  `Σ_n κ_n^r w(log p − dn) = p^r`, `κ_n = e^{dn}` (`hasSum_bandWeight_log`), from
  `Σ_n χ₀(· − n) = 1`.
* A site is active (`|log p − dn| ≤ 2d`) in at most five bands, so
  `Σ_{n active} κ_n^r ≤ 10 p^r` for `rd ≤ 1/10` (`sum_bands_mult_le`).
* Sums over the active sites of the bands, weighted by `κ_n^r w(z_i)`, become sums over the
  sites weighted by `p_i^r` (`sum_bands_weight`).
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace LTSmallExp.Comparison

namespace AssemblySum

/-! ### The band weight -/

theorem bandBump_le_one (x : ℝ) : bandBump x ≤ 1 := by
  have h0 : bandBump (x - ((0 : ℤ) : ℝ)) ≤ 1 :=
    le_hasSum (hasSum_bandBump x) 0 fun n _ => bandBump_nonneg _
  simpa using h0

theorem bandWeight_eq_zero {r d x : ℝ} (hd : 0 < d) (hx : 11 / 20 * d < |x|) :
    bandWeight r d x = 0 := by
  by_contra h
  have hm := support_bandWeight r hd (Function.mem_support.2 h)
  rw [mem_Icc] at hm
  have : |x| ≤ 11 / 20 * d := abs_le.2 hm
  linarith

theorem exp_le_two {t : ℝ} (ht : t ≤ 11 / 20) : Real.exp t ≤ 2 := by
  have h2 : (11 / 20 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  calc Real.exp t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

theorem bandWeight_le_two {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hrd : r * d ≤ 1) (x : ℝ) :
    bandWeight r d x ≤ 2 := by
  by_cases hx : 11 / 20 * d < |x|
  · rw [bandWeight_eq_zero hd hx]
    norm_num
  rw [not_lt] at hx
  have hrx : r * x ≤ 11 / 20 := by
    calc r * x ≤ r * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hr
      _ ≤ r * (11 / 20 * d) := mul_le_mul_of_nonneg_left hx hr
      _ = 11 / 20 * (r * d) := by ring
      _ ≤ 11 / 20 := by nlinarith
  calc bandWeight r d x = Real.exp (r * x) * bandBump (x / d) := rfl
    _ ≤ 2 * 1 := mul_le_mul (exp_le_two hrx) (bandBump_le_one _) (bandBump_nonneg _) (by norm_num)
    _ = 2 := by norm_num

/-- `Σ_n κ_n^r w(log p − dn) = p^r` (paper, line 1779). -/
theorem hasSum_bandWeight_log {r d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    HasSum (fun n : ℤ => Real.exp (r * (d * n)) * bandWeight r d (Real.log p - d * n))
      (p ^ r) := by
  have h := (hasSum_bandBump (Real.log p / d)).mul_left (p ^ r)
  rw [mul_one] at h
  convert h using 1
  funext n
  have e : (Real.log p - d * n) / d = Real.log p / d - n := by
    field_simp
  rw [bandWeight, e, Real.rpow_def_of_pos hp, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integral_bandWeight_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hrd : r * d ≤ 1) :
    ∫ x, bandWeight r d x ≤ 3 * d := by
  set s : Set ℝ := Icc (-(11 / 20 * d)) (11 / 20 * d)
  have hmaj : ∀ x, bandWeight r d x ≤ s.indicator (fun _ => (2 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact bandWeight_le_two hr hd hrd x
    · rw [indicator_of_notMem hx]
      have : x ∉ Function.support (bandWeight r d) := fun h => hx (support_bandWeight r hd h)
      rw [Function.notMem_support] at this
      rw [this]
  have hfin : volume s ≠ ⊤ := by
    simp [s, Real.volume_Icc]
  have hint : Integrable (s.indicator (fun _ => (2 : ℝ))) :=
    (integrableOn_const hfin).integrable_indicator measurableSet_Icc
  calc ∫ x, bandWeight r d x ≤ ∫ x, s.indicator (fun _ => (2 : ℝ)) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => bandWeight_nonneg r d x) hint
          (Eventually.of_forall hmaj)
    _ = 11 / 10 * d * 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
    _ ≤ 3 * d := by linarith

/-! ### Bands and active sites -/

variable {ι : Type*} [Fintype ι]

/-- `Σ_n κ_n^r Σ_{i active} w(z_i) f_i = Σ_i p_i^r f_i`, `z_i = log p_i − dn`: a site with
`w(z_i) ≠ 0` is active (`|z_i| < 11d/20 ≤ 2d`), and its active bands lie in `A`. -/
theorem sum_bands_weight {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) {r d : ℝ} (hd : 0 < d)
    {A : Finset ℤ} {act : ℤ → Finset ι}
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d)
    (hA : ∀ n i, i ∈ act n → n ∈ A) (f : ι → ℝ) :
    ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, bandWeight r d (Real.log (pl i) - d * n) * f i =
      ∑ i, pl i ^ r * f i := by
  classical
  have key : ∀ i, ∑ n ∈ A.filter (fun n => i ∈ act n),
      Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) = pl i ^ r := by
    intro i
    refine ((hasSum_bandWeight_log (r := r) hd (hpl i)).unique
      (hasSum_sum_of_ne_finset_zero fun n hn => ?_)).symm
    have hn' : i ∉ act n := fun hi => hn (Finset.mem_filter.2 ⟨hA n i hi, hi⟩)
    rw [hact, not_le] at hn'
    rw [bandWeight_eq_zero hd (by linarith), mul_zero]
  calc ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, bandWeight r d (Real.log (pl i) - d * n) * f i
      = ∑ n ∈ A, ∑ i, if i ∈ act n then
          Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) * f i else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ n ∈ A, if i ∈ act n then
          Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) * f i else 0 :=
        Finset.sum_comm
    _ = ∑ i, pl i ^ r * f i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, ← key i, Finset.sum_mul]

omit [Fintype ι] in
open Classical in
/-- A site is active in at most five bands: `Σ_{n ∈ A, i active} κ_n^r ≤ 10 p_i^r` for
`0 ≤ rd ≤ 1/10`. -/
theorem sum_bands_mult_le {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) {r d : ℝ} (hr : 0 ≤ r)
    (hd : 0 < d) (hrd : r * d ≤ 1 / 10) (A : Finset ℤ) {act : ℤ → Finset ι}
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d) (i : ι) :
    ∑ n ∈ A.filter (fun n => i ∈ act n), Real.exp (r * (d * n)) ≤ 10 * pl i ^ r := by
  set a := Real.log (pl i)
  have hsub : A.filter (fun n => i ∈ act n) ⊆ Finset.Icc ⌈(a - 2 * d) / d⌉ ⌊(a + 2 * d) / d⌋ := by
    intro n hn
    rw [Finset.mem_filter, hact] at hn
    obtain ⟨h1, h2⟩ := abs_le.1 hn.2
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hd, le_div_iff₀ hd]
    constructor <;> linarith
  have hcard : (Finset.Icc ⌈(a - 2 * d) / d⌉ ⌊(a + 2 * d) / d⌋).card ≤ 5 := by
    rw [Int.card_Icc]
    have h1 : (⌊(a + 2 * d) / d⌋ : ℝ) ≤ (a + 2 * d) / d := Int.floor_le _
    have h2 : (a - 2 * d) / d ≤ ⌈(a - 2 * d) / d⌉ := Int.le_ceil _
    have e : (a + 2 * d) / d - (a - 2 * d) / d = 4 := by
      field_simp
      ring
    have h3 : ⌊(a + 2 * d) / d⌋ - ⌈(a - 2 * d) / d⌉ ≤ 4 := by
      have : ((⌊(a + 2 * d) / d⌋ - ⌈(a - 2 * d) / d⌉ : ℤ) : ℝ) ≤ 4 := by
        push_cast
        linarith
      exact_mod_cast this
    omega
  have hterm : ∀ n ∈ A.filter (fun n => i ∈ act n), Real.exp (r * (d * n)) ≤ 2 * pl i ^ r := by
    intro n hn
    rw [Finset.mem_filter, hact] at hn
    have h := (abs_le.1 hn.2).1
    rw [Real.rpow_def_of_pos (hpl i)]
    calc Real.exp (r * (d * n)) ≤ Real.exp (a * r + 2 * (r * d)) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (a * r) * Real.exp (2 * (r * d)) := Real.exp_add _ _
      _ ≤ Real.exp (a * r) * 2 :=
          mul_le_mul_of_nonneg_left (exp_le_two (by linarith)) (Real.exp_pos _).le
      _ = 2 * Real.exp (a * r) := by ring
  calc ∑ n ∈ A.filter (fun n => i ∈ act n), Real.exp (r * (d * n))
      ≤ ∑ _n ∈ A.filter (fun n => i ∈ act n), 2 * pl i ^ r := Finset.sum_le_sum hterm
    _ = (A.filter (fun n => i ∈ act n)).card * (2 * pl i ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * (2 * pl i ^ r) := by
        have hc : ((A.filter (fun n => i ∈ act n)).card : ℝ) ≤ 5 := by
          exact_mod_cast (Finset.card_le_card hsub).trans hcard
        have : 0 ≤ 2 * pl i ^ r := mul_nonneg (by norm_num) (Real.rpow_nonneg (hpl i).le r)
        nlinarith
    _ = 10 * pl i ^ r := by ring

/-! ### The gain summed over the bands -/

/-- With `a⁻¹(e_i + s_{n,i}) ≤ e_{n,i}` on the active sites,
`a⁻¹(Σ_i p_i^r e_i + Σ_n κ_n^r Σ_{i active} w(z_i) s_{n,i}) ≤ Σ_n κ_n^r Σ_{i active} w(z_i) e_{n,i}`
(paper, lines 1876–1878: (gain) and `Σ_n κ_n^r w(z_i) = p_i^r`). -/
theorem gain_sum_lower {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) {r d : ℝ} (hd : 0 < d)
    {A : Finset ℤ} {act : ℤ → Finset ι}
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d)
    (hA : ∀ n i, i ∈ act n → n ∈ A) {a : ℝ} (e : ι → ℝ) (s eB : ℤ → ι → ℝ)
    (h : ∀ n ∈ A, ∀ i ∈ act n, a⁻¹ * (e i + s n i) ≤ eB n i) :
    a⁻¹ * (∑ i, pl i ^ r * e i + ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, bandWeight r d (Real.log (pl i) - d * n) * s n i) ≤
      ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, bandWeight r d (Real.log (pl i) - d * n) * eB n i := by
  rw [← sum_bands_weight hpl hd hact hA e, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Real.exp_pos _).le
  have hw := bandWeight_nonneg r d (Real.log (pl i) - d * n)
  calc a⁻¹ * (bandWeight r d (Real.log (pl i) - d * n) * e i +
        bandWeight r d (Real.log (pl i) - d * n) * s n i)
      = bandWeight r d (Real.log (pl i) - d * n) * (a⁻¹ * (e i + s n i)) := by ring
    _ ≤ bandWeight r d (Real.log (pl i) - d * n) * eB n i :=
        mul_le_mul_of_nonneg_left (h n hn i hi) hw

omit [Fintype ι] in
/-- `Σ_n κ_n^r Σ_{i active} f_i ≤ 10 Σ_i p_i^r f_i` for `f ≥ 0` (bounded band multiplicity). -/
theorem sum_bands_le {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hrd : r * d ≤ 1 / 10) (A : Finset ℤ) {act : ℤ → Finset ι}
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d) (t : Finset ι)
    (hsub : ∀ n, act n ⊆ t) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, f i ≤ 10 * ∑ i ∈ t, pl i ^ r * f i := by
  classical
  calc ∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, f i
      = ∑ n ∈ A, ∑ i ∈ t, if i ∈ act n then Real.exp (r * (d * n)) * f i else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsub n)]
    _ = ∑ i ∈ t, ∑ n ∈ A, if i ∈ act n then Real.exp (r * (d * n)) * f i else 0 :=
        Finset.sum_comm
    _ = ∑ i ∈ t, f i * ∑ n ∈ A.filter (fun n => i ∈ act n), Real.exp (r * (d * n)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    _ ≤ ∑ i ∈ t, f i * (10 * pl i ^ r) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (sum_bands_mult_le hpl hr hd hrd A hact i) (hf i)
    _ = 10 * ∑ i ∈ t, pl i ^ r * f i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- With `e_{n,i} ≤ a(e_i + s_{n,i})` on the active sites,
`Σ_n κ_n^r Σ_{i active} e_{n,i} ≤ a(10 Σ_i p_i^r e_i + Σ_n κ_n^r Σ_{i active} s_{n,i})` (paper,
line 1857: (gain) and bounded band multiplicity). -/
theorem gain_sum_upper {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (hrd : r * d ≤ 1 / 10) {A : Finset ℤ} {act : ℤ → Finset ι}
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d) {a : ℝ} (ha : 0 ≤ a)
    (e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (s eB : ℤ → ι → ℝ)
    (h : ∀ n ∈ A, ∀ i ∈ act n, eB n i ≤ a * (e i + s n i)) :
    ∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, eB n i ≤
      a * (10 * ∑ i, pl i ^ r * e i +
        ∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, s n i) := by
  have h1 : ∀ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, eB n i ≤
      a * (Real.exp (r * (d * n)) * ∑ i ∈ act n, e i +
        Real.exp (r * (d * n)) * ∑ i ∈ act n, s n i) := by
    intro n hn
    calc Real.exp (r * (d * n)) * ∑ i ∈ act n, eB n i
        ≤ Real.exp (r * (d * n)) * ∑ i ∈ act n, a * (e i + s n i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => h n hn i hi)
            (Real.exp_pos _).le
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h2 := sum_bands_le hpl hr hd hrd A hact Finset.univ (fun n => Finset.subset_univ _) e he
  calc _ ≤ ∑ n ∈ A, a * (Real.exp (r * (d * n)) * ∑ i ∈ act n, e i +
        Real.exp (r * (d * n)) * ∑ i ∈ act n, s n i) := Finset.sum_le_sum h1
    _ = a * (∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, e i +
        ∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, s n i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by gcongr

open Classical in
/-- The comparable fast partners summed over the bands: an active `i` and a fast `j` of one
band have `p_i < p_j`, so `Σ_n κ_n^r Σ_{i active} Σ_{j fast, s_ij ≤ 4d} L_ij ≤
10 Σ_{p_i < p_j, s_ij ≤ 4d} p_i^r L_ij` for `L ≥ 0`. -/
theorem sum_bands_fast_le {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) {r d : ℝ} (hr : 0 ≤ r)
    (hd : 0 < d) (hrd : r * d ≤ 1 / 10) (A : Finset ℤ) {act fast : ℤ → Finset ι}
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d)
    (hfast : ∀ n j, j ∈ fast n → 2 * d < Real.log (pl j) - d * n) (L : ι → ι → ℝ)
    (hL : ∀ i j, 0 ≤ L i j) :
    ∑ n ∈ A, Real.exp (r * (d * n)) *
        ∑ i ∈ act n, ∑ j ∈ (fast n).filter (fun j => sgap pl i j ≤ 4 * d), L i j ≤
      10 * ∑ i, ∑ j, if pl i < pl j ∧ sgap pl i j ≤ 4 * d then pl i ^ r * L i j else 0 := by
  set f : ι → ℝ := fun i => ∑ j, if pl i < pl j ∧ sgap pl i j ≤ 4 * d then L i j else 0
  have hf : ∀ i, 0 ≤ f i := fun i =>
    Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hL i j]
  have hle : ∀ n ∈ A, Real.exp (r * (d * n)) *
      ∑ i ∈ act n, ∑ j ∈ (fast n).filter (fun j => sgap pl i j ≤ 4 * d), L i j ≤
      Real.exp (r * (d * n)) * ∑ i ∈ act n, f i := by
    intro n _
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Real.exp_pos _).le
    calc ∑ j ∈ (fast n).filter (fun j => sgap pl i j ≤ 4 * d), L i j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => pl i < pl j ∧ sgap pl i j ≤ 4 * d), L i j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hL i j
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_, hj.2⟩
          have hi' := (abs_le.1 ((hact n i).1 hi)).2
          have hj' := hfast n j hj.1
          exact (Real.log_lt_log_iff (hpl i) (hpl j)).1 (by linarith)
      _ = f i := by simp only [f]; rw [Finset.sum_filter]
  calc _ ≤ ∑ n ∈ A, Real.exp (r * (d * n)) * ∑ i ∈ act n, f i := Finset.sum_le_sum hle
    _ ≤ 10 * ∑ i ∈ Finset.univ, pl i ^ r * f i :=
        sum_bands_le hpl hr hd hrd A hact Finset.univ (fun n => Finset.subset_univ _) f hf
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

open Classical in
/-- Ordered pairs with `p_i < p_j` against all ordered pairs `i ≠ j`, for a symmetric
nonnegative `m` and a symmetric condition: `Σ_{p_i < p_j} m_ij ≤ (1/2) Σ_{i ≠ j} m_ij`. -/
theorem sum_lt_le_half (pl : ι → ℝ) (m : ι → ι → ℝ) (hm : ∀ i j, m i j = m j i)
    (hm0 : ∀ i j, 0 ≤ m i j) (P : ι → ι → Prop) (hP : ∀ i j, P i j → P j i) :
    ∑ i, ∑ j, (if pl i < pl j ∧ P i j then m i j else 0) ≤
      (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ P i j then m i j else 0) := by
  have hswap : ∑ i, ∑ j, (if pl i < pl j ∧ P i j then m i j else 0) =
      ∑ i, ∑ j, (if pl j < pl i ∧ P i j then m i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : pl j < pl i ∧ P j i
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hP j i h1.2⟩, hm]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨h2.1, hP i j h2.2⟩]
  have hpt : ∀ i j, (if pl i < pl j ∧ P i j then m i j else 0) +
      (if pl j < pl i ∧ P i j then m i j else 0) ≤ (if i ≠ j ∧ P i j then m i j else 0) := by
    intro i j
    by_cases h1 : pl i < pl j ∧ P i j
    · rw [ite_eq_left h1, ite_eq_right fun h2 => lt_asymm h1.1 h2.1,
        ite_eq_left ⟨fun e => (lt_irrefl _ (e ▸ h1.1)), h1.2⟩, add_zero]
    · rw [ite_eq_right h1]
      by_cases h2 : pl j < pl i ∧ P i j
      · rw [ite_eq_left h2, ite_eq_left ⟨fun e => (lt_irrefl _ (e ▸ h2.1)), h2.2⟩, zero_add]
      · rw [ite_eq_right h2, zero_add]
        split_ifs <;> simp [hm0 i j]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  simp only [Finset.sum_add_distrib] at hsum
  rw [← hswap] at hsum
  linarith

end AssemblySum

end LTSmallExp.Comparison
