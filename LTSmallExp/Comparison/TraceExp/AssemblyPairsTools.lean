import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.TraceExp.AssemblySum

/-!
# Section 10: tools for the pair terms summed over the bands

(paper, lines 1866–1878.) Helpers for `TraceExp/AssemblyPairs.lean`, in the namespace
`LTSmallExp.Comparison.PairSum`. Write `d` for the band width, `κ_n = e^{dn}`,
`w = bandWeight r d`, `s_ij = |log(p_i/p_j)|`, `D = |x_i − x_j|` and `v_ij = min(p_i, p_j) D`.

* Unordered pairs: `Σ_{k<l} h(k, l) = ½ Σ_{k≠l} h(k, l)` for symmetric `h`
  (`sum_Ioi_eq_half`), and sums over an enumeration of a finite set (`sum_enum`).
* The band term of the pair `(i, j)` in the band `n` is
  `(w · Q_ij(dn + ·)²)[log p_i − dn, log p_j − dn]` (`bandTerm`); its weighted sum over the bands
  where both sites are active is `pairTotal`.
* For `s_ij ≤ d` the band term vanishes unless both sites are active (`divDiff_band_eq_zero`), so
  `pairTotal` is the divided difference of `e^{ry} Q_ij(y)²` at `log p_i, log p_j`, bounded by
  the pair saving (`pairTotal_le_of_near`).
* For `d < s_ij ≤ 4d`, `p_i < p_j`, the band term is at most
  `w(z_j) Q_ij(log p_j)²/d − w(z_i) Q_ij(log p_i)²/(4d)` (`divDiff_le_of_gap`), whence the two
  endpoint bounds (`pairTotal_le_of_far`).
* For `s_ij > 4d` no band has both sites active.
* The sum over all pairs (`pair_sum_abstract`), the band sums of a family of band data in terms
  of the band terms (`band_pairs_eq`), and the smallness of the scales as `g → 0⁺`
  (`eventually_scales`).
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1)

namespace PairSum

/-! ### Unordered pairs and enumerations -/

theorem sum_Ioi_eq_half {N : ℕ} (H : Fin N → Fin N → ℝ) (hH : ∀ k l, H k l = H l k) :
    ∑ k, ∑ l ∈ Finset.Ioi k, H k l = (1 / 2) * ∑ k, ∑ l, if k ≠ l then H k l else 0 := by
  have e1 : ∀ k, ∑ l ∈ Finset.Ioi k, H k l = ∑ l, if k < l then H k l else 0 := fun k => by
    rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  have e2 : ∀ k l : Fin N, (if k ≠ l then H k l else 0) =
      (if k < l then H k l else 0) + (if l < k then H k l else 0) := fun k l => by
    rcases lt_trichotomy k l with h | h | h
    · rw [ite_eq_left h.ne, ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
    · subst h
      simp
    · rw [ite_eq_left h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add]
  have e3 : ∑ k : Fin N, ∑ l : Fin N, (if l < k then H k l else 0) =
      ∑ k : Fin N, ∑ l : Fin N, (if k < l then H k l else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hH]
  simp only [e1, e2, Finset.sum_add_distrib, e3]
  ring

theorem sum_enum {ι : Type*} (s : Finset ι) {N : ℕ} (e : Fin N ≃ ↥s) (φ : ι → ι → ℝ) :
    ∑ k, ∑ l, φ (e k).1 (e l).1 = ∑ i ∈ s, ∑ j ∈ s, φ i j := by
  calc ∑ k, ∑ l, φ (e k).1 (e l).1 = ∑ a : ↥s, ∑ b : ↥s, φ a.1 b.1 :=
        Fintype.sum_equiv e _ _ fun k => Fintype.sum_equiv e _ _ fun l => rfl
    _ = ∑ i ∈ s, ∑ j ∈ s, φ i j := by
        rw [← Finset.sum_coe_sort s]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort s (φ a.1)

open Classical in
theorem sum_sum_mem {ι : Type*} [Fintype ι] (s : Finset ι) (F : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, F i j = ∑ i, ∑ j, if i ∈ s ∧ j ∈ s then F i j else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have h1 : Finset.univ.filter (· ∈ s) = s := by
    ext i
    simp
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬i ∈ s), ∑ j,
      (if i ∈ s ∧ j ∈ s then F i j else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
      rw [ite_eq_right fun h => (Finset.mem_filter.1 hi).2 h.1]
  rw [h2, add_zero, h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s), h1]
  have h3 : ∑ j ∈ Finset.univ.filter (fun j => ¬j ∈ s),
      (if i ∈ s ∧ j ∈ s then F i j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [ite_eq_right fun h => (Finset.mem_filter.1 hj).2 h.2]
  rw [h3, add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left ⟨hi, hj⟩]

/-! ### Elementary bounds -/

theorem log_min {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log (min p q) = min (Real.log p) (Real.log q) := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hp h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hq h)]

theorem exp_min_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.exp (min (Real.log p) (Real.log q)) = min p q := by
  rw [← log_min hp hq, Real.exp_log (lt_min hp hq)]

theorem exp_mul_min_log (r : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.exp (r * min (Real.log p) (Real.log q)) = min p q ^ r := by
  rw [Real.rpow_def_of_pos (lt_min hp hq), log_min hp hq, mul_comm]

theorem abs_log_sub_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |Real.log p - Real.log q| = |Real.log (p / q)| := by
  rw [Real.log_div hp.ne' hq.ne']

theorem Lfun_nonneg (v : ℝ) : 0 ≤ Lfun v :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- `L(u) ≤ e^{−(u−v)} L(v)` for `0 ≤ v ≤ u`. -/
theorem Lfun_le_exp_mul {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) :
    Lfun u ≤ Real.exp (-(u - v)) * Lfun v := by
  unfold Lfun
  have hs : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have hsu : Real.sqrt (1 + v) ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
  calc Real.exp (-u) / Real.sqrt (1 + u) ≤ Real.exp (-u) / Real.sqrt (1 + v) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hs hsu
    _ = Real.exp (-(u - v)) * (Real.exp (-v) / Real.sqrt (1 + v)) := by
        rw [mul_div_assoc', ← Real.exp_add]
        congr 2
        ring

/-! ### The pair terms of a band -/

variable {ι : Type*}

/-- The band term of the pair `(i, j)` in the band `n`:
`(w · Q_ij(dn + ·)²)[log p_i − dn, log p_j − dn]`. -/
def bandTerm (r d : ℝ) (pl : ι → ℝ) (Qp : ι → ι → ℝ → ℝ) (n : ℤ) (i j : ι) : ℝ :=
  divDiff (fun x => bandWeight r d x * Qp i j (d * n + x) ^ 2)
    (Real.log (pl i) - d * n) (Real.log (pl j) - d * n)

open Classical in
/-- The weighted sum of the band terms of `(i, j)` over the bands `n ∈ A` where both sites are
active. -/
def pairTotal (r d : ℝ) (pl : ι → ℝ) (Qp : ι → ι → ℝ → ℝ) (A : Finset ℤ)
    (act : ℤ → Finset ι) (i j : ι) : ℝ :=
  ∑ n ∈ A, if i ∈ act n ∧ j ∈ act n then
    Real.exp (r * (d * n)) * bandTerm r d pl Qp n i j else 0

theorem bandTerm_comm {r d : ℝ} {pl : ι → ℝ} {Qp : ι → ι → ℝ → ℝ}
    (hsymm : ∀ i j y, Qp i j y = Qp j i y) (n : ℤ) (i j : ι) :
    bandTerm r d pl Qp n j i = bandTerm r d pl Qp n i j := by
  unfold bandTerm
  rw [PairSaving.divDiff_comm]
  have e : (fun x => bandWeight r d x * Qp j i (d * n + x) ^ 2) =
      fun x => bandWeight r d x * Qp i j (d * n + x) ^ 2 :=
    funext fun x => by rw [hsymm j i]
  rw [e]

theorem pairTotal_comm {r d : ℝ} {pl : ι → ℝ} {Qp : ι → ι → ℝ → ℝ}
    (hsymm : ∀ i j y, Qp i j y = Qp j i y) (A : Finset ℤ) (act : ℤ → Finset ι) (i j : ι) :
    pairTotal r d pl Qp A act j i = pairTotal r d pl Qp A act i j := by
  unfold pairTotal
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : i ∈ act n ∧ j ∈ act n
  · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h, bandTerm_comm hsymm]
  · rw [ite_eq_right fun h' => h ⟨h'.2, h'.1⟩, ite_eq_right h]

/-- If the marks are within `d` and one of them is outside `[−2d, 2d]`, the band term vanishes:
`w` vanishes at both marks (`11d/20 + d ≤ 2d`), and near a coincident mark. -/
theorem divDiff_band_eq_zero {r d : ℝ} (hd : 0 < d) {G : ℝ → ℝ} {a b : ℝ} (hab : |a - b| ≤ d)
    (hna : ¬(|a| ≤ 2 * d ∧ |b| ≤ 2 * d)) :
    divDiff (fun x => bandWeight r d x * G x) a b = 0 := by
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  have hwa : bandWeight r d a = 0 := by
    by_contra h
    have hm := support_bandWeight r hd (Function.mem_support.2 h)
    exact hna ⟨abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  have hwb : bandWeight r d b = 0 := by
    by_contra h
    have hm := support_bandWeight r hd (Function.mem_support.2 h)
    exact hna ⟨abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  unfold divDiff
  split_ifs with h
  · subst h
    have ha : 11 / 20 * d < |a| := by
      by_contra h'
      exact hna ⟨by linarith, by linarith⟩
    have hev : (fun x => bandWeight r d x * G x) =ᶠ[𝓝 a] fun _ => 0 := by
      have hopen : IsOpen {x : ℝ | 11 / 20 * d < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ha] with x hx
      rw [AssemblySum.bandWeight_eq_zero hd hx, zero_mul]
    rw [hev.deriv_eq, deriv_const]
  · simp only [hwa, hwb, zero_mul, sub_self, zero_div]

/-- For `b − a = s` with `d < s ≤ 4d` and nonnegative factors,
`(w G)[a, b] ≤ w(b) G(b)/d − w(a) G(a)/(4d)`. -/
theorem divDiff_le_of_gap {w G : ℝ → ℝ} {a b d s : ℝ} (hd : 0 < d) (hab : b - a = s)
    (hds : d < s) (hs4 : s ≤ 4 * d) (hwa : 0 ≤ w a) (hwb : 0 ≤ w b) (hGa : 0 ≤ G a)
    (hGb : 0 ≤ G b) :
    divDiff (fun x => w x * G x) a b ≤ w b * G b / d - w a * G a / (4 * d) := by
  have hs : 0 < s := hd.trans hds
  have hne : a ≠ b := fun h => by rw [h, sub_self] at hab; linarith
  unfold divDiff
  rw [ite_eq_right hne]
  have e : (w a * G a - w b * G b) / (a - b) = w b * G b / s - w a * G a / s := by
    rw [show a - b = -s by linarith, div_neg, ← neg_div, neg_sub, sub_div]
  rw [e]
  have h1 : w b * G b / s ≤ w b * G b / d :=
    div_le_div_of_nonneg_left (mul_nonneg hwb hGb) hd hds.le
  have h2 : w a * G a / (4 * d) ≤ w a * G a / s :=
    div_le_div_of_nonneg_left (mul_nonneg hwa hGa) hs hs4
  linarith

/-! ### Gaps and distances -/

theorem sgap_comm (pl : ι → ℝ) (i j : ι) (hi : 0 < pl i) (hj : 0 < pl j) :
    sgap pl j i = sgap pl i j := by
  rw [sgap, sgap, ← abs_log_sub_log hj hi, ← abs_log_sub_log hi hj, abs_sub_comm]

theorem vdist_comm (pl : ι → ℝ) (x : ι → Plane) (i j : ι) : vdist pl x j i = vdist pl x i j := by
  unfold vdist
  rw [min_comm, dist_comm]

theorem le_exp_sgap_mul {pl : ι → ℝ} (hpos : ∀ i, 0 < pl i) (i j : ι) :
    pl j ≤ Real.exp (sgap pl i j) * pl i := by
  have h1 : Real.log (pl j) - Real.log (pl i) ≤ sgap pl i j := by
    rw [sgap, ← abs_log_sub_log (hpos i) (hpos j), abs_sub_comm]
    exact le_abs_self _
  calc pl j = Real.exp (Real.log (pl j) - Real.log (pl i)) * pl i := by
        rw [Real.exp_sub, Real.exp_log (hpos j), Real.exp_log (hpos i),
          div_mul_cancel₀ _ (hpos i).ne']
    _ ≤ Real.exp (sgap pl i j) * pl i :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (hpos i).le

theorem max_le_exp_sgap_mul_min {pl : ι → ℝ} (hpos : ∀ i, 0 < pl i) (i j : ι) :
    max (pl i) (pl j) ≤ Real.exp (sgap pl i j) * min (pl i) (pl j) := by
  rcases le_total (pl i) (pl j) with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact le_exp_sgap_mul hpos i j
  · rw [max_eq_left h, min_eq_right h]
    have := le_exp_sgap_mul hpos j i
    rwa [sgap_comm pl i j (hpos i) (hpos j)] at this

/-- From the separation `e^{−1}K ≤ max(p_i, p_j) D` and `s_ij ≤ 1`: `v_ij ≥ e^{−2}K`. -/
theorem exp_neg_two_mul_le_vdist {pl : ι → ℝ} {x : ι → Plane} {K : ℝ} (hpos : ∀ i, 0 < pl i)
    (hsep : ∀ j j', j ≠ j' → Real.exp (-1) * K ≤ max (pl j) (pl j') * dist (x j) (x j'))
    {i j : ι} (hij : i ≠ j) (hs : sgap pl i j ≤ 1) : Real.exp (-2) * K ≤ vdist pl x i j := by
  have hD := dist_nonneg (x := x i) (y := x j)
  have h4 : Real.exp (-1) * K ≤ Real.exp 1 * vdist pl x i j := by
    calc Real.exp (-1) * K ≤ max (pl i) (pl j) * dist (x i) (x j) := hsep i j hij
      _ ≤ Real.exp (sgap pl i j) * min (pl i) (pl j) * dist (x i) (x j) :=
          mul_le_mul_of_nonneg_right (max_le_exp_sgap_mul_min hpos i j) hD
      _ ≤ Real.exp 1 * min (pl i) (pl j) * dist (x i) (x j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs)
            (le_min (hpos i).le (hpos j).le)) hD
      _ = Real.exp 1 * vdist pl x i j := by
          rw [vdist]
          ring
  calc Real.exp (-2) * K = Real.exp (-1) * (Real.exp (-1) * K) := by
        rw [← mul_assoc, ← Real.exp_add]
        norm_num
    _ ≤ Real.exp (-1) * (Real.exp 1 * vdist pl x i j) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = vdist pl x i j := by
        rw [← mul_assoc, ← Real.exp_add]
        norm_num

/-! ### The pairs with `s_ij ≤ d` -/

/-- **Pairs at gap at most `d`** (lines 1869–1874): the band terms vanish unless both sites are
active, so `pairTotal` is `(e^{ry} Q_ij²)[log p_i, log p_j]` (`hasSum_divDiff_band`), at most
`−c min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij)` by the pair saving. -/
theorem pairTotal_le_of_near {c ε₀ : ℝ}
    (hPS : ∀ (r D ε a b : ℝ) (Q Q' : ℝ → ℝ), 0 ≤ r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      1 ≤ Real.exp (min a b) * D →
      (∀ y ∈ uIcc a b, HasDerivAt Q (Q' y) y) →
      (∀ y ∈ uIcc a b, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D)) →
      (∀ y ∈ uIcc a b, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
        ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) →
      divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b ≤
        -(c * Real.exp (r * min a b) * Lfun (Real.exp (min a b) * D) ^ 2 *
          minInv (Real.exp (min a b) * D) |a - b|))
    {r d K ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hK : Real.exp 2 ≤ K) (hε0 : 0 ≤ ε) (hε : ε ≤ ε₀)
    {pl : ι → ℝ} {x : ι → Plane} {A : Finset ℤ} {act : ℤ → Finset ι} (hpos : ∀ i, 0 < pl i)
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d)
    (hA : ∀ n i, i ∈ act n → n ∈ A)
    (hsep : ∀ j j', j ≠ j' → Real.exp (-1) * K ≤ max (pl j) (pl j') * dist (x j) (x j'))
    {Qp Qp' : ι → ι → ℝ → ℝ}
    (hQ : ∀ i j, i ≠ j → sgap pl i j ≤ 4 * d →
      ∀ y ∈ uIcc (Real.log (pl i)) (Real.log (pl j)),
        HasDerivAt (Qp i j) (Qp' i j y) y ∧
        |Qp i j y - besselK0 (Real.exp y * dist (x i) (x j))| ≤
          ε * besselK0 (Real.exp y * dist (x i) (x j)) ∧
        |Qp' i j y + Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j))| ≤
          ε * (besselK0 (Real.exp y * dist (x i) (x j)) +
            Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j))))
    {i j : ι} (hij : i ≠ j) (hs : sgap pl i j ≤ d) :
    pairTotal r d pl Qp A act i j ≤
      -(c * (min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 *
        minInv (vdist pl x i j) (sgap pl i j))) := by
  have hQij := hQ i j hij (by linarith)
  have hzero : ∀ n : ℤ, ¬(i ∈ act n ∧ j ∈ act n) → bandTerm r d pl Qp n i j = 0 := by
    intro n hn
    rw [hact, hact] at hn
    unfold bandTerm
    refine divDiff_band_eq_zero (G := fun y => Qp i j (d * n + y) ^ 2) hd ?_ hn
    rw [show Real.log (pl i) - d * n - (Real.log (pl j) - d * n) =
      Real.log (pl i) - Real.log (pl j) by ring, abs_log_sub_log (hpos i) (hpos j)]
    exact hs
  have hT : pairTotal r d pl Qp A act i j =
      ∑ n ∈ A, Real.exp (r * (d * n)) * bandTerm r d pl Qp n i j := by
    unfold pairTotal
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · rw [hzero n h, mul_zero]
  have hHas : HasSum (fun n : ℤ => Real.exp (r * (d * n)) * bandTerm r d pl Qp n i j)
      (∑ n ∈ A, Real.exp (r * (d * n)) * bandTerm r d pl Qp n i j) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [hzero n fun h => hn (hA n i h.1), mul_zero]
  have hband := hasSum_divDiff_band (r := r) hd (F := fun y => Qp i j y ^ 2)
    (a := Real.log (pl i)) (b := Real.log (pl j))
    fun _ => (hQij _ left_mem_uIcc).1.differentiableAt.pow 2
  have heq : pairTotal r d pl Qp A act i j =
      divDiff (fun y => Real.exp (r * y) * Qp i j y ^ 2) (Real.log (pl i)) (Real.log (pl j)) :=
    hT.trans (hHas.unique hband)
  have hv1 : 1 ≤ vdist pl x i j := by
    have hv := exp_neg_two_mul_le_vdist hpos hsep hij (hs.trans hd1)
    have h1 : 1 ≤ Real.exp (-2) * K := by
      calc (1 : ℝ) = Real.exp (-2) * Real.exp 2 := by
            rw [← Real.exp_add]
            norm_num
        _ ≤ Real.exp (-2) * K := mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
    linarith
  have hmin : Real.exp (min (Real.log (pl i)) (Real.log (pl j))) * dist (x i) (x j) =
      vdist pl x i j := by
    rw [exp_min_log (hpos i) (hpos j)]
    rfl
  have key := hPS r (dist (x i) (x j)) ε (Real.log (pl i)) (Real.log (pl j)) (Qp i j) (Qp' i j)
    hr0 hr1 hε0 hε (by rw [hmin]; exact hv1) (fun y hy => (hQij y hy).1)
    (fun y hy => (hQij y hy).2.1) (fun y hy => (hQij y hy).2.2)
  rw [hmin, exp_mul_min_log r (hpos i) (hpos j), abs_log_sub_log (hpos i) (hpos j)] at key
  rw [heq]
  refine key.trans_eq ?_
  rw [sgap]
  ring

/-! ### The pairs with `d < s_ij ≤ 4d` -/

open Classical in
/-- **Pairs at gap between `d` and `4d`** (lines 1875–1880), `p_i < p_j`: in each band the term
is `(w(z_j) Q_ij(log p_j)² − w(z_i) Q_ij(log p_i)²)/s_ij`. The adverse part sums to at most
`p_j^r Q_ij(log p_j)²/d ≤ 1152 e^{−e^{−2}dK} p_i^r L(v_ij)²/d`, since `Σ_n κ_n^r w(z_j) = p_j^r`,
`Q_ij(log p_j) ≤ 2K₀(p_j D) ≤ 24 L(p_j D)`, `p_j^r ≤ 2p_i^r` and
`L(p_j D) ≤ e^{−(p_j − p_i)D} L(v_ij)` with `(p_j − p_i)D ≥ d v_ij ≥ e^{−2}dK`; the favorable part
is at most `−e^{−4}/144 · L(v_ij)²/d · Σ_n κ_n^r w(z_i)`, since
`Q_ij(log p_i) ≥ K₀(v_ij)/2 ≥ e^{−2}L(v_ij)/6`. -/
theorem pairTotal_le_of_far {r d K ε : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8) (hd : 0 < d)
    (hd1 : d ≤ 1 / 4) (hK : Real.exp 2 ≤ K) (hε2 : ε ≤ 1 / 2)
    {pl : ι → ℝ} {x : ι → Plane} {A : Finset ℤ} {act : ℤ → Finset ι} (hpos : ∀ i, 0 < pl i)
    (hsep : ∀ j j', j ≠ j' → Real.exp (-1) * K ≤ max (pl j) (pl j') * dist (x j) (x j'))
    {Qp Qp' : ι → ι → ℝ → ℝ}
    (hQ : ∀ i j, i ≠ j → sgap pl i j ≤ 4 * d →
      ∀ y ∈ uIcc (Real.log (pl i)) (Real.log (pl j)),
        HasDerivAt (Qp i j) (Qp' i j y) y ∧
        |Qp i j y - besselK0 (Real.exp y * dist (x i) (x j))| ≤
          ε * besselK0 (Real.exp y * dist (x i) (x j)) ∧
        |Qp' i j y + Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j))| ≤
          ε * (besselK0 (Real.exp y * dist (x i) (x j)) +
            Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j))))
    {i j : ι} (hlt : pl i < pl j) (hs1 : d < sgap pl i j) (hs2 : sgap pl i j ≤ 4 * d) :
    pairTotal r d pl Qp A act i j ≤
      Lfun (vdist pl x i j) ^ 2 *
        (1152 * Real.exp (-(Real.exp (-2) * d * K)) / d * pl i ^ r -
          Real.exp (-2) ^ 2 / 144 / d * ∑ n ∈ A,
            (if i ∈ act n ∧ j ∈ act n then
              Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n)
            else 0)) := by
  classical
  have hij : i ≠ j := fun h => by
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have hQij := hQ i j hij hs2
  have hlog : Real.log (pl i) < Real.log (pl j) := Real.log_lt_log (hpos i) hlt
  have hs : sgap pl i j = Real.log (pl j) - Real.log (pl i) := by
    rw [sgap, ← abs_log_sub_log (hpos i) (hpos j), abs_sub_comm, abs_of_pos (by linarith)]
  obtain ⟨D, hD⟩ : ∃ D, D = dist (x i) (x j) := ⟨_, rfl⟩
  have hvd : vdist pl x i j = pl i * D := by rw [vdist, min_eq_left hlt.le, hD]
  have hv : Real.exp (-2) * K ≤ pl i * D := by
    rw [← hvd]
    exact exp_neg_two_mul_le_vdist hpos hsep hij (by linarith)
  have hvpos : 0 < pl i * D :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos 2) hK)) hv
  have hDpos : 0 < D := pos_of_mul_pos_right hvpos (hpos i).le
  have hpj1 : 1 ≤ pl j * D := by
    have h1 := hsep i j hij
    rw [max_eq_right hlt.le, ← hD] at h1
    have h2 : (1 : ℝ) ≤ Real.exp (-1) * Real.exp 2 := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left hK (Real.exp_pos (-1)).le
    linarith
  -- the coupling at the two endpoints
  have hEi := (hQij (Real.log (pl i)) left_mem_uIcc).2.1
  have hEj := (hQij (Real.log (pl j)) right_mem_uIcc).2.1
  rw [Real.exp_log (hpos i), ← hD] at hEi
  rw [Real.exp_log (hpos j), ← hD] at hEj
  obtain ⟨Qi, hQi⟩ : ∃ q, q = Qp i j (Real.log (pl i)) := ⟨_, rfl⟩
  obtain ⟨Qj, hQj⟩ : ∃ q, q = Qp i j (Real.log (pl j)) := ⟨_, rfl⟩
  rw [← hQi] at hEi
  rw [← hQj] at hEj
  have hK0i := LTFixedRank.besselK0_pos hvpos
  have hK0j := LTFixedRank.besselK0_pos (by linarith : 0 < pl j * D)
  obtain ⟨hEi1, hEi2⟩ := abs_le.1 hEi
  obtain ⟨hEj1, hEj2⟩ := abs_le.1 hEj
  have hεj : ε * besselK0 (pl j * D) ≤ 1 / 2 * besselK0 (pl j * D) :=
    mul_le_mul_of_nonneg_right hε2 hK0j.le
  have hεi : ε * besselK0 (pl i * D) ≤ 1 / 2 * besselK0 (pl i * D) :=
    mul_le_mul_of_nonneg_right hε2 hK0i.le
  have hQj0 : 0 ≤ Qj := by linarith
  have hQj24 : Qj ≤ 24 * Lfun (pl j * D) := by
    have := PairSaving.besselK0_le_Lfun hpj1
    have := Lfun_nonneg (pl j * D)
    linarith
  have hQj2 : Qj ^ 2 ≤ 576 * Lfun (pl j * D) ^ 2 :=
    calc Qj ^ 2 ≤ (24 * Lfun (pl j * D)) ^ 2 := pow_le_pow_left₀ hQj0 hQj24 2
      _ = 576 * Lfun (pl j * D) ^ 2 := by ring
  have hLi := PairSaving.mul_Lfun_le_besselK0 hvpos
  have hLi0 := Lfun_nonneg (pl i * D)
  have hQi_ge : Real.exp (-2) / 6 * Lfun (pl i * D) ≤ Qi := by linarith
  have hQi2 : Real.exp (-2) ^ 2 / 36 * Lfun (pl i * D) ^ 2 ≤ Qi ^ 2 :=
    calc Real.exp (-2) ^ 2 / 36 * Lfun (pl i * D) ^ 2 = (Real.exp (-2) / 6 * Lfun (pl i * D)) ^ 2 := by
          ring
      _ ≤ Qi ^ 2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hLi0) hQi_ge 2
  -- the decay of `L` between the two momenta
  have hgap : Real.exp (-2) * d * K ≤ pl j * D - pl i * D := by
    have h2 : pl i * Real.exp (sgap pl i j) = pl j := by
      rw [hs, Real.exp_sub, Real.exp_log (hpos i), Real.exp_log (hpos j), mul_div_assoc',
        mul_div_right_comm, div_self (hpos i).ne', one_mul]
    have h1 : pl i * (1 + sgap pl i j) ≤ pl j := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (sgap pl i j)) (hpos i).le
      linarith
    have h5 : pl i * d ≤ pl j - pl i := by
      have := mul_le_mul_of_nonneg_left hs1.le (hpos i).le
      linarith
    have h3 : pl i * D * d ≤ pl j * D - pl i * D := by
      have := mul_le_mul_of_nonneg_right h5 hDpos.le
      linarith
    have h4 : Real.exp (-2) * K * d ≤ pl i * D * d := mul_le_mul_of_nonneg_right hv hd.le
    linarith
  have hdK : 0 ≤ Real.exp (-2) * d * K := by
    have := lt_of_lt_of_le (Real.exp_pos 2) hK
    positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(Real.exp (-2) * d * K)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]
    linarith
  have hL2 : Lfun (pl j * D) ^ 2 ≤ E * Lfun (pl i * D) ^ 2 := by
    have hL := Lfun_le_exp_mul hvpos.le (by linarith : pl i * D ≤ pl j * D)
    have hX : Real.exp (-(pl j * D - pl i * D)) ≤ E := by
      rw [hE]
      exact Real.exp_le_exp.2 (by linarith)
    calc Lfun (pl j * D) ^ 2 ≤ (Real.exp (-(pl j * D - pl i * D)) * Lfun (pl i * D)) ^ 2 :=
          pow_le_pow_left₀ (Lfun_nonneg _) hL 2
      _ ≤ (E * Lfun (pl i * D)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hLi0)
            (mul_le_mul_of_nonneg_right hX hLi0) 2
      _ = E * E * Lfun (pl i * D) ^ 2 := by ring
      _ ≤ E * Lfun (pl i * D) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hE0.le hE1) (sq_nonneg _)
  -- `p_j^r ≤ 2 p_i^r`
  have hpr : pl j ^ r ≤ 2 * pl i ^ r := by
    rw [Real.rpow_def_of_pos (hpos j), Real.rpow_def_of_pos (hpos i)]
    have e : Real.log (pl j) * r = Real.log (pl i) * r + sgap pl i j * r := by
      rw [hs]
      ring
    rw [e, Real.exp_add]
    have h3 : sgap pl i j * r ≤ 1 * (1 / 8) := mul_le_mul (by linarith) hr hr0 zero_le_one
    have h2 : Real.exp (sgap pl i j * r) ≤ 2 := AssemblySum.exp_le_two (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (Real.log (pl i) * r)).le
    linarith
  -- the band terms
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ n ∈ A, (if i ∈ act n ∧ j ∈ act n then
      Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl j) - d * n) else 0) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ n ∈ A, (if i ∈ act n ∧ j ∈ act n then
      Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) else 0) := ⟨_, rfl⟩
  have hband : ∀ n ∈ A, (if i ∈ act n ∧ j ∈ act n then
      Real.exp (r * (d * n)) * bandTerm r d pl Qp n i j else 0) ≤
      Qj ^ 2 / d * (if i ∈ act n ∧ j ∈ act n then
        Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl j) - d * n) else 0) -
      Qi ^ 2 / (4 * d) * (if i ∈ act n ∧ j ∈ act n then
        Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) else 0) := by
    intro n _
    split_ifs with h
    · have hb := divDiff_le_of_gap (w := bandWeight r d) (G := fun y => Qp i j (d * n + y) ^ 2)
        (a := Real.log (pl i) - d * n) (b := Real.log (pl j) - d * n) (s := sgap pl i j) hd
        (by rw [hs]; ring) hs1 hs2 (bandWeight_nonneg _ _ _) (bandWeight_nonneg _ _ _)
        (sq_nonneg _) (sq_nonneg _)
      have e1 : d * n + (Real.log (pl i) - d * n) = Real.log (pl i) := by ring
      have e2 : d * n + (Real.log (pl j) - d * n) = Real.log (pl j) := by ring
      simp only [e1, e2, ← hQi, ← hQj] at hb
      unfold bandTerm
      calc Real.exp (r * (d * n)) * divDiff (fun x => bandWeight r d x * Qp i j (d * n + x) ^ 2)
            (Real.log (pl i) - d * n) (Real.log (pl j) - d * n)
          ≤ Real.exp (r * (d * n)) * (bandWeight r d (Real.log (pl j) - d * n) * Qj ^ 2 / d -
              bandWeight r d (Real.log (pl i) - d * n) * Qi ^ 2 / (4 * d)) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
        _ = Qj ^ 2 / d * (Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl j) - d * n)) -
            Qi ^ 2 / (4 * d) *
              (Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n)) := by ring
    · simp
  have hsum := Finset.sum_le_sum hband
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hX, ← hY] at hsum
  have hX0 : 0 ≤ X := by
    rw [hX]
    refine Finset.sum_nonneg fun n _ => ?_
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (bandWeight_nonneg _ _ _)
    · exact le_rfl
  have hY0 : 0 ≤ Y := by
    rw [hY]
    refine Finset.sum_nonneg fun n _ => ?_
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (bandWeight_nonneg _ _ _)
    · exact le_rfl
  have hXp : X ≤ pl j ^ r := by
    rw [hX]
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_le_hasSum A
      (fun n _ => mul_nonneg (Real.exp_pos _).le (bandWeight_nonneg _ _ _))
      (AssemblySum.hasSum_bandWeight_log hd (hpos j)))
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (bandWeight_nonneg _ _ _)
  have hP0 : 0 ≤ pl i ^ r := Real.rpow_nonneg (hpos i).le r
  have t1 : Qj ^ 2 / d * X ≤ 1152 * E * Lfun (pl i * D) ^ 2 * pl i ^ r / d := by
    have : Qj ^ 2 * X ≤ 1152 * E * Lfun (pl i * D) ^ 2 * pl i ^ r := by
      calc Qj ^ 2 * X ≤ (576 * Lfun (pl j * D) ^ 2) * (2 * pl i ^ r) :=
            mul_le_mul hQj2 (hXp.trans hpr) hX0 (by positivity)
        _ ≤ (576 * (E * Lfun (pl i * D) ^ 2)) * (2 * pl i ^ r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num))
              (mul_nonneg zero_le_two hP0)
        _ = 1152 * E * Lfun (pl i * D) ^ 2 * pl i ^ r := by ring
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this hd.le
  have t2 : Real.exp (-2) ^ 2 / 144 * Lfun (pl i * D) ^ 2 * Y / d ≤ Qi ^ 2 / (4 * d) * Y := by
    have : Real.exp (-2) ^ 2 / 144 * Lfun (pl i * D) ^ 2 * Y ≤ Qi ^ 2 / 4 * Y := by
      have := mul_le_mul_of_nonneg_right hQi2 hY0
      linarith
    rw [show Qi ^ 2 / (4 * d) * Y = Qi ^ 2 / 4 * Y / d by ring]
    exact div_le_div_of_nonneg_right this hd.le
  have e : Lfun (vdist pl x i j) ^ 2 * (1152 * Real.exp (-(Real.exp (-2) * d * K)) / d * pl i ^ r -
      Real.exp (-2) ^ 2 / 144 / d * Y) =
      1152 * E * Lfun (pl i * D) ^ 2 * pl i ^ r / d -
        Real.exp (-2) ^ 2 / 144 * Lfun (pl i * D) ^ 2 * Y / d := by
    rw [hvd, ← hE]
    ring
  rw [← hY, e]
  unfold pairTotal
  linarith

/-- **Pairs at gap above `4d`**: no band has both sites active. -/
theorem pairTotal_eq_zero_of_far {r d : ℝ} {pl : ι → ℝ} {Qp : ι → ι → ℝ → ℝ} {A : Finset ℤ}
    {act : ℤ → Finset ι} (hpos : ∀ i, 0 < pl i)
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d) {i j : ι}
    (hs : 4 * d < sgap pl i j) : pairTotal r d pl Qp A act i j = 0 := by
  unfold pairTotal
  refine Finset.sum_eq_zero fun n _ => ite_eq_right fun h => ?_
  rw [hact, hact] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h.1
  obtain ⟨h3, h4⟩ := abs_le.1 h.2
  have : sgap pl i j ≤ 4 * d := by
    rw [sgap, ← abs_log_sub_log (hpos i) (hpos j)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-! ### The sum over the pairs -/

open Classical in
/-- **The pair terms summed over the bands**, in terms of the band terms of the active pairs:
each unordered pair of a band is half of two ordered ones, and the three ranges of gaps are
bounded by `pairTotal_le_of_near`, `pairTotal_le_of_far` and `pairTotal_eq_zero_of_far`. -/
theorem pair_sum_abstract {c ε₀ : ℝ}
    (hPS : ∀ (r D ε a b : ℝ) (Q Q' : ℝ → ℝ), 0 ≤ r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      1 ≤ Real.exp (min a b) * D →
      (∀ y ∈ uIcc a b, HasDerivAt Q (Q' y) y) →
      (∀ y ∈ uIcc a b, |Q y - besselK0 (Real.exp y * D)| ≤ ε * besselK0 (Real.exp y * D)) →
      (∀ y ∈ uIcc a b, |Q' y + Real.exp y * D * besselK1 (Real.exp y * D)| ≤
        ε * (besselK0 (Real.exp y * D) + Real.exp y * D * besselK1 (Real.exp y * D))) →
      divDiff (fun y => Real.exp (r * y) * Q y ^ 2) a b ≤
        -(c * Real.exp (r * min a b) * Lfun (Real.exp (min a b) * D) ^ 2 *
          minInv (Real.exp (min a b) * D) |a - b|))
    {r d K ε : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8) (hd : 0 < d) (hd1 : d ≤ 1 / 4)
    (hK : Real.exp 2 ≤ K) (hε0 : 0 ≤ ε) (hε : ε ≤ ε₀) (hε2 : ε ≤ 1 / 2) [Fintype ι]
    (pl : ι → ℝ) (x : ι → Plane) (A : Finset ℤ) (act : ℤ → Finset ι) (hpos : ∀ i, 0 < pl i)
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d)
    (hA : ∀ n i, i ∈ act n → n ∈ A)
    (hsep : ∀ j j', j ≠ j' → Real.exp (-1) * K ≤ max (pl j) (pl j') * dist (x j) (x j'))
    (Qp Qp' : ι → ι → ℝ → ℝ) (hsymm : ∀ i j y, Qp i j y = Qp j i y)
    (hQ : ∀ i j, i ≠ j → sgap pl i j ≤ 4 * d →
      ∀ y ∈ uIcc (Real.log (pl i)) (Real.log (pl j)),
        HasDerivAt (Qp i j) (Qp' i j y) y ∧
        |Qp i j y - besselK0 (Real.exp y * dist (x i) (x j))| ≤
          ε * besselK0 (Real.exp y * dist (x i) (x j)) ∧
        |Qp' i j y + Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j))| ≤
          ε * (besselK0 (Real.exp y * dist (x i) (x j)) +
            Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j)))) :
    ∑ n ∈ A, Real.exp (r * (d * n)) *
        ((1 / 2) * ∑ i ∈ act n, ∑ j ∈ act n,
          if i ≠ j then bandTerm r d pl Qp n i j else 0) ≤
      -(c / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ d then
          min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 *
            minInv (vdist pl x i j) (sgap pl i j) else 0) +
      ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        Lfun (vdist pl x i j) ^ 2 *
          (1152 * Real.exp (-(Real.exp (-2) * d * K)) / d * pl i ^ r -
            Real.exp (-2) ^ 2 / 144 / d * ∑ n ∈ A,
              (if i ∈ act n ∧ j ∈ act n then
                Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n)
              else 0))
        else 0) := by
  obtain ⟨P1, hP1⟩ : ∃ P1 : ι → ι → ℝ, P1 = fun i j => if i ≠ j ∧ sgap pl i j ≤ d then
      min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 *
        minInv (vdist pl x i j) (sgap pl i j) else 0 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : ι → ι → ℝ, P2 = fun i j =>
      if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        Lfun (vdist pl x i j) ^ 2 *
          (1152 * Real.exp (-(Real.exp (-2) * d * K)) / d * pl i ^ r -
            Real.exp (-2) ^ 2 / 144 / d * ∑ n ∈ A,
              (if i ∈ act n ∧ j ∈ act n then
                Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n)
              else 0))
        else 0 := ⟨_, rfl⟩
  have hL : ∑ n ∈ A, Real.exp (r * (d * n)) *
        ((1 / 2) * ∑ i ∈ act n, ∑ j ∈ act n,
          if i ≠ j then bandTerm r d pl Qp n i j else 0) =
      ∑ i, ∑ j, (1 / 2) * (if i ≠ j then pairTotal r d pl Qp A act i j else 0) := by
    calc _ = ∑ n ∈ A, ∑ i, ∑ j, (1 / 2) * (if i ∈ act n ∧ j ∈ act n then
          Real.exp (r * (d * n)) * (if i ≠ j then bandTerm r d pl Qp n i j else 0) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sum_sum_mem, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = ∑ i, ∑ j, ∑ n ∈ A, (1 / 2) * (if i ∈ act n ∧ j ∈ act n then
          Real.exp (r * (d * n)) * (if i ≠ j then bandTerm r d pl Qp n i j else 0) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          by_cases hij : i ≠ j
          · rw [ite_eq_left hij]
            unfold pairTotal
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [ite_eq_left hij]
          · rw [ite_eq_right hij]
            refine Finset.sum_eq_zero fun n _ => ?_
            rw [ite_eq_right hij]
            simp
  have hpair : ∀ i j, (1 / 2) * (if i ≠ j then pairTotal r d pl Qp A act i j else 0) ≤
      -(c / 2) * P1 i j + (1 / 2) * (P2 i j + P2 j i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : P1 i i = 0 := by
        rw [hP1]
        exact ite_eq_right fun h => h.1 rfl
      have h2 : P2 i i = 0 := by
        rw [hP2]
        exact ite_eq_right fun h => lt_irrefl _ h.1
      rw [ite_eq_right fun h => h rfl, h1, h2]
      norm_num
    · have hsij := sgap_comm pl i j (hpos i) (hpos j)
      rw [ite_eq_left hij]
      rcases le_or_gt (sgap pl i j) d with hs | hs
      · have hnear := pairTotal_le_of_near hPS hr0 (by linarith) hd (by linarith) hK hε0 hε hpos
          hact hA hsep hQ hij hs
        have h2 : P2 i j = 0 := by
          rw [hP2]
          exact ite_eq_right fun h => by linarith [h.2.1]
        have h3 : P2 j i = 0 := by
          rw [hP2]
          exact ite_eq_right fun h => by linarith [h.2.1]
        rw [h2, h3]
        have h1 : P1 i j = min (pl i) (pl j) ^ r * Lfun (vdist pl x i j) ^ 2 *
            minInv (vdist pl x i j) (sgap pl i j) := by
          rw [hP1]
          exact ite_eq_left ⟨hij, hs⟩
        rw [h1]
        linarith
      · rcases le_or_gt (sgap pl i j) (4 * d) with hs4 | hs4
        · have h1 : P1 i j = 0 := by
            rw [hP1]
            exact ite_eq_right fun h => by linarith [h.2]
          have hne : pl i ≠ pl j := fun h => by
            rw [sgap, h, div_self (hpos j).ne', Real.log_one, abs_zero] at hs
            linarith
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hfar := pairTotal_le_of_far (A := A) (act := act) hr0 hr hd hd1 hK hε2 hpos hsep
              hQ hlt hs hs4
            have h3 : P2 j i = 0 := by
              rw [hP2]
              exact ite_eq_right fun h => by linarith [h.1]
            have h2 : (1 / 2) * pairTotal r d pl Qp A act i j ≤ (1 / 2) * P2 i j := by
              rw [hP2]
              dsimp only
              rw [ite_eq_left ⟨hlt, hs, hs4⟩]
              linarith
            rw [h1, h3]
            linarith
          · have hfar := pairTotal_le_of_far (A := A) (act := act) hr0 hr hd hd1 hK hε2 hpos hsep
              hQ hlt (by rwa [hsij]) (by rwa [hsij])
            rw [pairTotal_comm hsymm] at hfar
            have h3 : P2 i j = 0 := by
              rw [hP2]
              exact ite_eq_right fun h => by linarith [h.1]
            have h2 : (1 / 2) * pairTotal r d pl Qp A act i j ≤ (1 / 2) * P2 j i := by
              rw [hP2]
              dsimp only
              rw [ite_eq_left ⟨hlt, by rwa [hsij], by rwa [hsij]⟩]
              linarith
            rw [h1, h3]
            linarith
        · have h0 := pairTotal_eq_zero_of_far (r := r) (Qp := Qp) (A := A) hpos hact hs4
          have h1 : P1 i j = 0 := by
            rw [hP1]
            exact ite_eq_right fun h => by linarith [h.2]
          have h2 : P2 i j = 0 := by
            rw [hP2]
            exact ite_eq_right fun h => by linarith [h.2.2]
          have h3 : P2 j i = 0 := by
            rw [hP2]
            exact ite_eq_right fun h => by linarith [h.2.2]
          rw [h0, h1, h2, h3]
          norm_num
  refine (?_ : _ ≤ -(c / 2) * ∑ i, ∑ j, P1 i j + ∑ i, ∑ j, P2 i j).trans (le_of_eq ?_)
  · rw [hL]
    calc ∑ i, ∑ j, (1 / 2) * (if i ≠ j then pairTotal r d pl Qp A act i j else 0)
        ≤ ∑ i, ∑ j, (-(c / 2) * P1 i j + (1 / 2) * (P2 i j + P2 j i)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = -(c / 2) * ∑ i, ∑ j, P1 i j + ∑ i, ∑ j, P2 i j := by
          have hswap : ∑ i, ∑ j, P2 j i = ∑ i, ∑ j, P2 i j := Finset.sum_comm
          simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
          linarith
  · rw [hP1, hP2]

open Classical in
/-- **The pair terms of one band** in terms of the band terms: on `|y| < 7d/10`, which contains
the support of `w`, the product `Q_kl Q_lk` of the internal matrix is `Q_ij(dn + y)²`, and the
marks are `z_k = log p_i − dn`. -/
theorem band_pairs_eq [Fintype ι] (S : BandSites ι) (κc : BandConsts) (lam : ℝ) {r d : ℝ}
    (hd : 0 < d) (n : ℤ) {pl : ι → ℝ} {Qp : ι → ι → ℝ → ℝ} (hκ : S.κ = Real.exp (d * n))
    (hpl : S.pl = pl) (hpos : ∀ i, 0 < pl i)
    (hQm : ∀ k l : Fin S.nAct, k ≠ l → ∀ y : ℝ, |y| < 7 / 10 * d →
      S.Qm κc y k l = (Qp (S.site k) (S.site l) (d * n + y) : ℂ))
    (hsymm : ∀ i j y, Qp i j y = Qp j i y) :
    ∑ k, ∑ l ∈ Finset.Ioi k,
        divDiff (fun y : ℝ => bandWeight r d y *
            ((S.bandData lam κc).Q y k l * (S.bandData lam κc).Q y l k).re)
          ((S.bandData lam κc).zm k) ((S.bandData lam κc).zm l) =
      (1 / 2) * ∑ i ∈ S.active, ∑ j ∈ S.active,
        if i ≠ j then bandTerm r d pl Qp n i j else 0 := by
  have hzm : ∀ k, (S.bandData lam κc).zm k = Real.log (pl (S.site k)) - d * n := by
    intro k
    show Real.log (S.pl (S.site k) / S.κ) = _
    rw [hpl, hκ, Real.log_div (hpos _).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hfun : ∀ k l, k ≠ l → (fun y : ℝ => bandWeight r d y *
      ((S.bandData lam κc).Q y k l * (S.bandData lam κc).Q y l k).re) =
      fun y => bandWeight r d y * Qp (S.site k) (S.site l) (d * n + y) ^ 2 := by
    intro k l hkl
    funext y
    by_cases hy : |y| < 7 / 10 * d
    · show bandWeight r d y * (S.Qm κc y k l * S.Qm κc y l k).re = _
      rw [hQm k l hkl y hy, hQm l k (Ne.symm hkl) y hy, hsymm (S.site l), ← Complex.ofReal_mul,
        Complex.ofReal_re, sq]
    · have h : 11 / 20 * d < |y| := by linarith [not_lt.1 hy]
      rw [AssemblySum.bandWeight_eq_zero hd h, zero_mul, zero_mul]
  calc _ = ∑ k, ∑ l ∈ Finset.Ioi k, bandTerm r d pl Qp n (S.site k) (S.site l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => ?_
        rw [hfun k l (Finset.mem_Ioi.1 hl).ne, hzm, hzm]
        rfl
    _ = (1 / 2) * ∑ k, ∑ l, if k ≠ l then bandTerm r d pl Qp n (S.site k) (S.site l) else 0 :=
        sum_Ioi_eq_half _ fun k l => (bandTerm_comm hsymm n (S.site k) (S.site l)).symm
    _ = _ := by
        congr 1
        rw [← sum_enum S.active S.enum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hkl : k = l
        · subst hkl
          simp
        · have h : (S.enum k).1 ≠ (S.enum l).1 := fun h => hkl (S.enum.injective (Subtype.ext h))
          rw [ite_eq_left hkl, ite_eq_left h]
          rfl

/-- The scales are small as `g → 0⁺`: `0 ≤ r ≤ 1/8`, `0 < d₀' ≤ 1/4`, `K ≥ e²` and
`e^{−c/g} ≤ min(ε₀, 1/2)`. -/
theorem eventually_scales {cQ ε₀ : ℝ} (hcQ : 0 < cQ) (hε₀ : 0 < ε₀) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 ≤ LTFixedRank.Exps.r g ∧ LTFixedRank.Exps.r g ≤ 1 / 8 ∧
      0 < Scales.d₀' g ∧ Scales.d₀' g ≤ 1 / 4 ∧ Real.exp 2 ≤ Scales.K g ∧
      Real.exp (-(cQ / g)) ≤ ε₀ ∧ Real.exp (-(cQ / g)) ≤ 1 / 2 := by
  have h1 : Ioo (0 : ℝ) (1 / 16) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hd : Tendsto Scales.d₀' (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (30 / 1000 : ℝ))) :=
      ((Real.continuousAt_rpow_const 0 (30 / 1000) (Or.inr (by norm_num))).tendsto).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow (by norm_num)] at this
    exact this
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ 1 / 4 :=
    hd.eventually (ge_mem_nhds (by norm_num))
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp 2 ≤ Scales.K g :=
    Scales.tendsto_K.eventually_ge_atTop _
  have h4 : Tendsto (fun g : ℝ => Real.exp (-(cQ / g))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun g : ℝ => cQ / g) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hcQ
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp this
  have h5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(cQ / g)) ≤ ε₀ := h4.eventually (ge_mem_nhds hε₀)
  have h6 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(cQ / g)) ≤ 1 / 2 :=
    h4.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3, h5, h6] with g hg hd2 hK he1 he2
  refine ⟨?_, ?_, Scales.d₀'_pos hg.1, hd2, hK, he1, he2⟩
  · show 0 ≤ 2 * g
    linarith [hg.1]
  · show 2 * g ≤ 1 / 8
    linarith [hg.2]

end PairSum

end LTSmallExp.Comparison
