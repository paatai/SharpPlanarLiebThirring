import LTSmallExp.Comparison.Reduction.Profile
import LTSmallExp.Comparison.Reduction.Squares.Final
import LTSmallExp.Comparison.Reduction.BandOffsumPPairAux

/-!
# Section 10: (offsum), the slow receivers: the bound at a receiving point (lines 1737–1775)

Let `j` be a receiver and `y` a point of the support of its core `C_j`. Every sender `i` with
`t_i > t_j` contributes `t_i^r L(q_ij|y − x_i|)²`, `q_ij = max(e^{−3d}t_i, e^d t_j)`, to the
receiving weight `Γ_j(y)` (`OffsumP.recvWeight`); this is what the band sum of `‖P_{ji}‖²` gives,
since `e^{−d}κ ≥ q_ij` in every band where `i` is active and `j` is slow. The claim is
`Γ_j(y) ≤ e^{−dA/16} (t_j^r e_j + Σ_{t_i > t_j, s_ij ≤ 4d} t_j^r L(v_ij)²)`
(`OffsumP.eventually_recvWeight_le`), from (pack), the microscopic radius of the cores and the
witness bound (gain) at `j`:

* `s_ij ≤ log 3`: `t_i^r L(q_ij|y − x_i|)² ≤ 2e⁷ d⁻¹ e^{−dA/6} e^{−dv_ij/2} t_j^r L(v_ij)²`,
  since `v_ij ≥ A/6`; for `s_ij ≤ 4d` this gives the term `e^{−dA/16} t_j^r L(v_ij)²` directly;
* `4d < s_ij ≤ log 3`: the same bound divided by (gain), summed by packing of the centers at the
  scale `A/(6t_j)` with the weight `e^{−dv_ij/2}`;
* `log 3 < s_ij ≤ 2J/g`: by (gain),
  `t_i^r L(q_ij|y − x_i|)² ≤ e^{r s_ij} 2e² e^{−2T_i/3} (g⁻¹ + s_ij)/cw · t_j^r e_j`,
  `T_i = t_i|y − x_i| ≥ A/2` by (pack), summed by packing in the at most `2J/g + 1` classes
  `⌊s_ij⌋ = n`;
* `s_ij > 2J/g`: (pack) with `min` gives `T_i ≥ e^n A/2` in the class `⌊s_ij⌋ = n`, and the classes
  decay geometrically.

Each of the last three classes contributes at most `e^{−dA/16}/3 · t_j^r e_j`; the conditions on
`g` are collected in `OffsumP.RecvNum`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumP

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The receiving weight `Γ_j(y) = Σ_{t_i > t_j} t_i^r L(q_ij|y − x_i|)²`,
`q_ij = max(e^{−3d}t_i, e^d t_j)`. -/
def recvWeight (g d : ℝ) (t : ι → ℝ) (x : ι → Plane) (j : ι) (y : Plane) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => t j < t i),
    t i ^ r g * Lfun (max (Real.exp (-(3 * d)) * t i) (Real.exp d * t j) * dist y (x i)) ^ 2

open Classical in
/-- The share `t_j^r e_j + Σ_{t_i > t_j, s_ij ≤ 4d} t_j^r L(v_ij)²` of `G` of the receiver `j`. -/
def recvShare (g d : ℝ) (t : ι → ℝ) (x : ι → Plane) (e : ι → ℝ) (j : ι) : ℝ :=
  t j ^ r g * e j + ∑ i ∈ Finset.univ.filter (fun i => t j < t i ∧ sgap t i j ≤ 4 * d),
    t j ^ r g * Lfun (vdist t x i j) ^ 2

/-- The hypotheses on the sites at the coupling `g`: (pack) between the centers and the supports
(`A/2` with `max`, and with `min` when `s_ij ≥ 2J/g`), the separation of the centers, the
microscopic radius of the cores, and the witness bound (gain) with constant `cw`. -/
structure PairHyp (g cw : ℝ) (t : ι → ℝ) (x : ι → Plane) (C : ι → Plane → ℝ) (e : ι → ℝ) :
    Prop where
  t_pos : ∀ i, 0 < t i
  e_nonneg : ∀ i, 0 ≤ e i
  pack_max : ∀ i j, i ≠ j → ∀ y, C j y ≠ 0 → Scales.A g / 2 ≤ max (t i) (t j) * dist y (x i)
  pack_min : ∀ i j, i ≠ j → 2 * Scales.J g / g ≤ |Real.log (t i / t j)| → ∀ y, C j y ≠ 0 →
    Scales.A g / 2 ≤ min (t i) (t j) * dist y (x i)
  sep : ∀ i i', i ≠ i' → Scales.A g / 2 ≤ max (t i) (t i') * dist (x i) (x i')
  core : ∀ j y, C j y ≠ 0 → t j * dist y (x j) ≤ 1
  witness : ∀ i j, Real.exp (4 * Scales.d₀' g) * t j < t i →
    cw * Lfun (vdist t x j i) ^ 2 / (g⁻¹ + sgap t j i) ≤ e j

section Bounds

variable {g cw : ℝ} {t : ι → ℝ} {x : ι → Plane} {C : ι → Plane → ℝ} {e : ι → ℝ}

omit [Fintype ι] in
/-- The witness bound in the form `L(v_ij)² ≤ (g⁻¹ + s_ij) e_j / cw`. -/
theorem PairHyp.Lfun_sq_le (h : PairHyp g cw t x C e) (hcw : 0 < cw) (hg : 0 < g) {i j : ι}
    (hij : Real.exp (4 * Scales.d₀' g) * t j < t i) :
    Lfun (vdist t x i j) ^ 2 ≤ (g⁻¹ + sgap t i j) / cw * e j := by
  have hw := h.witness i j hij
  rw [vdist_swap, sgap_swap] at hw
  have hpos : 0 < g⁻¹ + sgap t i j := add_pos_of_pos_of_nonneg (inv_pos.2 hg) (sgap_nonneg t i j)
  rw [div_le_iff₀ hpos] at hw
  rw [div_mul_eq_mul_div, le_div_iff₀ hcw]
  linarith

omit [Fintype ι] in
/-- A sender comparable to the receiver is far from it in units of `t_j`: `v_ij ≥ A/6`. -/
theorem PairHyp.A_div_six_le_vdist (h : PairHyp g cw t x C e) {i j : ι} (hij : t j < t i)
    (h3 : t i ≤ 3 * t j) : Scales.A g / 6 ≤ vdist t x i j := by
  have hne : i ≠ j := fun hh => lt_irrefl (t j) (hh ▸ hij)
  have hsep := h.sep i j hne
  rw [max_eq_left hij.le] at hsep
  have : t i * dist (x i) (x j) ≤ 3 * t j * dist (x i) (x j) :=
    mul_le_mul_of_nonneg_right h3 dist_nonneg
  rw [vdist_of_lt x hij]
  linarith

omit [Fintype ι] in
/-- The contribution `t_i^r L(q_ij|y − x_i|)²` of a sender `i` to `Γ_j(y)`. -/
def recvTerm (g d : ℝ) (t : ι → ℝ) (x : ι → Plane) (j : ι) (y : Plane) (i : ι) : ℝ :=
  t i ^ r g * Lfun (max (Real.exp (-(3 * d)) * t i) (Real.exp d * t j) * dist y (x i)) ^ 2

omit [Fintype ι] in
/-- A sender comparable to the receiver, `t_j < t_i ≤ 3t_j`:
`t_i^r L(q_ij|y − x_i|)² ≤ e t_j^r · 2e⁶d⁻¹ e^{−dA/6} e^{−dv_ij/2} L(v_ij)²`. -/
theorem recvTerm_le_near (h : PairHyp g cw t x C e) (hn : RecvNum g cw) {i j : ι} {y : Plane}
    (hy : C j y ≠ 0) (hij : t j < t i) (hs : sgap t i j ≤ Real.log 3) :
    recvTerm g (Scales.d₀' g) t x j y i ≤ Real.exp 1 * t j ^ r g *
      (2 * Real.exp 6 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.A g / 6)) *
        Real.exp (-(Scales.d₀' g * vdist t x i j / 2)) * Lfun (vdist t x i j) ^ 2) := by
  have hj := h.t_pos j
  have hd := hn.d_pos
  have hd1 := hn.d_le
  have hg0 := hn.g_pos
  have hg1 := hn.g_le
  have hs0 := sgap_nonneg t i j
  have h3 : t i ≤ 3 * t j := le_mul_of_sgap_le hj hij (by norm_num) hs
  have hr : t i ^ r g ≤ Real.exp 1 * t j ^ r g := by
    rw [rpow_eq_exp_sgap_mul hj hij]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hj.le _)
    have := log_three_le_two
    simp only [LTFixedRank.Exps.r]
    nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = vdist t x i j := ⟨_, rfl⟩
  rw [← hv]
  have hv' : v = t j * dist (x i) (x j) := by rw [hv, vdist_of_lt x hij]
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  have hvA : Scales.A g / 6 ≤ v := hv ▸ h.A_div_six_le_vdist hij h3
  obtain ⟨u, hu⟩ : ∃ u, u = max (Real.exp (-(3 * Scales.d₀' g)) * t i)
      (Real.exp (Scales.d₀' g) * t j) * dist y (x i) := ⟨_, rfl⟩
  have hterm : recvTerm g (Scales.d₀' g) t x j y i = t i ^ r g * Lfun u ^ 2 := by
    rw [hu]; rfl
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg (le_max_of_le_right (by positivity)) dist_nonneg
  have hcore := h.core j y hy
  have htri : dist (x i) (x j) ≤ dist y (x i) + dist y (x j) := by
    calc dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
      _ = dist y (x i) + dist y (x j) := by rw [dist_comm (x i) y]
  have huv : Real.exp (Scales.d₀' g) * (v - 1) ≤ u := by
    have h1 : Real.exp (Scales.d₀' g) * t j * dist y (x i) ≤ u := by
      rw [hu]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    have h2 : v - 1 ≤ t j * dist y (x i) := by
      have := mul_le_mul_of_nonneg_left htri hj.le
      rw [hv']; nlinarith
    calc Real.exp (Scales.d₀' g) * (v - 1) ≤ Real.exp (Scales.d₀' g) * (t j * dist y (x i)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (Scales.d₀' g) * t j * dist y (x i) := by ring
      _ ≤ u := h1
  have hL := Lfun_sq_le_of_exp_mul_le hv0 hu0 huv
  have he6 : Real.exp (2 * Real.exp (Scales.d₀' g)) ≤ Real.exp 6 := by
    refine Real.exp_le_exp.2 ?_
    have : Real.exp (Scales.d₀' g) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have := Real.exp_one_lt_d9
    linarith
  have hfac : (1 + v) * Real.exp (-(2 * Scales.d₀' g * v)) ≤
      2 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.A g / 6)) *
        Real.exp (-(Scales.d₀' g * v / 2)) := by
    have e1 : Real.exp (-(2 * Scales.d₀' g * v)) = Real.exp (-(Scales.d₀' g * v / 2)) *
        Real.exp (-(Scales.d₀' g * v)) * Real.exp (-(Scales.d₀' g * v / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h1 := one_add_mul_exp_neg_le (v := v) hd (by linarith)
    have h2 : Real.exp (-(Scales.d₀' g * v)) ≤ Real.exp (-(Scales.d₀' g * Scales.A g / 6)) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [e1]
    calc (1 + v) * (Real.exp (-(Scales.d₀' g * v / 2)) * Real.exp (-(Scales.d₀' g * v)) *
          Real.exp (-(Scales.d₀' g * v / 2)))
        = (1 + v) * Real.exp (-(Scales.d₀' g * v / 2)) * Real.exp (-(Scales.d₀' g * v)) *
            Real.exp (-(Scales.d₀' g * v / 2)) := by ring
      _ ≤ 2 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.A g / 6)) *
            Real.exp (-(Scales.d₀' g * v / 2)) := by
        gcongr
  calc recvTerm g (Scales.d₀' g) t x j y i = t i ^ r g * Lfun u ^ 2 := hterm
    _ ≤ Real.exp 1 * t j ^ r g * (Real.exp (2 * Real.exp (Scales.d₀' g)) *
          ((1 + v) * Real.exp (-(2 * Scales.d₀' g * v))) * Lfun v ^ 2) :=
        mul_le_mul hr hL (sq_nonneg _) (by positivity)
    _ ≤ Real.exp 1 * t j ^ r g * (Real.exp 6 * (2 / Scales.d₀' g *
          Real.exp (-(Scales.d₀' g * Scales.A g / 6)) * Real.exp (-(Scales.d₀' g * v / 2))) *
          Lfun v ^ 2) := by
        gcongr
    _ = _ := by ring

omit [Fintype ι] in
/-- A sender far above the receiver, `t_i > 3t_j`, with (gain):
`t_i^r L(q_ij|y − x_i|)² ≤ e^{r s_ij} · 2e² e^{−2T_i/3} · (g⁻¹ + s_ij)/cw · t_j^r e_j`,
`T_i = t_i|y − x_i|`. -/
theorem recvTerm_le_far (h : PairHyp g cw t x C e) (hcw : 0 < cw) (hn : RecvNum g cw) {i j : ι}
    {y : Plane} (hy : C j y ≠ 0) (hij : t j < t i) (hs : Real.log 3 < sgap t i j) :
    recvTerm g (Scales.d₀' g) t x j y i ≤
      Real.exp (r g * sgap t i j) * (2 * Real.exp 2 * Real.exp (-(2 / 3 * (t i * dist y (x i))))) *
        ((g⁻¹ + sgap t i j) / cw) * (t j ^ r g * e j) := by
  have hj := h.t_pos j
  have hd := hn.d_pos
  have hd1 := hn.d_le
  have h3 : 3 * t j < t i := mul_lt_of_lt_sgap hj hij (by norm_num) hs
  have hwit : Real.exp (4 * Scales.d₀' g) * t j < t i := by
    have h4 : 4 * Scales.d₀' g < Real.log 3 := by linarith [one_lt_log_three]
    exact mul_lt_of_lt_sgap hj hij (Real.exp_pos _) (by rw [Real.log_exp]; linarith)
  have hW := h.Lfun_sq_le hcw hn.g_pos hwit
  obtain ⟨v, hv⟩ : ∃ v, v = vdist t x i j := ⟨_, rfl⟩
  rw [← hv] at hW
  have hv' : v = t j * dist (x i) (x j) := by rw [hv, vdist_of_lt x hij]
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = max (Real.exp (-(3 * Scales.d₀' g)) * t i)
      (Real.exp (Scales.d₀' g) * t j) * dist y (x i) := ⟨_, rfl⟩
  have hterm : recvTerm g (Scales.d₀' g) t x j y i = t i ^ r g * Lfun u ^ 2 := by
    rw [hu]; rfl
  have hw0 : 0 ≤ t j * dist y (x i) := by positivity
  have hu1 : 11 / 12 * (t i * dist y (x i)) ≤ u := by
    have h1 : 11 / 12 ≤ Real.exp (-(3 * Scales.d₀' g)) := by
      linarith [Real.add_one_le_exp (-(3 * Scales.d₀' g))]
    have h2 : 0 ≤ t i * dist y (x i) := mul_nonneg (h.t_pos i).le dist_nonneg
    calc 11 / 12 * (t i * dist y (x i)) ≤ Real.exp (-(3 * Scales.d₀' g)) * (t i * dist y (x i)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = Real.exp (-(3 * Scales.d₀' g)) * t i * dist y (x i) := by ring
      _ ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have hcore := h.core j y hy
  have htri : dist (x i) (x j) ≤ dist y (x i) + dist y (x j) := by
    calc dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
      _ = dist y (x i) + dist y (x j) := by rw [dist_comm (x i) y]
  have hvw : v ≤ t j * dist y (x i) + 1 := by
    have := mul_le_mul_of_nonneg_left htri hj.le
    rw [hv']; nlinarith
  have hwT : 3 * (t j * dist y (x i)) ≤ t i * dist y (x i) := by
    have := mul_le_mul_of_nonneg_right h3.le (dist_nonneg (x := y) (y := x i))
    linarith
  have hL := Lfun_sq_le_of_far hw0 hv0 hu1 hvw hwT
  calc recvTerm g (Scales.d₀' g) t x j y i = t i ^ r g * Lfun u ^ 2 := hterm
    _ = Real.exp (r g * sgap t i j) * t j ^ r g * Lfun u ^ 2 := by
        rw [rpow_eq_exp_sgap_mul hj hij]
    _ ≤ Real.exp (r g * sgap t i j) * t j ^ r g * (2 * Real.exp 2 *
          Real.exp (-(2 / 3 * (t i * dist y (x i)))) * ((g⁻¹ + sgap t i j) / cw * e j)) := by
        gcongr
        exact hL.trans (mul_le_mul_of_nonneg_left hW (by positivity))
    _ = _ := by ring

omit [Fintype ι] in
/-- The senders with `s_ij ≤ 4d`, termwise:
`t_i^r L(q_ij|y − x_i|)² ≤ e^{−dA/16} t_j^r L(v_ij)²`. -/
theorem recvTerm_le_close (h : PairHyp g cw t x C e) (hcw : 0 < cw) (hn : RecvNum g cw) {i j : ι}
    {y : Plane} (hy : C j y ≠ 0) (hij : t j < t i) (hs : sgap t i j ≤ 4 * Scales.d₀' g) :
    recvTerm g (Scales.d₀' g) t x j y i ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * (t j ^ r g * Lfun (vdist t x i j) ^ 2) := by
  have hj := h.t_pos j
  have hd := hn.d_pos
  have hs3 : sgap t i j ≤ Real.log 3 := hs.trans (by linarith [one_lt_log_three, hn.d_le])
  have hnear := recvTerm_le_near h hn hy hij hs3
  have h3 : t i ≤ 3 * t j := le_mul_of_sgap_le hj hij (by norm_num) hs3
  have hvA := h.A_div_six_le_vdist hij h3
  have hexp : Real.exp (-(Scales.d₀' g * vdist t x i j / 2)) ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 12)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hK : 2 * Real.exp 7 ≤ 500 * Real.exp 7 * (1 + packHalf / cw) := by
    have := div_nonneg packHalf_pos.le hcw.le
    nlinarith [Real.exp_pos 7]
  have hnum := absorb_close hn.g_pos (by linarith [hn.g_le]) hn.g_le_d (by linarith [hn.dA_ge]) hK
    hn.small
  calc recvTerm g (Scales.d₀' g) t x j y i ≤ _ := hnear
    _ ≤ Real.exp 1 * t j ^ r g * (2 * Real.exp 6 / Scales.d₀' g *
          Real.exp (-(Scales.d₀' g * Scales.A g / 6)) *
          Real.exp (-(Scales.d₀' g * Scales.A g / 12)) * Lfun (vdist t x i j) ^ 2) := by
        gcongr
    _ = Real.exp 1 * (2 * Real.exp 6 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.A g / 6)) *
          Real.exp (-(Scales.d₀' g * Scales.A g / 12))) *
          (t j ^ r g * Lfun (vdist t x i j) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)

omit [Fintype ι] in
/-- The senders with `4d < s_ij ≤ log 3`: (gain), and packing of their centers at the scale
`A/(6t_j)` with the weight `e^{−dv_ij/2}`. -/
theorem sum_recvTerm_le_comparable (h : PairHyp g cw t x C e) (hcw : 0 < cw) (hn : RecvNum g cw)
    {j : ι} {y : Plane} (hy : C j y ≠ 0) (S : Finset ι)
    (hS : ∀ i ∈ S, t j < t i ∧ 4 * Scales.d₀' g < sgap t i j ∧ sgap t i j ≤ Real.log 3) :
    ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) / 3 * (t j ^ r g * e j) := by
  have hj := h.t_pos j
  have hd := hn.d_pos
  have hg := hn.g_pos
  have hej := h.e_nonneg j
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp 1 * (2 * Real.exp 6 / Scales.d₀' g *
      Real.exp (-(Scales.d₀' g * Scales.A g / 6))) * (2 / g / cw) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hpt : ∀ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i ≤
      K * (t j ^ r g * e j) * Real.exp (-(Scales.d₀' g * t j * dist (x j) (x i) / 2)) := by
    intro i hi
    obtain ⟨hij, hs4, hs3⟩ := hS i hi
    have hnear := recvTerm_le_near h hn hy hij hs3
    have hwit : Real.exp (4 * Scales.d₀' g) * t j < t i :=
      mul_lt_of_lt_sgap hj hij (Real.exp_pos _) (by rw [Real.log_exp]; exact hs4)
    have hW := h.Lfun_sq_le hcw hg hwit
    have hW' : Lfun (vdist t x i j) ^ 2 ≤ 2 / g / cw * e j := by
      refine hW.trans (mul_le_mul_of_nonneg_right ?_ hej)
      refine div_le_div_of_nonneg_right ?_ hcw.le
      have h4 : 4 ≤ g⁻¹ := by rw [le_inv_comm₀ (by norm_num) hg]; linarith [hn.g_le]
      have := log_three_le_two
      have e2 : 2 / g = g⁻¹ + g⁻¹ := by ring
      rw [e2]; linarith
    have hv : vdist t x i j = t j * dist (x i) (x j) := vdist_of_lt x hij
    calc recvTerm g (Scales.d₀' g) t x j y i ≤ _ := hnear
      _ ≤ Real.exp 1 * t j ^ r g * (2 * Real.exp 6 / Scales.d₀' g *
            Real.exp (-(Scales.d₀' g * Scales.A g / 6)) *
            Real.exp (-(Scales.d₀' g * vdist t x i j / 2)) * (2 / g / cw * e j)) := by
          gcongr
      _ = K * (t j ^ r g * e j) * Real.exp (-(Scales.d₀' g * t j * dist (x j) (x i) / 2)) := by
          rw [hK, hv, dist_comm (x i) (x j)]; ring_nf
  have hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' →
      Scales.d₀' g * Scales.A g / 6 / (Scales.d₀' g * t j) ≤ dist (x i) (x i') := by
    intro i hi i' hi' hne
    have h3 : t i ≤ 3 * t j := le_mul_of_sgap_le hj (hS i hi).1 (by norm_num) (hS i hi).2.2
    have h3' : t i' ≤ 3 * t j := le_mul_of_sgap_le hj (hS i' hi').1 (by norm_num) (hS i' hi').2.2
    have hs := h.sep i i' hne
    have h1 : Scales.A g / 2 ≤ 3 * t j * dist (x i) (x i') :=
      hs.trans (mul_le_mul_of_nonneg_right (max_le h3 h3') dist_nonneg)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpack := sum_exp_half_le_of_sep S x (x j) (lam := Scales.d₀' g * t j)
    (σ := Scales.d₀' g * Scales.A g / 6) (by positivity) (by linarith [hn.dA_ge]) hsep
  have hnum := absorb_comparable (K := 500 * Real.exp 7 * (1 + packHalf / cw)) hg
    (by linarith [hn.g_le]) hcw hn.g_le_d (by linarith [hn.dA_ge])
    (le_recvConst hcw (by norm_num) le_rfl) hn.small
  rw [← hK] at hnum
  calc ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i
      ≤ ∑ i ∈ S, K * (t j ^ r g * e j) *
          Real.exp (-(Scales.d₀' g * t j * dist (x j) (x i) / 2)) := Finset.sum_le_sum hpt
    _ = K * (t j ^ r g * e j) *
          ∑ i ∈ S, Real.exp (-(Scales.d₀' g * t j * dist (x j) (x i) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ K * (t j ^ r g * e j) * (9 * packHalf) := by gcongr
    _ = K * (9 * packHalf) * (t j ^ r g * e j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)

omit [Fintype ι] in
/-- The senders with `⌊s_ij⌋ = n` have `e^n t_j ≤ t_i ≤ e^{n+1} t_j`; their centers are
`A/(2e^{n+1}t_j)`-separated, so `Σ e^{−e^n t_j|y − x_i|/2} ≤ 9 packHalf`. -/
theorem sum_class_exp_le (h : PairHyp g cw t x C e) (hn : RecvNum g cw) {j : ι} (y : Plane)
    (S : Finset ι) (hS : ∀ i ∈ S, t j < t i) (n : ℕ) :
    ∑ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n),
      Real.exp (-(Real.exp n * t j * dist y (x i) / 2)) ≤ 9 * packHalf := by
  have hj := h.t_pos j
  refine sum_exp_half_le_of_sep _ x y (lam := Real.exp n * t j)
    (σ := Scales.A g / (2 * Real.exp 1)) (by positivity) ?_ ?_
  · rw [le_div_iff₀ (by positivity), one_mul]
    linarith [hn.A_ge, Real.exp_one_lt_d9]
  · intro i hi i' hi' hne
    have hlt : ∀ k ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n),
        t k ≤ Real.exp n * Real.exp 1 * t j := by
      intro k hk
      obtain ⟨hkS, hkn⟩ := Finset.mem_filter.1 hk
      have h1 : sgap t k j ≤ n + 1 := by
        have := Nat.lt_floor_add_one (sgap t k j)
        rw [hkn] at this
        exact this.le
      rw [← Real.exp_add]
      exact le_mul_of_sgap_le hj (hS k hkS) (Real.exp_pos _) (by rw [Real.log_exp]; exact h1)
    have hs := h.sep i i' hne
    have h1 : Scales.A g / 2 ≤ Real.exp n * Real.exp 1 * t j * dist (x i) (x i') :=
      hs.trans (mul_le_mul_of_nonneg_right (max_le (hlt i hi) (hlt i' hi')) dist_nonneg)
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith

omit [Fintype ι] in
/-- The senders with `log 3 < s_ij ≤ 2J/g`: the far bound with (gain), `T_i ≥ A/2` by (pack),
and packing in at most `2J/g + 1` classes `⌊s_ij⌋ = n`. -/
theorem sum_recvTerm_le_moderate (h : PairHyp g cw t x C e) (hcw : 0 < cw) (hn : RecvNum g cw)
    {j : ι} {y : Plane} (hy : C j y ≠ 0) (S : Finset ι)
    (hS : ∀ i ∈ S, t j < t i ∧ Real.log 3 < sgap t i j ∧ sgap t i j ≤ 2 * Scales.J g / g) :
    ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) / 3 * (t j ^ r g * e j) := by
  have hj := h.t_pos j
  have hg := hn.g_pos
  have hej := h.e_nonneg j
  have hJ := hn.one_le_J
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (4 * Scales.J g) *
      (2 * Real.exp 2 * Real.exp (-(Scales.A g / 12))) * (3 * Scales.J g / g / cw) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hpt : ∀ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i ≤
      K * (t j ^ r g * e j) * Real.exp (-(t i * dist y (x i) / 2)) := by
    intro i hi
    obtain ⟨hij, hs3, hsJ⟩ := hS i hi
    have hfar := recvTerm_le_far h hcw hn hy hij hs3
    have hne : i ≠ j := fun hh => lt_irrefl (t j) (hh ▸ hij)
    have hs0 := sgap_nonneg t i j
    have hT : Scales.A g / 2 ≤ t i * dist y (x i) := by
      have := h.pack_max i j hne y hy
      rwa [max_eq_left hij.le] at this
    have h1 : Real.exp (r g * sgap t i j) ≤ Real.exp (4 * Scales.J g) := by
      refine Real.exp_le_exp.2 ?_
      have : g * sgap t i j ≤ 2 * Scales.J g := by
        rw [le_div_iff₀ hg] at hsJ; linarith
      simp only [LTFixedRank.Exps.r]
      linarith
    have h2 : Real.exp (-(2 / 3 * (t i * dist y (x i)))) ≤
        Real.exp (-(Scales.A g / 12)) * Real.exp (-(t i * dist y (x i) / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : (g⁻¹ + sgap t i j) / cw ≤ 3 * Scales.J g / g / cw := by
      refine div_le_div_of_nonneg_right ?_ hcw.le
      have : g⁻¹ ≤ Scales.J g / g := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hJ hg.le
      calc g⁻¹ + sgap t i j ≤ Scales.J g / g + 2 * Scales.J g / g := add_le_add this hsJ
        _ = 3 * Scales.J g / g := by ring
    calc recvTerm g (Scales.d₀' g) t x j y i ≤ _ := hfar
      _ ≤ Real.exp (4 * Scales.J g) * (2 * Real.exp 2 * (Real.exp (-(Scales.A g / 12)) *
            Real.exp (-(t i * dist y (x i) / 2)))) * (3 * Scales.J g / g / cw) *
            (t j ^ r g * e j) := by
          gcongr
      _ = K * (t j ^ r g * e j) * Real.exp (-(t i * dist y (x i) / 2)) := by rw [hK]; ring
  have hcl : ∀ i ∈ S, Real.exp (-(t i * dist y (x i) / 2)) ≤
      Real.exp (-(Real.exp ⌊sgap t i j⌋₊ * t j * dist y (x i) / 2)) := by
    intro i hi
    have h1 := exp_mul_le_of_le_sgap hj (hS i hi).1 (Nat.floor_le (sgap_nonneg t i j))
    have h2 := mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := y) (y := x i))
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊2 * Scales.J g / g⌋₊ := ⟨_, rfl⟩
  have hmaps : ∀ i ∈ S, ⌊sgap t i j⌋₊ ∈ Finset.range (N + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (hN ▸ Nat.floor_mono (hS i hi).2.2))
  have hsum : ∑ i ∈ S, Real.exp (-(t i * dist y (x i) / 2)) ≤ ((N : ℝ) + 1) * (9 * packHalf) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ n ∈ Finset.range (N + 1), ∑ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n),
          Real.exp (-(t i * dist y (x i) / 2))
        ≤ ∑ n ∈ Finset.range (N + 1), 9 * packHalf := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine (Finset.sum_le_sum fun i hi => ?_).trans
            (sum_class_exp_le h hn y S (fun i hi => (hS i hi).1) n)
          obtain ⟨hiS, hk⟩ := Finset.mem_filter.1 hi
          have := hcl i hiS
          rwa [hk] at this
      _ = ((N : ℝ) + 1) * (9 * packHalf) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hN' : (N : ℝ) + 1 ≤ 2 * Scales.J g / g + 1 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * Scales.J g / g)
    rw [← hN] at this
    linarith
  have hnum := absorb_moderate (K := 500 * Real.exp 7 * (1 + packHalf / cw)) hg
    (by linarith [hn.g_le]) hcw (by linarith [hn.d_le]) hJ hn.J_mul_le hn.J_le_A
    (le_recvConst hcw (by norm_num) (by norm_num)) hn.small
  rw [← hK] at hnum
  have hP := packHalf_pos
  calc ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i
      ≤ ∑ i ∈ S, K * (t j ^ r g * e j) * Real.exp (-(t i * dist y (x i) / 2)) :=
        Finset.sum_le_sum hpt
    _ = K * (t j ^ r g * e j) * ∑ i ∈ S, Real.exp (-(t i * dist y (x i) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ K * (t j ^ r g * e j) * ((2 * Scales.J g / g + 1) * (9 * packHalf)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right hN' (by positivity))
    _ = K * ((2 * Scales.J g / g + 1) * (9 * packHalf)) * (t j ^ r g * e j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)

omit [Fintype ι] in
/-- The senders with `s_ij > 2J/g`: (pack) with `min` gives `T_i ≥ e^n A/2` in the class
`⌊s_ij⌋ = n`, and the classes decay geometrically. -/
theorem sum_recvTerm_le_large (h : PairHyp g cw t x C e) (hcw : 0 < cw) (hn : RecvNum g cw) {j : ι}
    {y : Plane} (hy : C j y ≠ 0) (S : Finset ι)
    (hS : ∀ i ∈ S, t j < t i ∧ 2 * Scales.J g / g < sgap t i j) :
    ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) / 3 * (t j ^ r g * e j) := by
  have hj := h.t_pos j
  have hg := hn.g_pos
  have hg1 := hn.g_le
  have hej := h.e_nonneg j
  have hP := packHalf_pos
  have hnum := absorb_large (K := 500 * Real.exp 7 * (1 + packHalf / cw)) hg (by linarith) hcw
    (by linarith [hn.d_le]) (by linarith [hn.A_ge])
    (le_recvConst hcw (by norm_num) (by norm_num)) hn.small
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (2 - Scales.A g / 12) := ⟨_, rfl⟩
  rw [← hq] at hnum
  obtain ⟨hq1, hnum⟩ := hnum
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Real.exp 2 / g / cw * (9 * packHalf) * q * (t j ^ r g * e j) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hlev : ∀ n : ℕ, ∑ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n),
      recvTerm g (Scales.d₀' g) t x j y i ≤ M * q ^ n := by
    intro n
    have hpt : ∀ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n), recvTerm g (Scales.d₀' g) t x j y i ≤
        2 * Real.exp 2 / g / cw * (t j ^ r g * e j) * q ^ (n + 1) *
          Real.exp (-(Real.exp n * t j * dist y (x i) / 2)) := by
      intro i hi
      obtain ⟨hiS, hk⟩ := Finset.mem_filter.1 hi
      obtain ⟨hij, hsJ⟩ := hS i hiS
      have hJ := hn.one_le_J
      have hs3 : Real.log 3 < sgap t i j := by
        have : Real.log 3 ≤ 2 * Scales.J g / g := by
          rw [le_div_iff₀ hg]; nlinarith [log_three_le_two, one_lt_log_three]
        linarith
      have hfar := recvTerm_le_far h hcw hn hy hij hs3
      have hne : i ≠ j := fun hh => lt_irrefl (t j) (hh ▸ hij)
      have hs0 := sgap_nonneg t i j
      have hsn : (n : ℝ) ≤ sgap t i j := by
        have := Nat.floor_le hs0; rwa [hk] at this
      have hsn1 : sgap t i j < n + 1 := by
        have := Nat.lt_floor_add_one (sgap t i j); rwa [hk] at this
      have hpm : Scales.A g / 2 ≤ t j * dist y (x i) := by
        have := h.pack_min i j hne hsJ.le y hy
        rwa [min_eq_right hij.le] at this
      have hTn : Real.exp n * t j * dist y (x i) ≤ t i * dist y (x i) :=
        mul_le_mul_of_nonneg_right (exp_mul_le_of_le_sgap hj hij hsn) dist_nonneg
      have hTA : ((n : ℝ) + 1) * (Scales.A g / 2) ≤ t i * dist y (x i) := by
        have h1 : (n : ℝ) + 1 ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
        calc ((n : ℝ) + 1) * (Scales.A g / 2) ≤ Real.exp n * (t j * dist y (x i)) :=
              mul_le_mul h1 hpm (by linarith [hn.A_ge]) (Real.exp_pos _).le
          _ = Real.exp n * t j * dist y (x i) := by ring
          _ ≤ _ := hTn
      have f1 : Real.exp (r g * sgap t i j) ≤ Real.exp ((n : ℝ) + 1) := by
        refine Real.exp_le_exp.2 ?_
        have : g * sgap t i j ≤ 1 / 4 * sgap t i j := mul_le_mul_of_nonneg_right hg1 hs0
        have := Nat.cast_nonneg (α := ℝ) n
        simp only [LTFixedRank.Exps.r]
        linarith
      have f2 : Real.exp (-(2 / 3 * (t i * dist y (x i)))) ≤
          Real.exp (-(((n : ℝ) + 1) * (Scales.A g / 12))) *
            Real.exp (-(Real.exp n * t j * dist y (x i) / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have f3 : (g⁻¹ + sgap t i j) / cw ≤ Real.exp ((n : ℝ) + 1) / g / cw := by
        refine div_le_div_of_nonneg_right ?_ hcw.le
        have h1 : (n : ℝ) + 1 + 1 ≤ Real.exp ((n : ℝ) + 1) := Real.add_one_le_exp _
        have h2 : 1 ≤ g⁻¹ := by rw [one_le_inv₀ hg]; linarith
        have h3 : sgap t i j ≤ ((n : ℝ) + 1) * g⁻¹ := by
          have := Nat.cast_nonneg (α := ℝ) n
          nlinarith
        calc g⁻¹ + sgap t i j ≤ g⁻¹ + ((n : ℝ) + 1) * g⁻¹ := by linarith
          _ = ((n : ℝ) + 1 + 1) * g⁻¹ := by ring
          _ ≤ Real.exp ((n : ℝ) + 1) * g⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hg.le)
          _ = Real.exp ((n : ℝ) + 1) / g := by rw [div_eq_mul_inv]
      have e1 : Real.exp ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) *
          Real.exp (-(((n : ℝ) + 1) * (Scales.A g / 12))) = q ^ (n + 1) := by
        rw [hq, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
      calc recvTerm g (Scales.d₀' g) t x j y i ≤ _ := hfar
        _ ≤ Real.exp ((n : ℝ) + 1) * (2 * Real.exp 2 *
              (Real.exp (-(((n : ℝ) + 1) * (Scales.A g / 12))) *
                Real.exp (-(Real.exp n * t j * dist y (x i) / 2)))) *
              (Real.exp ((n : ℝ) + 1) / g / cw) * (t j ^ r g * e j) := by
            gcongr
        _ = 2 * Real.exp 2 / g / cw * (t j ^ r g * e j) * (Real.exp ((n : ℝ) + 1) *
              Real.exp ((n : ℝ) + 1) * Real.exp (-(((n : ℝ) + 1) * (Scales.A g / 12)))) *
              Real.exp (-(Real.exp n * t j * dist y (x i) / 2)) := by ring
        _ = _ := by rw [e1]
    calc ∑ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n), recvTerm g (Scales.d₀' g) t x j y i
        ≤ ∑ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n),
            2 * Real.exp 2 / g / cw * (t j ^ r g * e j) * q ^ (n + 1) *
              Real.exp (-(Real.exp n * t j * dist y (x i) / 2)) := Finset.sum_le_sum hpt
      _ = 2 * Real.exp 2 / g / cw * (t j ^ r g * e j) * q ^ (n + 1) *
            ∑ i ∈ S.filter (fun i => ⌊sgap t i j⌋₊ = n),
              Real.exp (-(Real.exp n * t j * dist y (x i) / 2)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp 2 / g / cw * (t j ^ r g * e j) * q ^ (n + 1) * (9 * packHalf) := by
          gcongr
          exact sum_class_exp_le h hn y S (fun i hi => (hS i hi).1) n
      _ = M * q ^ n := by rw [hM, pow_succ]; ring
  calc ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i ≤ M / (1 - q) :=
        sum_le_of_level_sum S (fun i => ⌊sgap t i j⌋₊) _ hq0 (by linarith) hM0 hlev
    _ ≤ 2 * M := by rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = 2 * (2 * Real.exp 2 / g / cw * (9 * packHalf) * q) * (t j ^ r g * e j) := by rw [hM]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)

/-- The bound at a receiving point for a fixed `g` satisfying `RecvNum`: the senders split into
`s_ij ≤ 4d`, `4d < s_ij ≤ log 3`, `log 3 < s_ij ≤ 2J/g` and `s_ij > 2J/g`. -/
theorem recvWeight_le_of_recvNum (hcw : 0 < cw) (hn : RecvNum g cw) (h : PairHyp g cw t x C e)
    {j : ι} {y : Plane} (hy : C j y ≠ 0) :
    recvWeight g (Scales.d₀' g) t x j y ≤
      Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * recvShare g (Scales.d₀' g) t x e j := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = Finset.univ.filter (fun i => t j < t i) := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ S ↔ t j < t i := by intro i; rw [hS]; simp
  have hW : recvWeight g (Scales.d₀' g) t x j y =
      ∑ i ∈ S, recvTerm g (Scales.d₀' g) t x j y i := by
    rw [hS]; rfl
  have hR : recvShare g (Scales.d₀' g) t x e j = t j ^ r g * e j +
      ∑ i ∈ S.filter (fun i => sgap t i j ≤ 4 * Scales.d₀' g),
        t j ^ r g * Lfun (vdist t x i j) ^ 2 := by
    rw [recvShare, hS, Finset.filter_filter]
  rw [hW, hR, ← Finset.sum_filter_add_sum_filter_not S (fun i => sgap t i j ≤ 4 * Scales.d₀' g)]
  obtain ⟨T1, hT1⟩ : ∃ T1 : Finset ι,
      T1 = S.filter (fun i => ¬ sgap t i j ≤ 4 * Scales.d₀' g) := ⟨_, rfl⟩
  rw [← hT1, ← Finset.sum_filter_add_sum_filter_not T1 (fun i => sgap t i j ≤ Real.log 3)]
  obtain ⟨T2, hT2⟩ : ∃ T2 : Finset ι,
      T2 = T1.filter (fun i => ¬ sgap t i j ≤ Real.log 3) := ⟨_, rfl⟩
  rw [← hT2, ← Finset.sum_filter_add_sum_filter_not T2 (fun i => sgap t i j ≤ 2 * Scales.J g / g)]
  have hmem1 : ∀ i ∈ T1, t j < t i ∧ 4 * Scales.d₀' g < sgap t i j := by
    intro i hi
    rw [hT1, Finset.mem_filter, hmem, not_le] at hi
    exact hi
  have hmem2 : ∀ i ∈ T2, t j < t i ∧ Real.log 3 < sgap t i j := by
    intro i hi
    rw [hT2, Finset.mem_filter, not_le] at hi
    exact ⟨(hmem1 i hi.1).1, hi.2⟩
  have h1 : ∑ i ∈ S.filter (fun i => sgap t i j ≤ 4 * Scales.d₀' g),
      recvTerm g (Scales.d₀' g) t x j y i ≤
        Real.exp (-(Scales.d₀' g * Scales.A g / 16)) *
          ∑ i ∈ S.filter (fun i => sgap t i j ≤ 4 * Scales.d₀' g),
            t j ^ r g * Lfun (vdist t x i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_filter, hmem] at hi
    exact recvTerm_le_close h hcw hn hy hi.1 hi.2
  have h2 := sum_recvTerm_le_comparable h hcw hn hy (T1.filter (fun i => sgap t i j ≤ Real.log 3))
    (fun i hi => by
      rw [Finset.mem_filter] at hi
      exact ⟨(hmem1 i hi.1).1, (hmem1 i hi.1).2, hi.2⟩)
  have h3 := sum_recvTerm_le_moderate h hcw hn hy
    (T2.filter (fun i => sgap t i j ≤ 2 * Scales.J g / g))
    (fun i hi => by
      rw [Finset.mem_filter] at hi
      exact ⟨(hmem2 i hi.1).1, (hmem2 i hi.1).2, hi.2⟩)
  have h4 := sum_recvTerm_le_large h hcw hn hy
    (T2.filter (fun i => ¬ sgap t i j ≤ 2 * Scales.J g / g))
    (fun i hi => by
      rw [Finset.mem_filter, not_le] at hi
      exact ⟨(hmem2 i hi.1).1, hi.2⟩)
  linarith

end Bounds

/-- **The receiving weight at a point of a core** (lines 1737–1775):
`Γ_j(y) ≤ e^{−dA/16} (t_j^r e_j + Σ_{t_i > t_j, s_ij ≤ 4d} t_j^r L(v_ij)²)`. -/
theorem eventually_recvWeight_le {cw : ℝ} (hcw : 0 < cw) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (t : ι → ℝ) (x : ι → Plane)
      (C : ι → Plane → ℝ) (e : ι → ℝ), PairHyp g cw t x C e → ∀ j y, C j y ≠ 0 →
        recvWeight g (Scales.d₀' g) t x j y ≤
          Real.exp (-(Scales.d₀' g * Scales.A g / 16)) * recvShare g (Scales.d₀' g) t x e j := by
  filter_upwards [eventually_recvNum hcw] with g hn
  intro ι _ t x C e h j y hy
  exact recvWeight_le_of_recvNum hcw hn h hy

end OffsumP

end LTSmallExp.Comparison
