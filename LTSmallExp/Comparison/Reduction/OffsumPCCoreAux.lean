import LTSmallExp.Comparison.Reduction.OffsumPCDefs

/-!
# Section 10: (offsum), the slow receivers of a configuration: tools for a moderate point of a core

The bound at a receiving point of the compact case (`OffsumP.recvWeight_le_of_recvNum`) with the
poles `p_i` as momenta (lines 1737–1775). In place of (pack) and of the microscopic radius of the
cores there are the separation `K/max(t_i, t_i')` of the centers, the distance
`K/(2 max(t_i, t_j))` of `y` from the other centers, the radius `1/(K t_j)` of the core of the
receiver, and the profile bound `H_i(y)^g ≤ C₁ p_j^r`. With `v_ij = p_j|x_i − x_j|`,
`T_i = p_i|y − x_i|` and `L₁ = max(log(eC₁), 0)`, for the senders `p_i > p_j`:

* `s_ij ≤ log 3`: `v_ij ≥ K/6`, and
  `p_i^r L(q_ij|y − x_i|)² ≤ 2e⁷ d⁻¹ e^{−dK/6} e^{−dv_ij/2} p_j^r L(v_ij)²`; for `s_ij ≤ 4d` this
  is the term `e^{−dK/4}`, the others are summed through (gain) and packing at the scale
  `K/(6p_j)`;
* `s_ij > log 3`: by (gain),
  `p_i^r L(q_ij|y − x_i|)² ≤ e^{r s_ij} 2e² e^{−2T_i/3} (g⁻¹ + s_ij)/cw · p_j^r e_j` with
  `T_i ≥ K/4`, and the classes `⌊s_ij⌋ = n` are packed at the scale `K/(2e^{n+1} p_j)`;
* `log 3 < s_ij ≤ (L₁ + 1)/g`: `e^{r s_ij} ≤ e^{2(L₁ + 1)}` and at most `(L₁ + 1)/g + 1`
  classes;
* `s_ij > (L₁ + 1)/g`: the profile bound gives `T_i ≥ s_ij/(2·10⁵)`, which absorbs `e^{r s_ij}`
  for `g ≤ 2·10⁻⁷`, and the classes decay geometrically.

The constants are absorbed by `e^{−dK/40}` (`OffsumPC.CoreNum`), which leaves `e^{−dK/100}`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumPC

open OffsumP

theorem exp_tenth_le_two : Real.exp (1 / 10) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc Real.exp (1 / 10) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

/-- `H(y)^g = e^{−1 + 2g log t − 10⁵ g t|y − x|}`. -/
theorem profile_rpow {g ti : ℝ} (hg : 0 < g) (hti : 0 < ti) (xi y : Plane) :
    profile g ti xi y ^ g =
      Real.exp (-1 + 2 * g * Real.log ti - 10 ^ 5 * g * (ti * dist y xi)) := by
  unfold profile
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Real.exp_pos _).le,
    Real.mul_rpow (Real.exp_pos _).le (sq_nonneg _), ← Real.exp_mul, ← Real.exp_mul,
    Real.rpow_def_of_pos (pow_pos hti 2), Real.log_pow, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The sites -/

section Sites

variable {ι : Type*} {g cw : ℝ} {p t : ι → ℝ} {x : ι → Plane} {e : ι → ℝ}

theorem RecvHyp.t_le (h : RecvHyp g cw p t x e) (i : ι) : t i ≤ 2 * p i := by
  have hp := h.p_pos i
  have ht := h.t_pos i
  have h2 : Real.exp (-(1 / 10)) ≤ p i / t i := by
    calc Real.exp (-(1 / 10)) ≤ Real.exp (Real.log (p i / t i)) :=
          Real.exp_le_exp.2 (abs_le.1 (h.pole_close i)).1
      _ = p i / t i := Real.exp_log (div_pos hp ht)
  rw [le_div_iff₀ ht] at h2
  have h3 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by rw [← Real.exp_add]; simp
  calc t i = Real.exp (1 / 10) * (Real.exp (-(1 / 10)) * t i) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ Real.exp (1 / 10) * p i := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ 2 * p i := mul_le_mul_of_nonneg_right exp_tenth_le_two hp.le

theorem RecvHyp.p_le (h : RecvHyp g cw p t x e) (i : ι) : p i ≤ 2 * t i := by
  have hp := h.p_pos i
  have ht := h.t_pos i
  have h2 : p i / t i ≤ Real.exp (1 / 10) := by
    calc p i / t i = Real.exp (Real.log (p i / t i)) := (Real.exp_log (div_pos hp ht)).symm
      _ ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 (abs_le.1 (h.pole_close i)).2
  rw [div_le_iff₀ ht] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right exp_tenth_le_two ht.le)

theorem RecvHyp.sep_max (h : RecvHyp g cw p t x e) {i i' : ι} (hne : i ≠ i') :
    Scales.K g / max (t i) (t i') ≤ dist (x i) (x i') := by
  rcases le_total (t i) (t i') with hle | hle
  · rw [max_eq_right hle]; exact h.sep i i' hne hle
  · rw [max_eq_left hle, dist_comm]; exact h.sep i' i hne.symm hle

/-- The centers of two sites with poles at most `B` are `K/(2B)`-separated. -/
theorem RecvHyp.sep_le (h : RecvHyp g cw p t x e) (hK : 0 ≤ Scales.K g) {i i' : ι}
    (hne : i ≠ i') {B : ℝ} (hi : p i ≤ B) (hi' : p i' ≤ B) :
    Scales.K g / (2 * B) ≤ dist (x i) (x i') :=
  le_trans (div_le_div_of_nonneg_left hK (lt_max_of_lt_left (h.t_pos i))
    (max_le ((h.t_le i).trans (by linarith)) ((h.t_le i').trans (by linarith))))
    (h.sep_max hne)

/-- The radius of the core of the receiver in units of `p_j`. -/
theorem RecvHyp.core_radius (h : RecvHyp g cw p t x e) (hK : 2 ≤ Scales.K g) {j : ι}
    {y : Plane} (hc : t j * dist y (x j) ≤ 1 / Scales.K g) : p j * dist y (x j) ≤ 1 := by
  have h2 : 1 / Scales.K g ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
  calc p j * dist y (x j) ≤ 2 * t j * dist y (x j) :=
        mul_le_mul_of_nonneg_right (h.p_le j) dist_nonneg
    _ = 2 * (t j * dist y (x j)) := by ring
    _ ≤ 1 := by linarith

/-- A sender far from the point: `T_i = p_i|y − x_i| ≥ K/4`. -/
theorem RecvHyp.far_T (h : RecvHyp g cw p t x e) (hK : 0 ≤ Scales.K g) {i j : ι} {y : Plane}
    (hij : p j < p i) (hf : Scales.K g / (2 * max (t i) (t j)) ≤ dist y (x i)) :
    Scales.K g / 4 ≤ p i * dist y (x i) := by
  have hpi := h.p_pos i
  have hmax : max (t i) (t j) ≤ 2 * p i := max_le (h.t_le i) ((h.t_le j).trans (by linarith))
  have h1 : Scales.K g / (4 * p i) ≤ dist y (x i) :=
    le_trans (div_le_div_of_nonneg_left hK (mul_pos two_pos (lt_max_of_lt_left (h.t_pos i)))
      (by linarith)) hf
  rw [div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- **The profile bound at a large gap**: `H_i(y)^g ≤ C₁ p_j^r` and `g s_ij > L₁ + 1`,
`L₁ = max(log(eC₁), 0)`, give `p_i|y − x_i| ≥ s_ij/(2·10⁵)`. -/
theorem RecvHyp.large_T (h : RecvHyp g cw p t x e) (hg : 0 < g) (hg1 : g ≤ 1) {C₁ : ℝ}
    (hC₁ : 0 < C₁) {i j : ι} {y : Plane} (hij : p j < p i)
    (hpr : profile g (t i) (x i) y ^ g ≤ C₁ * p j ^ r g)
    (hs : (max (1 + Real.log C₁) 0 + 1) / g < sgap p i j) :
    sgap p i j / (2 * 10 ^ 5) ≤ p i * dist y (x i) := by
  have hpi := h.p_pos i
  have hpj := h.p_pos j
  have hti := h.t_pos i
  rw [profile_rpow hg hti, Real.rpow_def_of_pos hpj,
    show C₁ = Real.exp (Real.log C₁) from (Real.exp_log hC₁).symm, ← Real.exp_add,
    Real.exp_le_exp] at hpr
  have hpc := (abs_le.1 (h.pole_close i)).2
  rw [Real.log_div hpi.ne' hti.ne'] at hpc
  have hsg : sgap p i j = Real.log (p i) - Real.log (p j) := by
    rw [sgap, Real.log_div hpi.ne' hpj.ne', abs_of_pos]
    linarith [Real.log_lt_log hpj hij]
  rw [div_lt_iff₀ hg, hsg] at hs
  rw [hsg]
  have hL : 1 + Real.log C₁ ≤ max (1 + Real.log C₁) 0 := le_max_left _ _
  have hgc : g * (Real.log (p i) - 1 / 10) ≤ g * Real.log (t i) :=
    mul_le_mul_of_nonneg_left (by linarith) hg.le
  have hr : r g = 2 * g := rfl
  rw [hr] at hpr
  have key : g * (Real.log (p i) - Real.log (p j)) ≤ g * (10 ^ 5 * (t i * dist y (x i))) := by
    linarith
  have h1 := le_of_mul_le_mul_left key hg
  have h2 : t i * dist y (x i) ≤ 2 * (p i * dist y (x i)) := by
    have := mul_le_mul_of_nonneg_right (h.t_le i) (dist_nonneg (x := y) (y := x i))
    linarith
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The witness bound in the form `L(v_ij)² ≤ (g⁻¹ + s_ij) e_j / cw`. -/
theorem RecvHyp.Lfun_sq_le (h : RecvHyp g cw p t x e) (hcw : 0 < cw) (hg : 0 < g) {i j : ι}
    (hij : Real.exp (4 * Scales.d₀' g) * p j < p i) :
    Lfun (vdist p x i j) ^ 2 ≤ (g⁻¹ + sgap p i j) / cw * e j := by
  have hw := h.witness i j hij
  rw [vdist_swap, sgap_swap] at hw
  have hpos : 0 < g⁻¹ + sgap p i j := add_pos_of_pos_of_nonneg (inv_pos.2 hg) (sgap_nonneg p i j)
  rw [div_le_iff₀ hpos] at hw
  rw [div_mul_eq_mul_div, le_div_iff₀ hcw]
  linarith

/-! ### The terms of the senders -/

/-- A sender comparable to the receiver is far from it in its units: `v_ij ≥ K/6`. -/
theorem RecvHyp.K_div_six_le_vdist (h : RecvHyp g cw p t x e) (hK : 0 ≤ Scales.K g) {i j : ι}
    (hij : p j < p i) (hs : sgap p i j ≤ Real.log 3) : Scales.K g / 6 ≤ vdist p x i j := by
  have hj := h.p_pos j
  have h3 : p i ≤ 3 * p j := le_mul_of_sgap_le hj hij (by norm_num) hs
  have hne : i ≠ j := fun hh => lt_irrefl (p j) (hh ▸ hij)
  have hsep := h.sep_le hK hne h3 (by linarith : p j ≤ 3 * p j)
  rw [div_le_iff₀ (by positivity)] at hsep
  rw [vdist_of_lt x hij]
  linarith

/-- A sender comparable to the receiver, `p_j < p_i ≤ 3p_j`:
`p_i^r L(q_ij|y − x_i|)² ≤ e p_j^r · 2e⁶d⁻¹ e^{−dK/6} e^{−dv_ij/2} L(v_ij)²`. -/
theorem RecvHyp.recvTerm_le_near (h : RecvHyp g cw p t x e) (hg1 : g ≤ 1 / 4)
    (hd : 0 < Scales.d₀' g) (hd1 : Scales.d₀' g ≤ 1) (hK : 0 ≤ Scales.K g) {i j : ι}
    {y : Plane} (hc : p j * dist y (x j) ≤ 1) (hij : p j < p i) (hs : sgap p i j ≤ Real.log 3) :
    recvTerm g (Scales.d₀' g) p x j y i ≤ Real.exp 1 * p j ^ r g *
      (2 * Real.exp 6 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.K g / 6)) *
        Real.exp (-(Scales.d₀' g * vdist p x i j / 2)) * Lfun (vdist p x i j) ^ 2) := by
  have hj := h.p_pos j
  have hs0 := sgap_nonneg p i j
  have h3 : p i ≤ 3 * p j := le_mul_of_sgap_le hj hij (by norm_num) hs
  have hr : p i ^ r g ≤ Real.exp 1 * p j ^ r g := by
    rw [rpow_eq_exp_sgap_mul hj hij]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hj.le _)
    have := log_three_le_two
    simp only [LTFixedRank.Exps.r]
    nlinarith
  have hvK := h.K_div_six_le_vdist hK hij hs
  obtain ⟨v, hv⟩ : ∃ v, v = vdist p x i j := ⟨_, rfl⟩
  rw [← hv]
  rw [← hv] at hvK
  have hv' : v = p j * dist (x i) (x j) := by rw [hv, vdist_of_lt x hij]
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = max (Real.exp (-(3 * Scales.d₀' g)) * p i)
      (Real.exp (Scales.d₀' g) * p j) * dist y (x i) := ⟨_, rfl⟩
  have hterm : recvTerm g (Scales.d₀' g) p x j y i = p i ^ r g * Lfun u ^ 2 := by
    rw [hu]; rfl
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg (le_max_of_le_right (by positivity)) dist_nonneg
  have htri : dist (x i) (x j) ≤ dist y (x i) + dist y (x j) := by
    calc dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
      _ = dist y (x i) + dist y (x j) := by rw [dist_comm (x i) y]
  have huv : Real.exp (Scales.d₀' g) * (v - 1) ≤ u := by
    have h1 : Real.exp (Scales.d₀' g) * p j * dist y (x i) ≤ u := by
      rw [hu]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    have h2 : v - 1 ≤ p j * dist y (x i) := by
      have := mul_le_mul_of_nonneg_left htri hj.le
      rw [hv']; nlinarith
    calc Real.exp (Scales.d₀' g) * (v - 1) ≤ Real.exp (Scales.d₀' g) * (p j * dist y (x i)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (Scales.d₀' g) * p j * dist y (x i) := by ring
      _ ≤ u := h1
  have hL := Lfun_sq_le_of_exp_mul_le hv0 hu0 huv
  have he6 : Real.exp (2 * Real.exp (Scales.d₀' g)) ≤ Real.exp 6 := by
    refine Real.exp_le_exp.2 ?_
    have : Real.exp (Scales.d₀' g) ≤ Real.exp 1 := Real.exp_le_exp.2 hd1
    have := Real.exp_one_lt_d9
    linarith
  have hfac : (1 + v) * Real.exp (-(2 * Scales.d₀' g * v)) ≤
      2 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.K g / 6)) *
        Real.exp (-(Scales.d₀' g * v / 2)) := by
    have e1 : Real.exp (-(2 * Scales.d₀' g * v)) = Real.exp (-(Scales.d₀' g * v / 2)) *
        Real.exp (-(Scales.d₀' g * v)) * Real.exp (-(Scales.d₀' g * v / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h1 := one_add_mul_exp_neg_le (v := v) hd hd1
    have h2 : Real.exp (-(Scales.d₀' g * v)) ≤ Real.exp (-(Scales.d₀' g * Scales.K g / 6)) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [e1]
    calc (1 + v) * (Real.exp (-(Scales.d₀' g * v / 2)) * Real.exp (-(Scales.d₀' g * v)) *
          Real.exp (-(Scales.d₀' g * v / 2)))
        = (1 + v) * Real.exp (-(Scales.d₀' g * v / 2)) * Real.exp (-(Scales.d₀' g * v)) *
            Real.exp (-(Scales.d₀' g * v / 2)) := by ring
      _ ≤ 2 / Scales.d₀' g * Real.exp (-(Scales.d₀' g * Scales.K g / 6)) *
            Real.exp (-(Scales.d₀' g * v / 2)) := by
        gcongr
  calc recvTerm g (Scales.d₀' g) p x j y i = p i ^ r g * Lfun u ^ 2 := hterm
    _ ≤ Real.exp 1 * p j ^ r g * (Real.exp (2 * Real.exp (Scales.d₀' g)) *
          ((1 + v) * Real.exp (-(2 * Scales.d₀' g * v))) * Lfun v ^ 2) :=
        mul_le_mul hr hL (sq_nonneg _) (by positivity)
    _ ≤ Real.exp 1 * p j ^ r g * (Real.exp 6 * (2 / Scales.d₀' g *
          Real.exp (-(Scales.d₀' g * Scales.K g / 6)) * Real.exp (-(Scales.d₀' g * v / 2))) *
          Lfun v ^ 2) := by
        gcongr
    _ = _ := by ring

/-- A sender far above the receiver, `p_i > 3p_j`, with (gain):
`p_i^r L(q_ij|y − x_i|)² ≤ e^{r s_ij} · 2e² e^{−2T_i/3} · (g⁻¹ + s_ij)/cw · p_j^r e_j`. -/
theorem RecvHyp.recvTerm_le_far (h : RecvHyp g cw p t x e) (hcw : 0 < cw) (hg : 0 < g)
    (hd1 : Scales.d₀' g ≤ 1 / 100) {i j : ι} {y : Plane} (hc : p j * dist y (x j) ≤ 1)
    (hij : p j < p i) (hs : Real.log 3 < sgap p i j) :
    recvTerm g (Scales.d₀' g) p x j y i ≤
      Real.exp (r g * sgap p i j) * (2 * Real.exp 2 * Real.exp (-(2 / 3 * (p i * dist y (x i))))) *
        ((g⁻¹ + sgap p i j) / cw) * (p j ^ r g * e j) := by
  have hj := h.p_pos j
  have h3 : 3 * p j < p i := mul_lt_of_lt_sgap hj hij (by norm_num) hs
  have hwit : Real.exp (4 * Scales.d₀' g) * p j < p i := by
    have h4 : 4 * Scales.d₀' g < Real.log 3 := by linarith [one_lt_log_three]
    exact mul_lt_of_lt_sgap hj hij (Real.exp_pos _) (by rw [Real.log_exp]; linarith)
  have hW := h.Lfun_sq_le hcw hg hwit
  obtain ⟨v, hv⟩ : ∃ v, v = vdist p x i j := ⟨_, rfl⟩
  rw [← hv] at hW
  have hv' : v = p j * dist (x i) (x j) := by rw [hv, vdist_of_lt x hij]
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = max (Real.exp (-(3 * Scales.d₀' g)) * p i)
      (Real.exp (Scales.d₀' g) * p j) * dist y (x i) := ⟨_, rfl⟩
  have hterm : recvTerm g (Scales.d₀' g) p x j y i = p i ^ r g * Lfun u ^ 2 := by
    rw [hu]; rfl
  have hw0 : 0 ≤ p j * dist y (x i) := by positivity
  have hu1 : 11 / 12 * (p i * dist y (x i)) ≤ u := by
    have h1 : 11 / 12 ≤ Real.exp (-(3 * Scales.d₀' g)) := by
      linarith [Real.add_one_le_exp (-(3 * Scales.d₀' g))]
    have h2 : 0 ≤ p i * dist y (x i) := mul_nonneg (h.p_pos i).le dist_nonneg
    calc 11 / 12 * (p i * dist y (x i)) ≤ Real.exp (-(3 * Scales.d₀' g)) * (p i * dist y (x i)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = Real.exp (-(3 * Scales.d₀' g)) * p i * dist y (x i) := by ring
      _ ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have htri : dist (x i) (x j) ≤ dist y (x i) + dist y (x j) := by
    calc dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
      _ = dist y (x i) + dist y (x j) := by rw [dist_comm (x i) y]
  have hvw : v ≤ p j * dist y (x i) + 1 := by
    have := mul_le_mul_of_nonneg_left htri hj.le
    rw [hv']; nlinarith
  have hwT : 3 * (p j * dist y (x i)) ≤ p i * dist y (x i) := by
    have := mul_le_mul_of_nonneg_right h3.le (dist_nonneg (x := y) (y := x i))
    linarith
  have hL := Lfun_sq_le_of_far hw0 hv0 hu1 hvw hwT
  calc recvTerm g (Scales.d₀' g) p x j y i = p i ^ r g * Lfun u ^ 2 := hterm
    _ = Real.exp (r g * sgap p i j) * p j ^ r g * Lfun u ^ 2 := by
        rw [rpow_eq_exp_sgap_mul hj hij]
    _ ≤ Real.exp (r g * sgap p i j) * p j ^ r g * (2 * Real.exp 2 *
          Real.exp (-(2 / 3 * (p i * dist y (x i)))) * ((g⁻¹ + sgap p i j) / cw * e j)) := by
        gcongr
        exact hL.trans (mul_le_mul_of_nonneg_left hW (by positivity))
    _ = _ := by ring

/-! ### The classes of senders -/

/-- The senders with `4d < s_ij ≤ log 3`: (gain), and packing of their centers at the scale
`K/(6p_j)` with the weight `e^{−dv_ij/2}`. -/
theorem RecvHyp.sum_recvTerm_le_comparable (h : RecvHyp g cw p t x e) (hcw : 0 < cw)
    (hg : 0 < g) (hg1 : g ≤ 1 / 4) (hd : 0 < Scales.d₀' g) (hd1 : Scales.d₀' g ≤ 1)
    (hK : 0 ≤ Scales.K g) (hdK : 6 ≤ Scales.d₀' g * Scales.K g) {j : ι} {y : Plane}
    (hc : p j * dist y (x j) ≤ 1) (S : Finset ι)
    (hS : ∀ i ∈ S, p j < p i ∧ 4 * Scales.d₀' g < sgap p i j ∧ sgap p i j ≤ Real.log 3) :
    ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i ≤
      Real.exp 1 * (2 * Real.exp 6 / Scales.d₀' g *
        Real.exp (-(Scales.d₀' g * Scales.K g / 6))) * (2 / g / cw) * (9 * packHalf) *
          (p j ^ r g * e j) := by
  have hj := h.p_pos j
  have hej := h.e_nonneg j
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = Real.exp 1 * (2 * Real.exp 6 / Scales.d₀' g *
      Real.exp (-(Scales.d₀' g * Scales.K g / 6))) * (2 / g / cw) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hpt : ∀ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i ≤
      Kc * (p j ^ r g * e j) * Real.exp (-(Scales.d₀' g * p j * dist (x j) (x i) / 2)) := by
    intro i hi
    obtain ⟨hij, hs4, hs3⟩ := hS i hi
    have hnear := h.recvTerm_le_near hg1 hd hd1 hK hc hij hs3
    have hwit : Real.exp (4 * Scales.d₀' g) * p j < p i :=
      mul_lt_of_lt_sgap hj hij (Real.exp_pos _) (by rw [Real.log_exp]; exact hs4)
    have hW := h.Lfun_sq_le hcw hg hwit
    have hW' : Lfun (vdist p x i j) ^ 2 ≤ 2 / g / cw * e j := by
      refine hW.trans (mul_le_mul_of_nonneg_right ?_ hej)
      refine div_le_div_of_nonneg_right ?_ hcw.le
      have h4 : 4 ≤ g⁻¹ := by rw [le_inv_comm₀ (by norm_num) hg]; linarith
      have := log_three_le_two
      have e2 : 2 / g = g⁻¹ + g⁻¹ := by ring
      rw [e2]; linarith
    have hv : vdist p x i j = p j * dist (x i) (x j) := vdist_of_lt x hij
    calc recvTerm g (Scales.d₀' g) p x j y i ≤ _ := hnear
      _ ≤ Real.exp 1 * p j ^ r g * (2 * Real.exp 6 / Scales.d₀' g *
            Real.exp (-(Scales.d₀' g * Scales.K g / 6)) *
            Real.exp (-(Scales.d₀' g * vdist p x i j / 2)) * (2 / g / cw * e j)) := by
          gcongr
      _ = Kc * (p j ^ r g * e j) * Real.exp (-(Scales.d₀' g * p j * dist (x j) (x i) / 2)) := by
          rw [hKc, hv, dist_comm (x i) (x j)]; ring_nf
  have hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' →
      Scales.d₀' g * Scales.K g / 6 / (Scales.d₀' g * p j) ≤ dist (x i) (x i') := by
    intro i hi i' hi' hne
    have h3 : p i ≤ 3 * p j := le_mul_of_sgap_le hj (hS i hi).1 (by norm_num) (hS i hi).2.2
    have h3' : p i' ≤ 3 * p j := le_mul_of_sgap_le hj (hS i' hi').1 (by norm_num) (hS i' hi').2.2
    have hs := h.sep_le hK hne h3 h3'
    calc Scales.d₀' g * Scales.K g / 6 / (Scales.d₀' g * p j) =
          Scales.K g / (2 * (3 * p j)) := by
          field_simp
          ring
      _ ≤ _ := hs
  have hpack := sum_exp_half_le_of_sep S x (x j) (lam := Scales.d₀' g * p j)
    (σ := Scales.d₀' g * Scales.K g / 6) (by positivity) (by linarith) hsep
  calc ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i
      ≤ ∑ i ∈ S, Kc * (p j ^ r g * e j) *
          Real.exp (-(Scales.d₀' g * p j * dist (x j) (x i) / 2)) := Finset.sum_le_sum hpt
    _ = Kc * (p j ^ r g * e j) *
          ∑ i ∈ S, Real.exp (-(Scales.d₀' g * p j * dist (x j) (x i) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ Kc * (p j ^ r g * e j) * (9 * packHalf) := by gcongr
    _ = _ := by rw [hKc]; ring

/-- The senders with `⌊s_ij⌋ = n` have `p_i ≤ e^{n+1} p_j`, so their centers are
`K/(2e^{n+1}p_j)`-separated, and `Σ e^{−c' e^n p_j|y − x_i|/2} ≤ 9 packHalf` for
`c'K/(2e) ≥ 1`. -/
theorem RecvHyp.sum_class_exp_le (h : RecvHyp g cw p t x e) (hK : 0 ≤ Scales.K g) {c' : ℝ}
    (hc' : 0 < c') (hσ : 1 ≤ c' * Scales.K g / (2 * Real.exp 1)) {j : ι} (y : Plane)
    (S : Finset ι) (hS : ∀ i ∈ S, p j < p i) (n : ℕ) :
    ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
      Real.exp (-(c' * Real.exp n * p j * dist y (x i) / 2)) ≤ 9 * packHalf := by
  have hj := h.p_pos j
  refine sum_exp_half_le_of_sep _ x y (lam := c' * Real.exp n * p j)
    (σ := c' * Scales.K g / (2 * Real.exp 1)) (by positivity) hσ ?_
  intro i hi i' hi' hne
  have hlt : ∀ k ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
      p k ≤ Real.exp n * Real.exp 1 * p j := by
    intro k hk
    obtain ⟨hkS, hkn⟩ := Finset.mem_filter.1 hk
    have h1 : sgap p k j ≤ n + 1 := by
      have := Nat.lt_floor_add_one (sgap p k j)
      rw [hkn] at this
      exact this.le
    rw [← Real.exp_add]
    exact le_mul_of_sgap_le hj (hS k hkS) (Real.exp_pos _) (by rw [Real.log_exp]; exact h1)
  have hs := h.sep_le hK hne (hlt i hi) (hlt i' hi')
  calc c' * Scales.K g / (2 * Real.exp 1) / (c' * Real.exp n * p j)
      = Scales.K g / (2 * (Real.exp n * Real.exp 1 * p j)) := by
        field_simp
    _ ≤ _ := hs

/-- The senders with `log 3 < s_ij ≤ (L₁ + 1)/g`: the far bound with (gain), `T_i ≥ K/4`,
`e^{r s_ij} ≤ e^{2(L₁ + 1)}`, and packing in at most `(L₁ + 1)/g + 1` classes `⌊s_ij⌋ = n`. -/
theorem RecvHyp.sum_recvTerm_le_moderate (h : RecvHyp g cw p t x e) (hcw : 0 < cw) (hg : 0 < g)
    (hd1 : Scales.d₀' g ≤ 1 / 100) (hK : 6 ≤ Scales.K g) {L₁ : ℝ} (hL₁ : 0 ≤ L₁) {j : ι}
    {y : Plane} (hc : p j * dist y (x j) ≤ 1)
    (hf : ∀ i, i ≠ j → Scales.K g / (2 * max (t i) (t j)) ≤ dist y (x i)) (S : Finset ι)
    (hS : ∀ i ∈ S, p j < p i ∧ Real.log 3 < sgap p i j ∧ sgap p i j ≤ (L₁ + 1) / g) :
    ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i ≤
      Real.exp (2 * (L₁ + 1)) * (2 * Real.exp 2 * Real.exp (-(Scales.K g / 24))) *
        ((L₁ + 2) / g / cw) * (((L₁ + 1) / g + 1) * (9 * packHalf)) * (p j ^ r g * e j) := by
  have hj := h.p_pos j
  have hej := h.e_nonneg j
  have hK0 : 0 ≤ Scales.K g := by linarith
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = Real.exp (2 * (L₁ + 1)) *
      (2 * Real.exp 2 * Real.exp (-(Scales.K g / 24))) * ((L₁ + 2) / g / cw) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hpt : ∀ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i ≤
      Kc * (p j ^ r g * e j) * Real.exp (-(p i * dist y (x i) / 2)) := by
    intro i hi
    obtain ⟨hij, hs3, hsL⟩ := hS i hi
    have hfar := h.recvTerm_le_far hcw hg hd1 hc hij hs3
    have hne : i ≠ j := fun hh => lt_irrefl (p j) (hh ▸ hij)
    have hT : Scales.K g / 4 ≤ p i * dist y (x i) := h.far_T hK0 hij (hf i hne)
    have h1 : Real.exp (r g * sgap p i j) ≤ Real.exp (2 * (L₁ + 1)) := by
      refine Real.exp_le_exp.2 ?_
      have : g * sgap p i j ≤ L₁ + 1 := by rw [le_div_iff₀ hg] at hsL; linarith
      simp only [LTFixedRank.Exps.r]
      linarith
    have h2 : Real.exp (-(2 / 3 * (p i * dist y (x i)))) ≤
        Real.exp (-(Scales.K g / 24)) * Real.exp (-(p i * dist y (x i) / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : (g⁻¹ + sgap p i j) / cw ≤ (L₁ + 2) / g / cw := by
      refine div_le_div_of_nonneg_right ?_ hcw.le
      calc g⁻¹ + sgap p i j ≤ 1 / g + (L₁ + 1) / g := by rw [inv_eq_one_div]; linarith
        _ = (L₁ + 2) / g := by ring
    calc recvTerm g (Scales.d₀' g) p x j y i ≤ _ := hfar
      _ ≤ Real.exp (2 * (L₁ + 1)) * (2 * Real.exp 2 * (Real.exp (-(Scales.K g / 24)) *
            Real.exp (-(p i * dist y (x i) / 2)))) * ((L₁ + 2) / g / cw) *
            (p j ^ r g * e j) := by
          gcongr
          exact div_nonneg (add_nonneg (inv_nonneg.2 hg.le) (sgap_nonneg p i j)) hcw.le
      _ = Kc * (p j ^ r g * e j) * Real.exp (-(p i * dist y (x i) / 2)) := by rw [hKc]; ring
  have hcl : ∀ i ∈ S, Real.exp (-(p i * dist y (x i) / 2)) ≤
      Real.exp (-(1 * Real.exp ⌊sgap p i j⌋₊ * p j * dist y (x i) / 2)) := by
    intro i hi
    have h1 := exp_mul_le_of_le_sgap hj (hS i hi).1 (Nat.floor_le (sgap_nonneg p i j))
    have h2 := mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := y) (y := x i))
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊(L₁ + 1) / g⌋₊ := ⟨_, rfl⟩
  have hmaps : ∀ i ∈ S, ⌊sgap p i j⌋₊ ∈ Finset.range (N + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (hN ▸ Nat.floor_mono (hS i hi).2.2))
  have hσ : 1 ≤ 1 * Scales.K g / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hsum : ∑ i ∈ S, Real.exp (-(p i * dist y (x i) / 2)) ≤
      ((N : ℝ) + 1) * (9 * packHalf) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ n ∈ Finset.range (N + 1), ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
          Real.exp (-(p i * dist y (x i) / 2))
        ≤ ∑ n ∈ Finset.range (N + 1), 9 * packHalf := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine (Finset.sum_le_sum fun i hi => ?_).trans
            (h.sum_class_exp_le hK0 one_pos hσ y S (fun i hi => (hS i hi).1) n)
          obtain ⟨hiS, hk⟩ := Finset.mem_filter.1 hi
          have := hcl i hiS
          rwa [hk] at this
      _ = ((N : ℝ) + 1) * (9 * packHalf) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hN' : (N : ℝ) + 1 ≤ (L₁ + 1) / g + 1 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (L₁ + 1) / g)
    rw [← hN] at this
    linarith
  have hP := packHalf_pos
  calc ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i
      ≤ ∑ i ∈ S, Kc * (p j ^ r g * e j) * Real.exp (-(p i * dist y (x i) / 2)) :=
        Finset.sum_le_sum hpt
    _ = Kc * (p j ^ r g * e j) * ∑ i ∈ S, Real.exp (-(p i * dist y (x i) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ Kc * (p j ^ r g * e j) * (((L₁ + 1) / g + 1) * (9 * packHalf)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right hN' (by positivity))
    _ = _ := by rw [hKc]; ring

/-- The senders with `s_ij > max(log 3, (L₁ + 1)/g)`: the far bound with (gain), `T_i ≥ K/4`
and `T_i ≥ s_ij/(2·10⁵)`, which absorbs `e^{r s_ij}(1 + s_ij)`; the classes `⌊s_ij⌋ = n` decay
like `e^{−n/(48·10⁵)}`. -/
theorem RecvHyp.sum_recvTerm_le_large (h : RecvHyp g cw p t x e) (hcw : 0 < cw) (hg : 0 < g)
    (hg1 : g ≤ 1 / (5 * 10 ^ 6)) (hd1 : Scales.d₀' g ≤ 1 / 100) (hK : 16 ≤ Scales.K g)
    {C₁ : ℝ} (hC₁ : 0 < C₁) {j : ι} {y : Plane} (hc : p j * dist y (x j) ≤ 1)
    (hf : ∀ i, i ≠ j → Scales.K g / (2 * max (t i) (t j)) ≤ dist y (x i))
    (hpr : ∀ i, profile g (t i) (x i) y ^ g ≤ C₁ * p j ^ r g) (S : Finset ι)
    (hS : ∀ i ∈ S, p j < p i ∧ Real.log 3 < sgap p i j ∧
      (max (1 + Real.log C₁) 0 + 1) / g < sgap p i j) :
    ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i ≤
      2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (48 * 10 ^ 5 / g / cw) * (9 * packHalf) *
        (1 + 48 * 10 ^ 5) * (p j ^ r g * e j) := by
  have hj := h.p_pos j
  have hej := h.e_nonneg j
  have hP := packHalf_pos
  have hK0 : 0 ≤ Scales.K g := by linarith
  have hg1' : g ≤ 1 := hg1.trans (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(1 / (48 * 10 ^ 5))) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) *
      (48 * 10 ^ 5 / g / cw) * (9 * packHalf) * (p j ^ r g * e j) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hσ : 1 ≤ 2 / 3 * Scales.K g / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hlev : ∀ n : ℕ, ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
      recvTerm g (Scales.d₀' g) p x j y i ≤ M * q ^ n := by
    intro n
    have hpt : ∀ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
        recvTerm g (Scales.d₀' g) p x j y i ≤
          2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (48 * 10 ^ 5 / g / cw) *
            (p j ^ r g * e j) * q ^ n *
            Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)) := by
      intro i hi
      obtain ⟨hiS, hk⟩ := Finset.mem_filter.1 hi
      obtain ⟨hij, hs3, hsL⟩ := hS i hiS
      have hfar := h.recvTerm_le_far hcw hg hd1 hc hij hs3
      have hne : i ≠ j := fun hh => lt_irrefl (p j) (hh ▸ hij)
      have hs0 := sgap_nonneg p i j
      have hsn : (n : ℝ) ≤ sgap p i j := by
        have := Nat.floor_le hs0
        rwa [hk] at this
      have hT1 : Scales.K g / 4 ≤ p i * dist y (x i) := h.far_T hK0 hij (hf i hne)
      have hT2 : sgap p i j / (2 * 10 ^ 5) ≤ p i * dist y (x i) :=
        h.large_T hg hg1' hC₁ hij (hpr i) hsL
      have hT3 : Real.exp n * p j * dist y (x i) ≤ p i * dist y (x i) :=
        mul_le_mul_of_nonneg_right (exp_mul_le_of_le_sgap hj hij hsn) dist_nonneg
      have f1 : Real.exp (-(2 / 3 * (p i * dist y (x i)))) ≤
          Real.exp (-(Scales.K g / 24)) * Real.exp (-(sgap p i j / (12 * 10 ^ 5))) *
            Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have f2 : (g⁻¹ + sgap p i j) / cw ≤ (1 + sgap p i j) / g / cw := by
        refine div_le_div_of_nonneg_right ?_ hcw.le
        have h1 : 1 ≤ g⁻¹ := by rw [one_le_inv₀ hg]; exact hg1'
        have h2 : sgap p i j ≤ sgap p i j * g⁻¹ := by nlinarith
        rw [div_eq_mul_inv]
        linarith
      have f3 : Real.exp (r g * sgap p i j) * Real.exp (-(sgap p i j / (12 * 10 ^ 5))) *
          (1 + sgap p i j) ≤ 48 * 10 ^ 5 * q ^ n := by
        have e1 : Real.exp (r g * sgap p i j) * Real.exp (-(sgap p i j / (12 * 10 ^ 5))) ≤
            Real.exp (-(1 / (24 * 10 ^ 5) * sgap p i j / 2)) *
              Real.exp (-(1 / (48 * 10 ^ 5) * sgap p i j)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_nonneg (sub_nonneg.2 hg1) hs0
          simp only [LTFixedRank.Exps.r]
          nlinarith
        have e2 := one_add_mul_exp_neg_le (d := 1 / (24 * 10 ^ 5)) (v := sgap p i j)
          (by norm_num) (by norm_num)
        have e3 : Real.exp (-(1 / (48 * 10 ^ 5) * sgap p i j)) ≤ q ^ n := by
          rw [hq, ← Real.exp_nat_mul]
          exact Real.exp_le_exp.2 (by linarith)
        calc Real.exp (r g * sgap p i j) * Real.exp (-(sgap p i j / (12 * 10 ^ 5))) *
              (1 + sgap p i j)
            ≤ Real.exp (-(1 / (24 * 10 ^ 5) * sgap p i j / 2)) *
                Real.exp (-(1 / (48 * 10 ^ 5) * sgap p i j)) * (1 + sgap p i j) :=
              mul_le_mul_of_nonneg_right e1 (by linarith)
          _ = (1 + sgap p i j) * Real.exp (-(1 / (24 * 10 ^ 5) * sgap p i j / 2)) *
                Real.exp (-(1 / (48 * 10 ^ 5) * sgap p i j)) := by ring
          _ ≤ 2 / (1 / (24 * 10 ^ 5)) * q ^ n := mul_le_mul e2 e3 (by positivity) (by norm_num)
          _ = 48 * 10 ^ 5 * q ^ n := by norm_num
      calc recvTerm g (Scales.d₀' g) p x j y i ≤ _ := hfar
        _ ≤ Real.exp (r g * sgap p i j) * (2 * Real.exp 2 * (Real.exp (-(Scales.K g / 24)) *
              Real.exp (-(sgap p i j / (12 * 10 ^ 5))) *
              Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)))) *
              ((1 + sgap p i j) / g / cw) * (p j ^ r g * e j) := by
            gcongr
        _ = 2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (1 / g / cw) * (p j ^ r g * e j) *
              (Real.exp (r g * sgap p i j) * Real.exp (-(sgap p i j / (12 * 10 ^ 5))) *
                (1 + sgap p i j)) *
              Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)) := by ring
        _ ≤ 2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (1 / g / cw) * (p j ^ r g * e j) *
              (48 * 10 ^ 5 * q ^ n) *
              Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)) := by gcongr
        _ = _ := by ring
    calc ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n), recvTerm g (Scales.d₀' g) p x j y i
        ≤ ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
            2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (48 * 10 ^ 5 / g / cw) *
              (p j ^ r g * e j) * q ^ n *
              Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)) :=
          Finset.sum_le_sum hpt
      _ = 2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (48 * 10 ^ 5 / g / cw) *
            (p j ^ r g * e j) * q ^ n *
            ∑ i ∈ S.filter (fun i => ⌊sgap p i j⌋₊ = n),
              Real.exp (-(2 / 3 * Real.exp n * p j * dist y (x i) / 2)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp 2 * Real.exp (-(Scales.K g / 24)) * (48 * 10 ^ 5 / g / cw) *
            (p j ^ r g * e j) * q ^ n * (9 * packHalf) := by
          gcongr
          exact h.sum_class_exp_le hK0 (by norm_num) hσ y S (fun i hi => (hS i hi).1) n
      _ = M * q ^ n := by rw [hM]; ring
  have hq' : 1 / (1 - q) ≤ 1 + 48 * 10 ^ 5 := by
    have h1 : q * (1 + 1 / (48 * 10 ^ 5)) ≤ 1 := by
      rw [hq]
      have := Real.add_one_le_exp (1 / (48 * 10 ^ 5) : ℝ)
      calc Real.exp (-(1 / (48 * 10 ^ 5))) * (1 + 1 / (48 * 10 ^ 5))
          ≤ Real.exp (-(1 / (48 * 10 ^ 5))) * Real.exp (1 / (48 * 10 ^ 5)) := by
            gcongr
            linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i ≤ M / (1 - q) :=
        sum_le_of_level_sum S (fun i => ⌊sgap p i j⌋₊)
          (fun i => recvTerm g (Scales.d₀' g) p x j y i) hq0 hq1 hM0 hlev
    _ = M * (1 / (1 - q)) := by ring
    _ ≤ M * (1 + 48 * 10 ^ 5) := by gcongr
    _ = _ := by rw [hM]; ring

end Sites

/-! ### The numerical conditions -/

/-- The constant absorbed by `e^{−dK/40}` at a moderate point of a core. -/
def coreConst (cw L₁ : ℝ) : ℝ :=
  10 ^ 16 * Real.exp (2 * L₁ + 7) * (L₁ + 2) ^ 2 * (1 + packHalf / cw)

theorem coreConst_pos {cw L₁ : ℝ} (hcw : 0 < cw) (hL₁ : 0 ≤ L₁) : 0 < coreConst cw L₁ := by
  have := packHalf_pos
  unfold coreConst
  positivity

theorem le_coreConst {cw L₁ c m k X : ℝ} (hc : c ≤ 10 ^ 16)
    (hm : m ≤ 2 * L₁ + 7) (hk0 : 0 ≤ k) (hk : k ≤ (L₁ + 2) ^ 2) (hX0 : 0 ≤ X)
    (hX : X ≤ 1 + packHalf / cw) : c * Real.exp m * k * X ≤ coreConst cw L₁ := by
  unfold coreConst
  have h1 : Real.exp m ≤ Real.exp (2 * L₁ + 7) := Real.exp_le_exp.2 hm
  gcongr

/-- The conditions on `g` at a moderate point of a core, with `L₁ = max(log(eC₁), 0)`. -/
structure CoreNum (g cw L₁ : ℝ) : Prop where
  g_pos : 0 < g
  g_le : g ≤ 1 / (5 * 10 ^ 6)
  g_le_d : g ≤ Scales.d₀' g
  d_le : Scales.d₀' g ≤ 1 / 100
  K_ge : 16 ≤ Scales.K g
  dK_ge : 6 ≤ Scales.d₀' g * Scales.K g
  small : coreConst cw L₁ * Real.exp (-(Scales.d₀' g * Scales.K g / 40)) ≤ g ^ 2

theorem eventually_coreNum {cw L₁ : ℝ} (hcw : 0 < cw) (hL₁ : 0 ≤ L₁) :
    ∀ᶠ g in 𝓝[>] 0, CoreNum g cw L₁ := by
  have hC := coreConst_pos hcw hL₁
  have hd0 : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      g ∈ Ioo 0 (min (1 / (5 * 10 ^ 6)) (1 / coreConst cw L₁)) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) (by positivity))
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (30 / 1000 : ℝ) ≤ 1 / 100 :=
    hd0.eventually (eventually_le_nhds (by norm_num))
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 16 ≤ Scales.K g := Scales.tendsto_K.eventually_ge_atTop 16
  have h4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 6 ≤ g ^ (-(9 / 1000 : ℝ)) :=
    (Scales.tendsto_rpow_neg_atTop (by norm_num)).eventually_ge_atTop 6
  have h5 := Squares.eventually_exp_neg_rpow_le (t := 1 / 40) (p := 9 / 1000) (q := 0) 0 3
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h1, h2, h3, h4, h5] with g hg hd hK hdK hexp
  obtain ⟨hg0, hg1⟩ := hg
  have hg5 : g ≤ 1 / (5 * 10 ^ 6) := hg1.le.trans (min_le_left _ _)
  have hgC : g * coreConst cw L₁ ≤ 1 := by
    have := hg1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  have edK : Scales.d₀' g * Scales.K g = g ^ (-(9 / 1000 : ℝ)) := by
    rw [Scales.d₀', Scales.K, ← Real.rpow_add hg0]
    norm_num
  have hgd : g ≤ Scales.d₀' g := by
    calc g = g ^ (1 : ℝ) := (Real.rpow_one g).symm
      _ ≤ g ^ (30 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hg0 (by linarith) (by norm_num)
  refine ⟨hg0, hg5, hgd, hd, hK, by rw [edK]; exact hdK, ?_⟩
  rw [edK]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hexp
  have h7 : Real.exp (-(g ^ (-(9 / 1000 : ℝ)) / 40)) ≤ g ^ 3 := by
    calc Real.exp (-(g ^ (-(9 / 1000 : ℝ)) / 40)) =
          Real.exp (-(1 / 40 * g ^ (-(9 / 1000 : ℝ)))) := by ring_nf
      _ ≤ g ^ 3 := hexp
  calc coreConst cw L₁ * Real.exp (-(g ^ (-(9 / 1000 : ℝ)) / 40))
      ≤ coreConst cw L₁ * g ^ 3 := by gcongr
    _ = g * coreConst cw L₁ * g ^ 2 := by ring
    _ ≤ 1 * g ^ 2 := by gcongr
    _ = g ^ 2 := one_mul _

/-! ### The absorption of the constants -/

theorem absorb_core {C₀ Ct y G a : ℝ} (hC₀ : 0 ≤ C₀) (hCt : 3 * C₀ ≤ Ct) (hy : 0 ≤ y)
    (ha : 1 / 40 + 1 / 100 ≤ a) (hs : Ct * Real.exp (-(y / 40)) ≤ G) :
    C₀ * Real.exp (-(a * y)) ≤ G * Real.exp (-(y / 100)) / 3 := by
  have h1 : Real.exp (-(a * y)) ≤ Real.exp (-(y / 40)) * Real.exp (-(y / 100)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  calc C₀ * Real.exp (-(a * y)) ≤ C₀ * (Real.exp (-(y / 40)) * Real.exp (-(y / 100))) := by
        gcongr
    _ = 3 * C₀ * Real.exp (-(y / 40)) * Real.exp (-(y / 100)) / 3 := by ring
    _ ≤ Ct * Real.exp (-(y / 40)) * Real.exp (-(y / 100)) / 3 := by gcongr
    _ ≤ G * Real.exp (-(y / 100)) / 3 := by gcongr

theorem absorb_close {g d y Ct : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hgd : g ≤ d) (hy : 0 ≤ y)
    (hCt : 3 * (2 * Real.exp 7) ≤ Ct) (hs : Ct * Real.exp (-(y / 40)) ≤ g ^ 2) :
    Real.exp 1 * (2 * Real.exp 6 / d * Real.exp (-(y / 6)) * Real.exp (-(y / 12))) ≤
      Real.exp (-(y / 100)) := by
  have hd : 0 < d := hg.trans_le hgd
  have hab := absorb_core (a := 1 / 4) (by positivity) hCt hy (by norm_num) hs
  have e1 : Real.exp 1 * (2 * Real.exp 6 / d * Real.exp (-(y / 6)) * Real.exp (-(y / 12))) =
      2 * Real.exp 7 * Real.exp (-(1 / 4 * y)) / d := by
    have h7 : Real.exp 7 = Real.exp 1 * Real.exp 6 := by rw [← Real.exp_add]; norm_num
    have hy4 : Real.exp (-(1 / 4 * y)) = Real.exp (-(y / 6)) * Real.exp (-(y / 12)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h7, hy4]
    simp only [div_eq_mul_inv]
    ring
  rw [e1, div_le_iff₀ hd]
  have hg2 : g ^ 2 ≤ d := by nlinarith
  have hE := Real.exp_pos (-(y / 100))
  calc 2 * Real.exp 7 * Real.exp (-(1 / 4 * y)) ≤ g ^ 2 * Real.exp (-(y / 100)) / 3 := hab
    _ ≤ d * Real.exp (-(y / 100)) / 3 := by gcongr
    _ ≤ Real.exp (-(y / 100)) * d := by nlinarith

theorem absorb_comparable {g d y Ct cw : ℝ} (hg : 0 < g) (hgd : g ≤ d) (hy : 0 ≤ y)
    (hcw : 0 < cw) (hCt : 3 * (36 * Real.exp 7 * (packHalf / cw)) ≤ Ct)
    (hs : Ct * Real.exp (-(y / 40)) ≤ g ^ 2) :
    Real.exp 1 * (2 * Real.exp 6 / d * Real.exp (-(y / 6))) * (2 / g / cw) * (9 * packHalf) ≤
      Real.exp (-(y / 100)) / 3 := by
  have hd : 0 < d := hg.trans_le hgd
  have hP := packHalf_pos
  have hab := absorb_core (a := 1 / 6) (by positivity) hCt hy (by norm_num) hs
  have e1 : Real.exp 1 * (2 * Real.exp 6 / d * Real.exp (-(y / 6))) * (2 / g / cw) *
      (9 * packHalf) =
        36 * Real.exp 7 * (packHalf / cw) * Real.exp (-(1 / 6 * y)) / (d * g) := by
    have h7 : Real.exp 7 = Real.exp 1 * Real.exp 6 := by rw [← Real.exp_add]; norm_num
    rw [h7, show -(1 / 6 * y) = -(y / 6) by ring]
    simp only [div_eq_mul_inv]
    ring
  rw [e1, div_le_iff₀ (by positivity)]
  have hg2 : g ^ 2 ≤ d * g := by nlinarith
  have hE := Real.exp_pos (-(y / 100))
  calc 36 * Real.exp 7 * (packHalf / cw) * Real.exp (-(1 / 6 * y)) ≤
        g ^ 2 * Real.exp (-(y / 100)) / 3 := hab
    _ ≤ d * g * Real.exp (-(y / 100)) / 3 := by gcongr
    _ = Real.exp (-(y / 100)) / 3 * (d * g) := by ring

theorem absorb_moderate {g K y Ct cw L₁ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hy : 0 ≤ y)
    (hyK : y ≤ K) (hcw : 0 < cw) (hL₁ : 0 ≤ L₁)
    (hCt : 3 * (18 * Real.exp (2 * L₁ + 4) * (L₁ + 2) ^ 2 * (packHalf / cw)) ≤ Ct)
    (hs : Ct * Real.exp (-(y / 40)) ≤ g ^ 2) :
    Real.exp (2 * (L₁ + 1)) * (2 * Real.exp 2 * Real.exp (-(K / 24))) * ((L₁ + 2) / g / cw) *
      (((L₁ + 1) / g + 1) * (9 * packHalf)) ≤ Real.exp (-(y / 100)) / 3 := by
  have hP := packHalf_pos
  have hab := absorb_core (a := 1 / 24) (by positivity) hCt hy (by norm_num) hs
  have hK : Real.exp (-(K / 24)) ≤ Real.exp (-(1 / 24 * y)) := Real.exp_le_exp.2 (by linarith)
  have hN : (L₁ + 1) / g + 1 ≤ (L₁ + 2) / g := by
    rw [div_add_one hg.ne', div_le_div_iff_of_pos_right hg]; linarith
  have e1 : Real.exp (2 * (L₁ + 1)) * (2 * Real.exp 2 * Real.exp (-(1 / 24 * y))) *
      ((L₁ + 2) / g / cw) * ((L₁ + 2) / g * (9 * packHalf)) =
        18 * Real.exp (2 * L₁ + 4) * (L₁ + 2) ^ 2 * (packHalf / cw) *
          Real.exp (-(1 / 24 * y)) / g ^ 2 := by
    have h4 : Real.exp (2 * L₁ + 4) = Real.exp (2 * (L₁ + 1)) * Real.exp 2 := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    simp only [div_eq_mul_inv]
    ring
  calc Real.exp (2 * (L₁ + 1)) * (2 * Real.exp 2 * Real.exp (-(K / 24))) * ((L₁ + 2) / g / cw) *
        (((L₁ + 1) / g + 1) * (9 * packHalf))
      ≤ Real.exp (2 * (L₁ + 1)) * (2 * Real.exp 2 * Real.exp (-(1 / 24 * y))) *
          ((L₁ + 2) / g / cw) * ((L₁ + 2) / g * (9 * packHalf)) := by gcongr
    _ = 18 * Real.exp (2 * L₁ + 4) * (L₁ + 2) ^ 2 * (packHalf / cw) *
          Real.exp (-(1 / 24 * y)) / g ^ 2 := e1
    _ ≤ (g ^ 2 * Real.exp (-(y / 100)) / 3) / g ^ 2 := by gcongr
    _ = Real.exp (-(y / 100)) / 3 := by field_simp

theorem absorb_large {g K y Ct cw : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hy : 0 ≤ y) (hyK : y ≤ K)
    (hcw : 0 < cw)
    (hCt : 3 * (864 * 10 ^ 5 * (1 + 48 * 10 ^ 5) * Real.exp 2 * (packHalf / cw)) ≤ Ct)
    (hs : Ct * Real.exp (-(y / 40)) ≤ g ^ 2) :
    2 * Real.exp 2 * Real.exp (-(K / 24)) * (48 * 10 ^ 5 / g / cw) * (9 * packHalf) *
      (1 + 48 * 10 ^ 5) ≤ Real.exp (-(y / 100)) / 3 := by
  have hP := packHalf_pos
  have hab := absorb_core (a := 1 / 24) (by positivity) hCt hy (by norm_num) hs
  have hK : Real.exp (-(K / 24)) ≤ Real.exp (-(1 / 24 * y)) := Real.exp_le_exp.2 (by linarith)
  have hg2 : g ^ 2 ≤ g := by nlinarith
  calc 2 * Real.exp 2 * Real.exp (-(K / 24)) * (48 * 10 ^ 5 / g / cw) * (9 * packHalf) *
        (1 + 48 * 10 ^ 5)
      ≤ 2 * Real.exp 2 * Real.exp (-(1 / 24 * y)) * (48 * 10 ^ 5 / g / cw) * (9 * packHalf) *
          (1 + 48 * 10 ^ 5) := by gcongr
    _ = 864 * 10 ^ 5 * (1 + 48 * 10 ^ 5) * Real.exp 2 * (packHalf / cw) *
          Real.exp (-(1 / 24 * y)) / g := by
        simp only [div_eq_mul_inv]
        ring
    _ ≤ (g ^ 2 * Real.exp (-(y / 100)) / 3) / g := by gcongr
    _ ≤ (g * Real.exp (-(y / 100)) / 3) / g := by gcongr
    _ = Real.exp (-(y / 100)) / 3 := by field_simp

/-! ### The bound at a fixed `g` -/

section Assembly

variable {ι : Type*} [Fintype ι] {g cw : ℝ} {p t : ι → ℝ} {x : ι → Plane} {e : ι → ℝ}

/-- **The receiving weight at a moderate point of a core** at a fixed `g` satisfying
`CoreNum`: `Γ_j(y) ≤ e^{−dK/100} (p_j^r e_j + Σ_{p_i > p_j, s_ij ≤ 4d} p_j^r L(v_ij)²)`. -/
theorem recvWeight_core_le_of_coreNum (hcw : 0 < cw) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hn : CoreNum g cw (max (1 + Real.log C₁) 0)) (h : RecvHyp g cw p t x e) {j : ι}
    {y : Plane} (hc : t j * dist y (x j) ≤ 1 / Scales.K g)
    (hf : ∀ i, i ≠ j → Scales.K g / (2 * max (t i) (t j)) ≤ dist y (x i))
    (hpr : ∀ i, profile g (t i) (x i) y ^ g ≤ C₁ * p j ^ r g) :
    recvWeight g (Scales.d₀' g) p x j y ≤
      Real.exp (-(Scales.d₀' g * Scales.K g / 100)) * recvShare g (Scales.d₀' g) p x e j := by
  obtain ⟨L₁, hL₁def⟩ : ∃ L₁, L₁ = max (1 + Real.log C₁) 0 := ⟨_, rfl⟩
  rw [← hL₁def] at hn
  have hL₁ : 0 ≤ L₁ := hL₁def ▸ le_max_right _ _
  have hg := hn.g_pos
  have hg1 : g ≤ 1 := hn.g_le.trans (by norm_num)
  have hd : 0 < Scales.d₀' g := hg.trans_le hn.g_le_d
  have hK := hn.K_ge
  have hy : 0 ≤ Scales.d₀' g * Scales.K g := by linarith [hn.dK_ge]
  have hyK : Scales.d₀' g * Scales.K g ≤ Scales.K g := by
    nlinarith [hn.d_le, mul_nonneg (by linarith : (0 : ℝ) ≤ Scales.K g)
      (by linarith [hn.d_le] : (0 : ℝ) ≤ 1 - Scales.d₀' g)]
  have hP := packHalf_pos
  have hj := h.p_pos j
  have hej := h.e_nonneg j
  have hc' := h.core_radius (by linarith) hc
  have hX : 0 ≤ packHalf / cw := by positivity
  have hCt1 : 3 * (2 * Real.exp 7) ≤ coreConst cw L₁ :=
    le_trans (le_of_eq (by ring)) (le_coreConst (c := 6) (m := 7) (k := 1) (X := 1)
      (by norm_num) (by linarith) (by norm_num) (by nlinarith) (by norm_num) (by linarith))
  have hCt2 : 3 * (36 * Real.exp 7 * (packHalf / cw)) ≤ coreConst cw L₁ :=
    le_trans (le_of_eq (by ring)) (le_coreConst (c := 108) (m := 7) (k := 1)
      (X := packHalf / cw) (by norm_num) (by linarith) (by norm_num) (by nlinarith) hX
      (by linarith))
  have hCt3 : 3 * (18 * Real.exp (2 * L₁ + 4) * (L₁ + 2) ^ 2 * (packHalf / cw)) ≤
      coreConst cw L₁ :=
    le_trans (le_of_eq (by ring)) (le_coreConst (c := 54) (m := 2 * L₁ + 4) (k := (L₁ + 2) ^ 2)
      (X := packHalf / cw) (by norm_num) (by linarith) (by positivity) le_rfl hX (by linarith))
  have hCt4 : 3 * (864 * 10 ^ 5 * (1 + 48 * 10 ^ 5) * Real.exp 2 * (packHalf / cw)) ≤
      coreConst cw L₁ :=
    le_trans (le_of_eq (by ring)) (le_coreConst (c := 3 * (864 * 10 ^ 5 * (1 + 48 * 10 ^ 5)))
      (m := 2) (k := 1) (X := packHalf / cw) (by norm_num) (by linarith) (by norm_num)
      (by nlinarith) hX (by linarith))
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = Finset.univ.filter (fun i => p j < p i) := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ S ↔ p j < p i := by intro i; rw [hS]; simp
  have hW : recvWeight g (Scales.d₀' g) p x j y =
      ∑ i ∈ S, recvTerm g (Scales.d₀' g) p x j y i := by
    rw [hS]; rfl
  have hR : recvShare g (Scales.d₀' g) p x e j = p j ^ r g * e j +
      ∑ i ∈ S.filter (fun i => sgap p i j ≤ 4 * Scales.d₀' g),
        p j ^ r g * Lfun (vdist p x i j) ^ 2 := by
    rw [recvShare, hS, Finset.filter_filter]
  rw [hW, hR, ← Finset.sum_filter_add_sum_filter_not S (fun i => sgap p i j ≤ 4 * Scales.d₀' g)]
  obtain ⟨T1, hT1⟩ : ∃ T1 : Finset ι,
      T1 = S.filter (fun i => ¬ sgap p i j ≤ 4 * Scales.d₀' g) := ⟨_, rfl⟩
  rw [← hT1, ← Finset.sum_filter_add_sum_filter_not T1 (fun i => sgap p i j ≤ Real.log 3)]
  obtain ⟨T2, hT2⟩ : ∃ T2 : Finset ι, T2 = T1.filter (fun i => ¬ sgap p i j ≤ Real.log 3) :=
    ⟨_, rfl⟩
  rw [← hT2, ← Finset.sum_filter_add_sum_filter_not T2 (fun i => sgap p i j ≤ (L₁ + 1) / g)]
  have hmem1 : ∀ i ∈ T1, p j < p i ∧ 4 * Scales.d₀' g < sgap p i j := by
    intro i hi
    rw [hT1, Finset.mem_filter] at hi
    exact ⟨(hmem i).1 hi.1, not_le.1 hi.2⟩
  have hmem2 : ∀ i ∈ T2, p j < p i ∧ Real.log 3 < sgap p i j := by
    intro i hi
    rw [hT2, Finset.mem_filter] at hi
    exact ⟨(hmem1 i hi.1).1, not_le.1 hi.2⟩
  have h1 : ∑ i ∈ S.filter (fun i => sgap p i j ≤ 4 * Scales.d₀' g),
      recvTerm g (Scales.d₀' g) p x j y i ≤
        Real.exp (-(Scales.d₀' g * Scales.K g / 100)) *
          ∑ i ∈ S.filter (fun i => sgap p i j ≤ 4 * Scales.d₀' g),
            p j ^ r g * Lfun (vdist p x i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have hij := (hmem i).1 hi.1
    have hs3 : sgap p i j ≤ Real.log 3 := by
      have := one_lt_log_three
      have := hn.d_le
      linarith [hi.2]
    have hnear := h.recvTerm_le_near (by linarith [hn.g_le]) hd (by linarith [hn.d_le])
      (by linarith) hc' hij hs3
    have hvK := h.K_div_six_le_vdist (by linarith) hij hs3
    have hE : Real.exp (-(Scales.d₀' g * vdist p x i j / 2)) ≤
        Real.exp (-(Scales.d₀' g * Scales.K g / 12)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hvK hd.le])
    have habs := absorb_close hg hg1 hn.g_le_d hy hCt1 hn.small
    calc recvTerm g (Scales.d₀' g) p x j y i ≤ _ := hnear
      _ ≤ Real.exp 1 * p j ^ r g * (2 * Real.exp 6 / Scales.d₀' g *
            Real.exp (-(Scales.d₀' g * Scales.K g / 6)) *
            Real.exp (-(Scales.d₀' g * Scales.K g / 12)) * Lfun (vdist p x i j) ^ 2) := by
          gcongr
      _ = Real.exp 1 * (2 * Real.exp 6 / Scales.d₀' g *
            Real.exp (-(Scales.d₀' g * Scales.K g / 6)) *
            Real.exp (-(Scales.d₀' g * Scales.K g / 12))) *
            (p j ^ r g * Lfun (vdist p x i j) ^ 2) := by ring
      _ ≤ Real.exp (-(Scales.d₀' g * Scales.K g / 100)) *
            (p j ^ r g * Lfun (vdist p x i j) ^ 2) := by gcongr
  have h2 : ∑ i ∈ T1.filter (fun i => sgap p i j ≤ Real.log 3),
      recvTerm g (Scales.d₀' g) p x j y i ≤
        Real.exp (-(Scales.d₀' g * Scales.K g / 100)) / 3 * (p j ^ r g * e j) := by
    refine (h.sum_recvTerm_le_comparable hcw hg (by linarith [hn.g_le]) hd
      (by linarith [hn.d_le]) (by linarith) hn.dK_ge hc' _ ?_).trans ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨(hmem1 i hi.1).1, (hmem1 i hi.1).2, hi.2⟩
    · exact mul_le_mul_of_nonneg_right
        (absorb_comparable hg hn.g_le_d hy hcw hCt2 hn.small) (by positivity)
  have h3 : ∑ i ∈ T2.filter (fun i => sgap p i j ≤ (L₁ + 1) / g),
      recvTerm g (Scales.d₀' g) p x j y i ≤
        Real.exp (-(Scales.d₀' g * Scales.K g / 100)) / 3 * (p j ^ r g * e j) := by
    refine (h.sum_recvTerm_le_moderate hcw hg hn.d_le (by linarith) hL₁ hc' hf _ ?_).trans ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨(hmem2 i hi.1).1, (hmem2 i hi.1).2, hi.2⟩
    · exact mul_le_mul_of_nonneg_right
        (absorb_moderate hg hg1 hy hyK hcw hL₁ hCt3 hn.small) (by positivity)
  have h4 : ∑ i ∈ T2.filter (fun i => ¬ sgap p i j ≤ (L₁ + 1) / g),
      recvTerm g (Scales.d₀' g) p x j y i ≤
        Real.exp (-(Scales.d₀' g * Scales.K g / 100)) / 3 * (p j ^ r g * e j) := by
    refine (h.sum_recvTerm_le_large hcw hg hn.g_le hn.d_le hK hC₁ hc' hf hpr _ ?_).trans ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(hmem2 i hi.1).1, (hmem2 i hi.1).2, ?_⟩
      rw [← hL₁def]
      exact not_le.1 hi.2
    · exact mul_le_mul_of_nonneg_right
        (absorb_large hg hg1 hy hyK hcw hCt4 hn.small) (by positivity)
  have hpe : 0 ≤ p j ^ r g * e j := by positivity
  linarith

end Assembly

end OffsumPC

end LTSmallExp.Comparison
