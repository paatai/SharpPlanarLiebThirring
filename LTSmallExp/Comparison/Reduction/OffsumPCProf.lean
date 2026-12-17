import LTSmallExp.Comparison.Reduction.OffsumPCDefs
import LTSmallExp.Comparison.Reduction.Residual.Sites
import LTSmallExp.Comparison.TraceExp.AssemblyCoreBand

/-!
# Section 10: (offsum), the slow receivers of a configuration: the receiving weight by (prof)

(paper, lines 1419–1425, 1737–1775.) At a point `y` of the core of the receiver `j` every sender
`i` (`p_i > p_j`) has `p_i|y − x_i| ≥ K/3`: by the separation of the cores from the centers if
`t_j ≤ t_i`, and by the separation of the centers and the radius `e^{−β/g}/t_j` of the core if
`t_i < t_j`. With `q_ij ≥ e^{−3d}p_i ≥ p_i/2` and `L(v)² ≤ e^{−2v}`, (prof) with `a = 1` and
`B = K/3` gives `Γ_j(y) ≤ C g⁻¹ e^{−K/12} V(y)^g`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumPC

theorem Lfun_sq_le_exp_neg {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 ≤ Real.exp (-(2 * v)) := by
  have h1 : Lfun v ≤ Real.exp (-v) := by
    unfold Lfun
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))
  calc Lfun v ^ 2 ≤ Real.exp (-v) ^ 2 := pow_le_pow_left₀ (Lfun_nonneg v) h1 2
    _ = Real.exp (-(2 * v)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring

end OffsumPC

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

omit [Fintype ι] in
/-- A pole within `e^{±1/10}` of the nominal momentum is at least `9/10` of it. -/
theorem nine_tenths_t_le_pl (hb : cfg.Basic g) (hp : ∀ i, 0 < cfg.pl g i)
    (hpc : ∀ i, |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10) (i : ι) :
    9 / 10 * cfg.t i ≤ cfg.pl g i := by
  have ht := hb.t_pos i
  have hpos : 0 < cfg.pl g i / cfg.t i := div_pos (hp i) ht
  have h1 : -(1 / 10 : ℝ) ≤ Real.log (cfg.pl g i / cfg.t i) := (abs_le.1 (hpc i)).1
  have h2 : Real.exp (-(1 / 10)) ≤ cfg.pl g i / cfg.t i := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 h1
  have h3 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  rw [le_div_iff₀ ht] at h2
  calc 9 / 10 * cfg.t i ≤ Real.exp (-(1 / 10)) * cfg.t i := mul_le_mul_of_nonneg_right h3 ht.le
    _ ≤ cfg.pl g i := h2

/-- The senders of a core point are far: if `y` is in the support of `C_j` and `p_j < p_i`, then
`K/3 ≤ p_i|y − x_i|`. -/
theorem K_div_three_le_of_core {c β ν c₀ : ℝ} (hg : 0 < g) (hβ : 0 < β) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hp : ∀ i, 0 < cfg.pl g i)
    (hpc : ∀ i, |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10) (hK : 2 ≤ Scales.K g) {i j : ι}
    (hij : cfg.pl g j < cfg.pl g i) {y : Plane} (hy : cfg.C g j y ≠ 0) :
    Scales.K g / 3 ≤ cfg.pl g i * dist y (cfg.x i) := by
  have hji : j ≠ i := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  have hti := hb.t_pos i
  have htj := hb.t_pos j
  have hD : 0 ≤ dist y (cfg.x i) := dist_nonneg
  rcases le_or_gt (cfg.t j) (cfg.t i) with hle | hlt
  · have hsep := hh.sep_core j i hji hle y hy
    have e : 9 / 10 * cfg.t i * (Scales.K g / cfg.t i) = 9 / 10 * Scales.K g := by
      field_simp
    calc Scales.K g / 3 ≤ 9 / 10 * cfg.t i * (Scales.K g / cfg.t i) := by rw [e]; linarith
      _ ≤ cfg.pl g i * dist y (cfg.x i) :=
          mul_le_mul (cfg.nine_tenths_t_le_pl hb hp hpc i) hsep
            (div_nonneg (by linarith) hti.le) (hp i).le
  · have hsep := hh.sep_center i j (Ne.symm hji) hlt.le
    have hcore := cfg.t_mul_dist_le_of_C_ne_zero hb hh j hy
    have hexp : Real.exp (-β / g) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
    have h1 : cfg.t j * dist y (cfg.x j) ≤ 1 := hcore.trans hexp
    have htri : dist (cfg.x i) (cfg.x j) ≤ dist y (cfg.x i) + dist y (cfg.x j) := by
      calc dist (cfg.x i) (cfg.x j) ≤ dist (cfg.x i) y + dist y (cfg.x j) := dist_triangle _ _ _
        _ = dist y (cfg.x i) + dist y (cfg.x j) := by rw [dist_comm (cfg.x i) y]
    have hK' : Scales.K g ≤ cfg.t j * dist (cfg.x i) (cfg.x j) := by
      rw [div_le_iff₀ htj, mul_comm] at hsep
      exact hsep
    have h2 : Scales.K g - 1 ≤ cfg.t j * dist y (cfg.x i) := by
      have h3 := mul_le_mul_of_nonneg_left htri htj.le
      rw [mul_add] at h3
      linarith
    calc Scales.K g / 3 ≤ 9 / 10 * (Scales.K g - 1) := by linarith
      _ ≤ 9 / 10 * (cfg.t j * dist y (cfg.x i)) := by linarith
      _ = 9 / 10 * cfg.t j * dist y (cfg.x i) := by ring
      _ ≤ cfg.pl g j * dist y (cfg.x i) :=
          mul_le_mul_of_nonneg_right (cfg.nine_tenths_t_le_pl hb hp hpc j) hD
      _ ≤ cfg.pl g i * dist y (cfg.x i) := mul_le_mul_of_nonneg_right hij.le hD

/-- The other centers are far from a core point: if `y` is in the support of `C_j` and `i ≠ j`,
then `K/(2 max(t_i, t_j)) ≤ |y − x_i|`. -/
theorem K_div_two_max_le_of_core {c β ν c₀ : ℝ} (hg : 0 < g) (hβ : 0 < β) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hK : 2 ≤ Scales.K g) {i j : ι} (hij : i ≠ j) {y : Plane}
    (hy : cfg.C g j y ≠ 0) :
    Scales.K g / (2 * max (cfg.t i) (cfg.t j)) ≤ dist y (cfg.x i) := by
  have hti := hb.t_pos i
  have htj := hb.t_pos j
  rcases le_or_gt (cfg.t j) (cfg.t i) with hle | hlt
  · rw [max_eq_left hle]
    calc Scales.K g / (2 * cfg.t i) ≤ Scales.K g / cfg.t i :=
          div_le_div_of_nonneg_left (by linarith) hti (by linarith)
      _ ≤ dist y (cfg.x i) := hh.sep_core j i (Ne.symm hij) hle y hy
  · rw [max_eq_right hlt.le]
    have hsep := hh.sep_center i j hij hlt.le
    have hcore := cfg.t_mul_dist_le_of_C_ne_zero hb hh j hy
    have hexp : Real.exp (-β / g) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
    have h1 : cfg.t j * dist y (cfg.x j) ≤ 1 := hcore.trans hexp
    have htri : dist (cfg.x i) (cfg.x j) ≤ dist y (cfg.x i) + dist y (cfg.x j) := by
      calc dist (cfg.x i) (cfg.x j) ≤ dist (cfg.x i) y + dist y (cfg.x j) := dist_triangle _ _ _
        _ = dist y (cfg.x i) + dist y (cfg.x j) := by rw [dist_comm (cfg.x i) y]
    have hK' : Scales.K g ≤ cfg.t j * dist (cfg.x i) (cfg.x j) := by
      rw [div_le_iff₀ htj, mul_comm] at hsep
      exact hsep
    have h3 := mul_le_mul_of_nonneg_left htri htj.le
    rw [mul_add] at h3
    rw [div_le_iff₀ (by linarith)]
    nlinarith

end Config

/-- **The receiving weight at the core points by (prof)** (lines 1419–1425): for small `g`, at a
point `y` of the support of `C_j`, `Γ_j(y) ≤ C g⁻¹ e^{−K/12} V(y)^g`, with the constant `C` of
(prof) for `a = 1`. -/
theorem Config.eventually_recvWeight_le_prof : ∃ C : ℝ, 0 < C ∧ ∀ c β ν c₀ : ℝ, 0 < c → 0 < β →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → (∀ i, 0 < cfg.pl g i) →
      (∀ i, |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10) → ∀ j y, cfg.C g j y ≠ 0 →
        OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤
          C * g⁻¹ * Real.exp (-(Scales.K g / 12)) * cfg.V y ^ g := by
  obtain ⟨C, hC, hprof⟩ := prof 1 one_pos
  refine ⟨C, hC, fun c β ν c₀ hc hβ => ?_⟩
  filter_upwards [hprof c β ν c₀ hc, AssemblyCore.eventually_d₀'_le
    (show (0 : ℝ) < 1 / 10 by norm_num), Scales.tendsto_K.eventually_ge_atTop 2,
    self_mem_nhdsWithin] with g hpg hd hK hg
  have hg : 0 < g := hg
  intro ι _ cfg hb hh hp hpc j y hy
  have hW : 0 < cfg.W g y :=
    lt_of_le_of_ne (cfg.W_nonneg g y) (Ne.symm (Set.indicator_apply_ne_zero.1 hy).2)
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(3 * Scales.d₀' g)) := by
    linarith [Real.add_one_le_exp (-(3 * Scales.d₀' g))]
  have hterm : ∀ i, cfg.pl g j < cfg.pl g i →
      cfg.pl g i ^ r g * Lfun (max (Real.exp (-(3 * Scales.d₀' g)) * cfg.pl g i)
        (Real.exp (Scales.d₀' g) * cfg.pl g j) * dist y (cfg.x i)) ^ 2 ≤
      cfg.pl g i ^ r g * Real.exp (-(1 * (cfg.pl g i * dist y (cfg.x i)))) := fun i _ => by
    have hD : 0 ≤ dist y (cfg.x i) := dist_nonneg
    have hq1 : cfg.pl g i / 2 ≤ max (Real.exp (-(3 * Scales.d₀' g)) * cfg.pl g i)
        (Real.exp (Scales.d₀' g) * cfg.pl g j) := by
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [hp i]
    have hqD : 0 ≤ max (Real.exp (-(3 * Scales.d₀' g)) * cfg.pl g i)
        (Real.exp (Scales.d₀' g) * cfg.pl g j) * dist y (cfg.x i) :=
      mul_nonneg ((div_nonneg (hp i).le (by norm_num)).trans hq1) hD
    refine mul_le_mul_of_nonneg_left ((OffsumPC.Lfun_sq_le_exp_neg hqD).trans
      (Real.exp_le_exp.2 ?_)) (Real.rpow_nonneg (hp i).le _)
    nlinarith [mul_le_mul_of_nonneg_right hq1 hD]
  have h1 : OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤
      ∑ i ∈ Finset.univ.filter (fun i => Scales.K g / 3 ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(1 * (cfg.pl g i * dist y (cfg.x i)))) := by
    unfold OffsumP.recvWeight
    refine (Finset.sum_le_sum fun i hi => hterm i (Finset.mem_filter.1 hi).2).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
      mul_nonneg (Real.rpow_nonneg (hp i).le _) (Real.exp_pos _).le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact cfg.K_div_three_le_of_core hg hβ hb hh hp hpc hK hi hy
  refine h1.trans ((hpg ι cfg hb hh y hW (Scales.K g / 3)).trans (le_of_eq ?_))
  rw [show -(1 * (Scales.K g / 3) / 4) = -(Scales.K g / 12) by ring]

end LTSmallExp.Comparison
