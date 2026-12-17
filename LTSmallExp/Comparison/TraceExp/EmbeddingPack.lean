import LTSmallExp.Comparison.Reduction.Profile
import LTSmallExp.Comparison.Fields.Band

/-!
# Packing of the active centers of a band (paper, Section 10, lines 1626–1628)

In the band `κ` the active poles satisfy `|log(p_i/κ)| ≤ 2d`, so `p_i ≤ e^{2d} κ ≤ e² κ`
(`Config.pl_le_of_active`). By the separation (i), `|x_i - x_j| ≥ K/t_j` for `t_i ≤ t_j`, and
`t_j ≤ e p_j`, the active centers are `e^{-3}/κ`-separated (`Config.active_sep`), whence
`Σ_{i active} e^{-κ|y - x_i|/4} ≤ packE` with an absolute constant (`Config.sum_active_exp_le`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- The packing constant `(1 + 2e³)² · 512 e^{1/16}/(1 - e^{-3/16})` of `sum_exp_le_of_sep` for
the separation `e^{-3}/κ` and the weight `e^{-κ|y - x_i|/4}`. -/
def packE : ℝ :=
  (1 + 2 / Real.exp (-3)) ^ 2 * (32 * Real.exp ((1 / 4 : ℝ) / 4) / (1 / 4 : ℝ) ^ 2) /
    (1 - Real.exp (-(3 * (1 / 4 : ℝ) / 4)))

theorem packE_pos : 0 < packE := by
  have h1 : Real.exp (-(3 * (1 / 4 : ℝ) / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h2 : 0 < 1 - Real.exp (-(3 * (1 / 4 : ℝ) / 4)) := by linarith
  unfold packE
  positivity

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem mem_active {κ : ℝ} {i : ι} : i ∈ cfg.active g κ ↔ cfg.IsActive g κ i := by
  classical
  simp [Config.active]

omit [Fintype ι] in
/-- An active pole of the band `κ` satisfies `p_i ≤ e^{2d} κ ≤ e² κ` when `d ≤ 1`. -/
theorem pl_le_of_active {κ : ℝ} (hκ : 0 < κ) (hd1 : Scales.d₀' g ≤ 1) {i : ι}
    (hpos : 0 < cfg.pl g i) (hi : cfg.IsActive g κ i) : cfg.pl g i ≤ Real.exp 2 * κ := by
  have h1 : Real.log (cfg.pl g i / κ) ≤ 2 := (le_abs_self _).trans (hi.trans (by linarith))
  have := (Real.log_le_iff_le_exp (div_pos hpos hκ)).1 h1
  rwa [div_le_iff₀ hκ] at this

/-- The active centers of the band `κ` are `e^{-3}/κ`-separated, by (i). -/
theorem active_sep {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c) (hb : cfg.Basic g)
    (h : cfg.Hyp g c β ν c₀) {κ : ℝ} (hκ : 0 < κ) :
    ∀ i ∈ cfg.active g κ, ∀ j ∈ cfg.active g κ, i ≠ j →
      Real.exp (-3) / κ ≤ dist (cfg.x i) (cfg.x j) := by
  have hK1 : 1 ≤ Scales.K g := (Scales.one_lt_K hg hg1).le
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1.le (by norm_num)
  have key : ∀ i j, j ∈ cfg.active g κ → i ≠ j → cfg.t i ≤ cfg.t j →
      Real.exp (-3) / κ ≤ dist (cfg.x i) (cfg.x j) := by
    intro i j hj hij hle
    have ht := hb.t_pos j
    have hpos := cfg.pl_pos hg hb h j
    have hpj := cfg.pl_le_of_active hκ hd1 hpos ((cfg.mem_active).1 hj)
    have htj : cfg.t j ≤ Real.exp 3 * κ := by
      have e3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc cfg.t j ≤ Real.exp 1 * cfg.pl g j := cfg.t_le_pl hg hc hb h hpos
        _ ≤ Real.exp 1 * (Real.exp 2 * κ) :=
            mul_le_mul_of_nonneg_left hpj (Real.exp_pos 1).le
        _ = Real.exp 3 * κ := by rw [e3]; ring
    calc Real.exp (-3) / κ = 1 / (Real.exp 3 * κ) := by rw [Real.exp_neg]; field_simp
      _ ≤ 1 / cfg.t j := one_div_le_one_div_of_le ht htj
      _ ≤ Scales.K g / cfg.t j := div_le_div_of_nonneg_right hK1 ht.le
      _ ≤ dist (cfg.x i) (cfg.x j) := h.sep_center i j hij hle
  intro i hi j hj hij
  rcases le_total (cfg.t i) (cfg.t j) with hle | hle
  · exact key i j hj hij hle
  · rw [dist_comm]; exact key j i hi (Ne.symm hij) hle

/-- **Packing in a band**: `Σ_{i active} e^{-κ|y - x_i|/4} ≤ packE`. -/
theorem sum_active_exp_le {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c)
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) {κ : ℝ} (hκ : 0 < κ) (y : Plane) :
    ∑ i ∈ cfg.active g κ, Real.exp (-(κ * dist y (cfg.x i) / 4)) ≤ packE := by
  have e : ∀ i, Real.exp (-(κ * dist y (cfg.x i) / 4)) =
      Real.exp (-((1 / 4 : ℝ) * (κ * dist y (cfg.x i)))) := fun i => by congr 1; ring
  simp only [e]
  exact sum_exp_le_of_sep _ cfg.x y hκ (Real.exp_pos _) (by norm_num)
    (cfg.active_sep hg hg1 hc hb h hκ)

end Config

end LTSmallExp.Comparison
