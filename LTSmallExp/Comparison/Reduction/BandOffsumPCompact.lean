import LTSmallExp.Comparison.Reduction.BandOffsumPBand
import LTSmallExp.Comparison.Reduction.BandOffsumPPair
import LTSmallExp.Comparison.Reduction.CompactBandGeom

/-!
# Section 10: (offsum), the slow receivers of a compact configuration: one band

(Paper, lines 1737–1775, 1712.) In the band `n` of a compact configuration, `κ = e^{dn}`, a
slow site has `t_j < e^{−2d}κ` and an active site `e^{−2d}κ ≤ t_i ≤ e^{2d}κ`. The packing of the
supports gives, for `y ∈ supp C_j`, `j` slow and `i` active:
* `κ|y − x_i| ≥ e^{−2d}A/2` (`far_of_slow_active`);
* the active centers are `e^{−2d}A/2`-separated and the slow supports `A/2`-separated in band
  units (`sep_active`, `sep_slow`).

With `L(v) ≤ e^{−v}`, `e^{−d} ≥ 1/2` and packing (`sum_exp_le_of_sep`, `b = 1/4`), the envelope
`ℓ_k(y) = C' L(e^{−d}κ|y − x_k|)` has `Σ_k ℓ_k ≤ C' e^{−A/16} P₀` on the slow supports and
`Σ_{j slow} ∫ μ_j ℓ_k ≤ 2C' e^{−A/16} P₀` (`sum_slowEnv_le`, `sum_integral_slowEnv_le`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

/-- The packing constant `4 · 32 e^{1/16} · 16/(1 − e^{−3/16})` of `sum_exp_le_of_sep` with
`b = 1/4` and separation at least two. -/
def packP₀ : ℝ :=
  4 * (32 * Real.exp (1 / 4 / 4) / (1 / 4) ^ 2 / (1 - Real.exp (-(3 * (1 / 4) / 4))))

theorem packP₀_pos : 0 < packP₀ := by
  have : Real.exp (-(3 * (1 / 4) / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have : 0 < 1 - Real.exp (-(3 * (1 / 4) / 4)) := by linarith
  unfold packP₀
  positivity

theorem Lfun_le_exp_neg {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ Real.exp (-v) := by
  unfold Lfun
  exact div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))

/-- Packing with `b = 1/4`: for `σ/λ`-separated points, `σ ≥ 2`,
`Σ_i e^{−λ|y − x_i|/4} ≤ P₀`. -/
theorem sum_exp_quarter_le {κ' : Type*} (S : Finset κ') (x : κ' → Plane) (y : Plane) {lam σ : ℝ}
    (hlam : 0 < lam) (hσ : 2 ≤ σ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → σ / lam ≤ dist (x i) (x j)) :
    ∑ i ∈ S, Real.exp (-(1 / 4 * (lam * dist y (x i)))) ≤ packP₀ := by
  refine (sum_exp_le_of_sep S x y hlam (by linarith) (by norm_num) hsep).trans ?_
  have h1 : (1 + 2 / σ) ^ 2 ≤ 4 := by
    have h2 : 2 / σ ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ
    have h3 : 0 ≤ 2 / σ := by positivity
    nlinarith
  have hpos : 0 ≤ 32 * Real.exp (1 / 4 / 4) / (1 / 4) ^ 2 /
      (1 - Real.exp (-(3 * (1 / 4) / 4))) := by
    have : Real.exp (-(3 * (1 / 4) / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have : 0 < 1 - Real.exp (-(3 * (1 / 4) / 4)) := by linarith
    positivity
  calc (1 + 2 / σ) ^ 2 * (32 * Real.exp (1 / 4 / 4) / (1 / 4) ^ 2) /
        (1 - Real.exp (-(3 * (1 / 4) / 4)))
      = (1 + 2 / σ) ^ 2 * (32 * Real.exp (1 / 4 / 4) / (1 / 4) ^ 2 /
          (1 - Real.exp (-(3 * (1 / 4) / 4)))) := by ring
    _ ≤ packP₀ := mul_le_mul_of_nonneg_right h1 hpos

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-! ### The classes of a band -/

theorem t_lt_of_mem_slow (hh : cc.Hyp g β ν) {n : ℤ} {j : ι} (hj : j ∈ (cc.bandSites g n).slow) :
    cc.t j < Real.exp (-(2 * Scales.d₀' g)) * bandMom g n := by
  rw [mem_bandSites_slow] at hj
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have := (Real.log_lt_iff_lt_exp (div_pos (hh.t_pos j) hκ)).1 hj
  rwa [div_lt_iff₀ hκ] at this

theorem t_bounds_of_active (hh : cc.Hyp g β ν) {n : ℤ} {i : ι}
    (hi : i ∈ (cc.bandSites g n).active) :
    Real.exp (-(2 * Scales.d₀' g)) * bandMom g n ≤ cc.t i ∧
      cc.t i ≤ Real.exp (2 * Scales.d₀' g) * bandMom g n := by
  rw [mem_bandSites_active, abs_le] at hi
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hpos : 0 < cc.t i / bandMom g n := div_pos (hh.t_pos i) hκ
  constructor
  · have := (Real.le_log_iff_exp_le hpos).1 hi.1
    rwa [le_div_iff₀ hκ] at this
  · have := (Real.log_le_iff_le_exp hpos).1 hi.2
    rwa [div_le_iff₀ hκ] at this

theorem t_slow_lt_t_active (hh : cc.Hyp g β ν) {n : ℤ} {i j : ι}
    (hj : j ∈ (cc.bandSites g n).slow) (hi : i ∈ (cc.bandSites g n).active) : cc.t j < cc.t i :=
  (cc.t_lt_of_mem_slow hh hj).trans_le (cc.t_bounds_of_active hh hi).1

theorem t_lt_of_slow' (hh : cc.Hyp g β ν) (hd : 0 ≤ Scales.d₀' g) {n : ℤ} {j : ι}
    (hj : j ∈ (cc.bandSites g n).slow) : cc.t j ≤ bandMom g n := by
  refine (cc.t_lt_of_mem_slow hh hj).le.trans ?_
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have : Real.exp (-(2 * Scales.d₀' g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-! ### The packing in band units -/

/-- `κ|y − x_i| ≥ e^{−2d}A/2` for `y ∈ supp C_j`, `j` slow, `i` active. -/
theorem far_of_slow_active (hh : cc.Hyp g β ν) {n : ℤ} {i j : ι}
    (hj : j ∈ (cc.bandSites g n).slow) (hi : i ∈ (cc.bandSites g n).active) {y : Plane}
    (hy : cc.C j y ≠ 0) :
    Real.exp (-(2 * Scales.d₀' g)) * (Scales.A g / 2) ≤ bandMom g n * dist y (cc.x i) := by
  have hlt := cc.t_slow_lt_t_active hh hj hi
  have hji : j ≠ i := fun e => (e ▸ hlt).false
  have hp := cc.pack_center hh hji hy
  rw [max_eq_right hlt.le] at hp
  have hti := (cc.t_bounds_of_active hh hi).2
  have e1 : Real.exp (-(2 * Scales.d₀' g)) * Real.exp (2 * Scales.d₀' g) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-(2 * Scales.d₀' g)) * (Scales.A g / 2)
      ≤ Real.exp (-(2 * Scales.d₀' g)) * (cc.t i * dist y (cc.x i)) := by gcongr
    _ ≤ Real.exp (-(2 * Scales.d₀' g)) *
          (Real.exp (2 * Scales.d₀' g) * bandMom g n * dist y (cc.x i)) := by gcongr
    _ = (Real.exp (-(2 * Scales.d₀' g)) * Real.exp (2 * Scales.d₀' g)) *
          (bandMom g n * dist y (cc.x i)) := by ring
    _ = bandMom g n * dist y (cc.x i) := by rw [e1, one_mul]

/-- The active centers are `e^{−2d}A/2`-separated in band units. -/
theorem sep_active (hh : cc.Hyp g β ν) {n : ℤ} {i i' : ι} (hi : i ∈ (cc.bandSites g n).active)
    (hi' : i' ∈ (cc.bandSites g n).active) (hne : i ≠ i') :
    Real.exp (-(2 * Scales.d₀' g)) * (Scales.A g / 2) ≤ bandMom g n * dist (cc.x i) (cc.x i') := by
  have hcl : Scales.A g / 2 ≤ max (cc.t i) (cc.t i') * dist (cc.x i) (cc.x i') := by
    have hclosed : IsClosed {p : Plane × Plane |
        Scales.A g / 2 ≤ max (cc.t i) (cc.t i') * dist p.1 p.2} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_fst.dist continuous_snd))
    have hsub : Function.support (cc.C i) ×ˢ Function.support (cc.C i') ⊆
        {p : Plane × Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t i') * dist p.1 p.2} := by
      rintro ⟨y, y'⟩ ⟨hy, hy'⟩
      exact (hh.pack i i' hne y y' hy hy').1
    have hmem : (cc.x i, cc.x i') ∈
        closure (Function.support (cc.C i) ×ˢ Function.support (cc.C i')) := by
      rw [closure_prod_eq]
      exact ⟨hh.center_mem i, hh.center_mem i'⟩
    have hm := hclosed.closure_subset_iff.2 hsub hmem
    exact hm
  have hmax : max (cc.t i) (cc.t i') ≤ Real.exp (2 * Scales.d₀' g) * bandMom g n :=
    max_le (cc.t_bounds_of_active hh hi).2 (cc.t_bounds_of_active hh hi').2
  have e1 : Real.exp (-(2 * Scales.d₀' g)) * Real.exp (2 * Scales.d₀' g) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-(2 * Scales.d₀' g)) * (Scales.A g / 2)
      ≤ Real.exp (-(2 * Scales.d₀' g)) * (max (cc.t i) (cc.t i') * dist (cc.x i) (cc.x i')) := by
        gcongr
    _ ≤ Real.exp (-(2 * Scales.d₀' g)) *
          (Real.exp (2 * Scales.d₀' g) * bandMom g n * dist (cc.x i) (cc.x i')) := by gcongr
    _ = (Real.exp (-(2 * Scales.d₀' g)) * Real.exp (2 * Scales.d₀' g)) *
          (bandMom g n * dist (cc.x i) (cc.x i')) := by ring
    _ = bandMom g n * dist (cc.x i) (cc.x i') := by rw [e1, one_mul]

/-- The supports of two slow sites are `A/2`-separated in band units. -/
theorem sep_slow (hh : cc.Hyp g β ν) (hd : 0 ≤ Scales.d₀' g) {n : ℤ} {j j' : ι}
    (hj : j ∈ (cc.bandSites g n).slow) (hj' : j' ∈ (cc.bandSites g n).slow) (hne : j ≠ j')
    {y y' : Plane} (hy : cc.C j y ≠ 0) (hy' : cc.C j' y' ≠ 0) :
    Scales.A g / 2 ≤ bandMom g n * dist y y' := by
  have hp := (hh.pack j j' hne y y' hy hy').1
  have hmax : max (cc.t j) (cc.t j') ≤ bandMom g n :=
    max_le (cc.t_lt_of_slow' hh hd hj) (cc.t_lt_of_slow' hh hd hj')
  exact hp.trans (mul_le_mul_of_nonneg_right hmax dist_nonneg)

/-! ### The envelope of the active fields on the slow supports -/

variable {n : ℤ}

theorem exp_neg_two_d_ge (hd4 : Scales.d₀' g ≤ 1 / 4) :
    1 / 2 ≤ Real.exp (-(2 * Scales.d₀' g)) := by
  have h := Real.add_one_le_exp (-(2 * Scales.d₀' g))
  linarith

theorem slowEnv_eq (C' d : ℝ) (k : Fin (cc.bandSites g n).nAct) (y : Plane) :
    (cc.bandSites g n).slowEnv C' d k y =
      C' * Lfun (Real.exp (-d) * (bandMom g n * dist y (cc.x ((cc.bandSites g n).site k)))) :=
  rfl

/-- On the support of a slow `C_j`: `ℓ_i(y) ≤ C' e^{−A/16} e^{−κ|y − x_i|/4}`. -/
theorem slowEnv_le_of_slow (hh : cc.Hyp g β ν) {C' : ℝ} (hC' : 0 ≤ C')
    (hd4 : Scales.d₀' g ≤ 1 / 4) (hA : 0 ≤ Scales.A g) {j : ι}
    (hj : j ∈ (cc.bandSites g n).slow) (k : Fin (cc.bandSites g n).nAct) {y : Plane}
    (hy : cc.C j y ≠ 0) :
    (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y ≤
      C' * Real.exp (-(Scales.A g / 16)) *
        Real.exp (-(1 / 4 * (bandMom g n * dist y (cc.x ((cc.bandSites g n).site k))))) := by
  rw [slowEnv_eq]
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hact : (cc.bandSites g n).site k ∈ (cc.bandSites g n).active :=
    ((cc.bandSites g n).enum k).2
  have hfar := cc.far_of_slow_active hh hj hact hy
  generalize bandMom g n * dist y (cc.x ((cc.bandSites g n).site k)) = v at hfar ⊢
  have h2 := exp_neg_two_d_ge hd4
  have hvA : Scales.A g / 4 ≤ v := by nlinarith
  have hv0 : 0 ≤ v := le_trans (by positivity) hvA
  have hed : 1 / 2 ≤ Real.exp (-Scales.d₀' g) := by
    have h := Real.add_one_le_exp (-Scales.d₀' g)
    linarith
  have hL : Lfun (Real.exp (-Scales.d₀' g) * v) ≤ Real.exp (-(1 / 2 * v)) := by
    refine (Lfun_le_exp_neg (by positivity)).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have hsplit : Real.exp (-(1 / 2 * v)) ≤
      Real.exp (-(Scales.A g / 16)) * Real.exp (-(1 / 4 * v)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc C' * Lfun (Real.exp (-Scales.d₀' g) * v)
      ≤ C' * (Real.exp (-(Scales.A g / 16)) * Real.exp (-(1 / 4 * v))) :=
        mul_le_mul_of_nonneg_left (hL.trans hsplit) hC'
    _ = C' * Real.exp (-(Scales.A g / 16)) * Real.exp (-(1 / 4 * v)) := by ring

/-- `E₁`: `Σ_k ℓ_k ≤ C' e^{−A/16} P₀` on the supports of the slow cores. -/
theorem sum_slowEnv_le (hh : cc.Hyp g β ν) {C' : ℝ} (hC' : 0 ≤ C')
    (hd4 : Scales.d₀' g ≤ 1 / 4) (hA : 8 ≤ Scales.A g) {j : ι}
    (hj : j ∈ (cc.bandSites g n).slow) {y : Plane} (hy : cc.C j y ≠ 0) :
    ∑ k, (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y ≤
      C' * Real.exp (-(Scales.A g / 16)) * packP₀ := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have h2 := exp_neg_two_d_ge hd4
  calc ∑ k, (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y
      ≤ ∑ k, C' * Real.exp (-(Scales.A g / 16)) *
          Real.exp (-(1 / 4 * (bandMom g n * dist y (cc.x ((cc.bandSites g n).site k))))) :=
        Finset.sum_le_sum fun k _ => cc.slowEnv_le_of_slow hh hC' hd4 (by linarith) hj k hy
    _ = C' * Real.exp (-(Scales.A g / 16)) * ∑ i ∈ (cc.bandSites g n).active,
          Real.exp (-(1 / 4 * (bandMom g n * dist y (cc.x i)))) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (cc.bandSites g n).sum_site
          (fun i => Real.exp (-(1 / 4 * (bandMom g n * dist y (cc.x i)))))
    _ ≤ C' * Real.exp (-(Scales.A g / 16)) * packP₀ := by
        refine mul_le_mul_of_nonneg_left (sum_exp_quarter_le (cc.bandSites g n).active cc.x y hκ
          (σ := Scales.A g / 4) (by linarith) fun i hi i' hi' hne => ?_) (by positivity)
        rw [div_le_iff₀ hκ, mul_comm]
        have := cc.sep_active hh hi hi' hne
        nlinarith

theorem exp_quarter_le_two : Real.exp (1 / 4) ≤ 2 :=
  (Real.le_log_iff_exp_le (by norm_num)).1 (by linarith [Real.log_two_gt_d9])

/-- `E₂`: `Σ_{j slow} ∫ μ_j ℓ_k ≤ 2C' e^{−A/16} P₀`: on `supp C_j`, `ℓ_k` is at most its value
`e^{1/4}`-close to the point `y_j ∈ supp C_j` nearest to `x_k`, and the `y_j` are
`A/2`-separated in band units. -/
theorem sum_integral_slowEnv_le (hh : cc.Hyp g β ν) {M : ℝ}
    (hcore : ∀ j, CoreBounds g M (cc.t j) (cc.x j) (cc.C j)) {C' : ℝ} (hC' : 0 ≤ C')
    (hd : 0 ≤ Scales.d₀' g) (hd4 : Scales.d₀' g ≤ 1 / 4) (hA : 8 ≤ Scales.A g)
    (k : Fin (cc.bandSites g n).nAct) :
    ∑ j ∈ (cc.bandSites g n).slow, ∫ y, dens ((cc.bandSites g n).Y j) y *
      (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y ≤
        2 * C' * Real.exp (-(Scales.A g / 16)) * packP₀ := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hne : ∀ j, (Function.support (cc.C j)).Nonempty := fun j => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at h
    have := (hcore j).mass_pos
    rw [mass, h] at this
    simp at this
  have hex : ∀ j, ∃ y ∈ Function.support (cc.C j),
      dist (cc.x ((cc.bandSites g n).site k)) y <
        infDist (cc.x ((cc.bandSites g n).site k)) (Function.support (cc.C j)) +
          (bandMom g n)⁻¹ := fun j =>
    (infDist_lt_iff (hne j)).1 (lt_add_of_pos_right _ (inv_pos.2 hκ))
  choose yj hyj hdj using hex
  have hℓ0 := (cc.bandSites g n).slowEnv_nonneg hC' (Scales.d₀' g) k
  have hj_le : ∀ j ∈ (cc.bandSites g n).slow, ∫ y, dens ((cc.bandSites g n).Y j) y *
      (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y ≤
      C' * Real.exp (-(Scales.A g / 16)) * Real.exp (1 / 4) *
        Real.exp (-(1 / 4 * (bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j)))) := by
    intro j hj
    rw [cc.bandSites_Y]
    generalize hc : C' * Real.exp (-(Scales.A g / 16)) * Real.exp (1 / 4) *
        Real.exp (-(1 / 4 * (bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j)))) = c
    have hpt : ∀ y, dens (cc.C j) y * (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y ≤
        dens (cc.C j) y * c := by
      intro y
      by_cases hy : cc.C j y = 0
      · simp [dens, hy]
      · refine mul_le_mul_of_nonneg_left ?_ ((hcore j).dens_nonneg y)
        refine (cc.slowEnv_le_of_slow hh hC' hd4 (by linarith) hj k hy).trans ?_
        have h1 : infDist (cc.x ((cc.bandSites g n).site k)) (Function.support (cc.C j)) ≤
            dist (cc.x ((cc.bandSites g n).site k)) y := infDist_le_dist_of_mem hy
        have h2 := hdj j
        have h3 : bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j) ≤
            bandMom g n * dist y (cc.x ((cc.bandSites g n).site k)) + 1 := by
          rw [dist_comm y]
          have h5 : dist (cc.x ((cc.bandSites g n).site k)) (yj j) <
              dist (cc.x ((cc.bandSites g n).site k)) y + (bandMom g n)⁻¹ := by linarith
          have h6 := mul_lt_mul_of_pos_left h5 hκ
          rw [mul_add, mul_inv_cancel₀ hκ.ne'] at h6
          linarith
        have h4 : Real.exp (-(1 / 4 * (bandMom g n * dist y (cc.x ((cc.bandSites g n).site k))))) ≤
            Real.exp (1 / 4) * Real.exp (-(1 / 4 * (bandMom g n *
              dist (cc.x ((cc.bandSites g n).site k)) (yj j)))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        rw [← hc]
        calc C' * Real.exp (-(Scales.A g / 16)) *
              Real.exp (-(1 / 4 * (bandMom g n * dist y (cc.x ((cc.bandSites g n).site k)))))
            ≤ C' * Real.exp (-(Scales.A g / 16)) * (Real.exp (1 / 4) * Real.exp (-(1 / 4 *
                (bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j))))) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = C' * Real.exp (-(Scales.A g / 16)) * Real.exp (1 / 4) * Real.exp (-(1 / 4 *
                (bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j)))) := by ring
    calc ∫ y, dens (cc.C j) y * (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y
        ≤ ∫ y, dens (cc.C j) y * c :=
          integral_mono_of_nonneg (Eventually.of_forall fun y =>
            mul_nonneg ((hcore j).dens_nonneg y) (hℓ0 y))
            ((hcore j).integrable_dens.mul_const c) (Eventually.of_forall hpt)
      _ = c := by rw [integral_mul_const, (hcore j).integral_dens, one_mul]
  have hsep : ∀ j ∈ (cc.bandSites g n).slow, ∀ j' ∈ (cc.bandSites g n).slow, j ≠ j' →
      Scales.A g / 2 / bandMom g n ≤ dist (yj j) (yj j') := fun j hj j' hj' hne' => by
    rw [div_le_iff₀ hκ, mul_comm]
    exact cc.sep_slow hh hd hj hj' hne' (hyj j) (hyj j')
  calc ∑ j ∈ (cc.bandSites g n).slow, ∫ y, dens ((cc.bandSites g n).Y j) y *
        (cc.bandSites g n).slowEnv C' (Scales.d₀' g) k y
      ≤ ∑ j ∈ (cc.bandSites g n).slow, C' * Real.exp (-(Scales.A g / 16)) * Real.exp (1 / 4) *
          Real.exp (-(1 / 4 * (bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j)))) :=
        Finset.sum_le_sum hj_le
    _ = C' * Real.exp (-(Scales.A g / 16)) * Real.exp (1 / 4) *
          ∑ j ∈ (cc.bandSites g n).slow,
            Real.exp (-(1 / 4 * (bandMom g n * dist (cc.x ((cc.bandSites g n).site k)) (yj j)))) :=
        by rw [Finset.mul_sum]
    _ ≤ C' * Real.exp (-(Scales.A g / 16)) * Real.exp (1 / 4) * packP₀ :=
        mul_le_mul_of_nonneg_left (sum_exp_quarter_le _ yj _ hκ (σ := Scales.A g / 2)
          (by linarith) hsep) (by positivity)
    _ ≤ 2 * C' * Real.exp (-(Scales.A g / 16)) * packP₀ := by
        have h1 := exp_quarter_le_two
        have h2 : 0 ≤ C' * Real.exp (-(Scales.A g / 16)) * packP₀ :=
          mul_nonneg (mul_nonneg hC' (Real.exp_pos _).le) packP₀_pos.le
        nlinarith

theorem C_ne_zero_of_dens_Y_ne_zero {j : ι} {y : Plane}
    (hy : dens ((cc.bandSites g n).Y j) y ≠ 0) : cc.C j y ≠ 0 := by
  rw [cc.bandSites_Y] at hy
  intro h
  exact hy (by simp [dens, h])

/-- **The hypotheses of one band of a compact configuration** for the bound of its `PᵀP` term,
with `E₁ = C' e^{−A/16} P₀` and `E₂ = 2C' e^{−A/16} P₀`. -/
theorem slowBandHyp {κc : BandConsts} (hh : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc) (hg : 0 < g)
    (hν2 : ν ≤ 1 / 2) {M : ℝ} (hcore : ∀ j, CoreBounds g M (cc.t j) (cc.x j) (cc.C j))
    {C' : ℝ} (hC' : 0 ≤ C') (hF : FarFieldBounds g ν β κc.ρ κc.cξ κc.Cξ C')
    (hd : 0 ≤ Scales.d₀' g) (hd4 : Scales.d₀' g ≤ 1 / 4) (hdρ : 7 * Scales.d₀' g < κc.ρ / 2)
    (hA : 20 ≤ Scales.A g)
    (hE : (2 * Real.pi) ^ 2 * (C' * Real.exp (-(Scales.A g / 16)) * packP₀ *
      (2 * C' * Real.exp (-(Scales.A g / 16)) * packP₀)) ≤ 1) (n : ℤ) :
    (cc.bandSites g n).SlowBandHyp κc ν β C' (Scales.d₀' g)
      (C' * Real.exp (-(Scales.A g / 16)) * packP₀)
      (2 * C' * Real.exp (-(Scales.A g / 16)) * packP₀) where
  vec := cc.bandSites_vecHyp hh hsv n
  far := hF
  C'_nonneg := hC'
  d_nonneg := hd
  d_le := by linarith
  im_lt := by linarith [Real.pi_gt_three]
  site := fun k => cc.siteHyp hh _
  log_t := fun k => by
    have h : |Real.log (cc.t ((cc.bandSites g n).site k) / bandMom g n)| ≤ 2 * Scales.d₀' g :=
      cc.mem_bandSites_active.1 ((cc.bandSites g n).enum k).2
    exact h.trans (by linarith)
  disk := fun k z hz => by
    have hκ : 0 < (cc.bandSites g n).κ := Real.exp_pos _
    have h : |Real.log (cc.t ((cc.bandSites g n).site k) / bandMom g n)| ≤ 2 * Scales.d₀' g :=
      cc.mem_bandSites_active.1 ((cc.bandSites g n).enum k).2
    rw [siteDisk, mem_ball, cc.bandSites_Y, (cc.bandSites g n).pole_bs hκ,
      show pole (cc.C ((cc.bandSites g n).site k)) = cc.t ((cc.bandSites g n).site k) from rfl,
      Complex.dist_eq]
    have e : (cc.bandSites g n).κ⁻¹ * cc.t ((cc.bandSites g n).site k) =
        cc.t ((cc.bandSites g n).site k) / bandMom g n := by
      rw [inv_mul_eq_div]; rfl
    rw [e]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h1 := hz.1
    have h2 := hz.2
    have h3 : |z.re - Real.log (cc.t ((cc.bandSites g n).site k) / bandMom g n)| ≤
        |z.re| + |Real.log (cc.t ((cc.bandSites g n).site k) / bandMom g n)| := abs_sub _ _
    linarith
  dens_act := fun k => cc.memLp_dens_bs hh (cc.memLp_C_of_bddAbove hg hν2 hh hh.V_bdd) n _
  dens_bs_meas := fun j _ => by
    rw [cc.bandSites_Y]
    exact (cc.measurable_bs_C hh n j).div_const _
  dens_bs_nonneg := fun j _ y => by
    rw [cc.bandSites_Y]
    refine div_nonneg (cc.bs_C_nonneg hh n j y) ?_
    rw [show (cc.bandSites g n).bs (cc.C j) = (cc.bandSites g n).bs ((cc.bandSites g n).C j)
      from rfl, cc.mass_bs_C]
    exact (hcore j).mass_pos.le
  dens_nonneg := fun j _ y => by
    rw [cc.bandSites_Y]
    exact (hcore j).dens_nonneg y
  dens_int := fun j _ => by
    rw [cc.bandSites_Y]
    exact (hcore j).integrable_dens
  far_supp := fun k j hj y hy => by
    have hact : (cc.bandSites g n).site k ∈ (cc.bandSites g n).active :=
      ((cc.bandSites g n).enum k).2
    have hfar := cc.far_of_slow_active hh hj hact (cc.C_ne_zero_of_dens_Y_ne_zero hy)
    have h2 := exp_neg_two_d_ge hd4
    show 5 ≤ bandMom g n * dist y (cc.x ((cc.bandSites g n).site k))
    nlinarith
  E₁_nonneg := mul_nonneg (mul_nonneg hC' (Real.exp_pos _).le) packP₀_pos.le
  sum_env := fun j hj y hy =>
    cc.sum_slowEnv_le hh hC' hd4 (by linarith) hj (cc.C_ne_zero_of_dens_Y_ne_zero hy)
  sum_recv := fun k => cc.sum_integral_slowEnv_le hh hcore hC' hd hd4 (by linarith) k
  E_le := hE

end CompactConfig

end LTSmallExp.Comparison
