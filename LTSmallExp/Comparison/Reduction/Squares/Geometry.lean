import LTSmallExp.Comparison.Reduction.Squares.ConfigFacts
import LTSmallExp.Comparison.Reduction.Squares.WellForm
import LTSmallExp.Comparison.Reduction.Nonfast

/-!
# Completing the squares: the geometry of the bands of a configuration

Proof of `Config.squaresGeom`: eventually in `γ`, every band `n` of a configuration with
(i)–(iii) and site vectors satisfies `SquaresGeom` at every real `|x| ≤ (11/20) d`, with
`B_c = C/γ`, `B_t = e^{-1/(2γ)}` and `B_m = e^{-c''J}`. In the band `κ = κ_n` write
`z_i = log(p_i/κ)` and `a_i = p_i/κ`; a site is active (`|z_i| ≤ 2d`), fast (`z_i > 2d`) or slow
(`z_i < -2d`), and `|log(p_i/t_i)| ≤ e^{-cJ} ≤ 1/10` gives `t_i ≤ 2p_i`.

* The partition: the active and the slow sites are exactly the sites which are not fast.
* Masses: the band units preserve the mass, and (i) gives `|∫C_i − 4πγ| ≤ 4πγν`, so
  `∫C_j ≤ 6πγ` and `∫Y_i ≥ ∫C_i ≥ 2πγ` for `ν ≤ 1/2`.
* The fast unit disks `B(κx_j, 1/a_j)` lie in the disks `U_j` (`1/p_j ≤ 2/t_j ≤ K/t_j`), where
  the residual vanishes, and they do not meet the support of a nonfast core `C_i`: if
  `t_i ≤ t_j` by the separation of the cores from the centres, otherwise by the separation of the
  centres, since `C_i` lies within `1/t_i` of `x_i` and `1/p_j < 1/p_i ≤ 2/t_i`.
* Tails: `σ_i ≤ 4e^{-1/γ} p_i² e^{-10⁴ p_i|y − x_i|}`, with `1/2 ≤ a_i ≤ 2` for the active sites
  (`d ≤ 1/10`); the tails have disjoint supports, so their sum over the nonfast sites is at most
  `16 e^{-1/γ}` in band units.
* The site vectors at real `x`: `x + log(κ/t_i)` lies in the native site disk of `i`, at distance
  `|x − z_i| ≤ (51/20) d < ρ` from its centre.
* Forms: off the fast unit disks `Y_i = C_i + σ_i`, on them `Y_i = σ_i`; the form bound of the
  nonfast cores (`nonfastCore_form`) and the bound of the tails give `B_c` and `B_t`, and the
  inner pieces of the sites which are not very fast form `D_m` (`innerMid_form`), which gives
  `B_m`; throughout `‖w‖²_{H¹} ≤ 4⟨w, w⟩_k` for `k = e^x ≥ 1/2`.
* The weight `q = γ Σ_{j ∈ F} μ̂_j⁰` is a subsum of `γ Σ_{j fast} μ̂_j⁰`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad testFunctions ofTest rescale)
open AffineApprox Squares Classical

namespace Squares.Geometry

/-! ### Band units -/

theorem bandScale_apply (κ : ℝ) (W : Plane → ℝ) (y : Plane) :
    Config.bandScale κ W y = (κ ^ 2)⁻¹ * W (κ⁻¹ • y) := rfl

theorem measurable_bandScale (κ : ℝ) {W : Plane → ℝ} (hW : Measurable W) :
    Measurable (Config.bandScale κ W) :=
  measurable_const.mul (hW.comp (measurable_const_smul _))

theorem bandScale_nonneg (κ : ℝ) {W : Plane → ℝ} (hW : ∀ y, 0 ≤ W y) (y : Plane) :
    0 ≤ Config.bandScale κ W y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg κ)) (hW _)

theorem integrable_bandScale {κ : ℝ} (hκ : 0 < κ) {W : Plane → ℝ} (hW : Integrable W) :
    Integrable (Config.bandScale κ W) :=
  (hW.comp_smul (inv_ne_zero hκ.ne')).const_mul _

/-- The band units preserve the mass. -/
theorem mass_bandScale {κ : ℝ} (hκ : 0 < κ) (W : Plane → ℝ) :
    mass (Config.bandScale κ W) = mass W := by
  simp only [mass, Config.bandScale]
  rw [integral_const_mul, LTFixedRank.integral_smul_comp_eq (inv_pos.2 hκ) W, inv_pow,
    inv_inv, inv_mul_cancel_left₀ (pow_pos hκ 2).ne']

theorem dens_bandScale {κ : ℝ} (hκ : 0 < κ) (W : Plane → ℝ) (y : Plane) :
    dens (Config.bandScale κ W) y = (κ ^ 2)⁻¹ * dens W (κ⁻¹ • y) := by
  rw [dens, dens, mass_bandScale hκ, bandScale_apply, mul_div_assoc]

/-- Distances in physical units and in band units. -/
theorem dist_inv_smul {κ : ℝ} (hκ : 0 < κ) (y z : Plane) :
    dist (κ⁻¹ • y) z = κ⁻¹ * dist y (κ • z) := by
  have e : κ⁻¹ • y - z = κ⁻¹ • (y - κ • z) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hκ).le]

/-! ### Square integrable functions -/

theorem integrable_sq (f : L2) : Integrable fun y => (f : Plane → ℝ) y ^ 2 :=
  (L2.integrable_inner (𝕜 := ℝ) f f).congr
    (Eventually.of_forall fun y => by simp only [inner, RCLike.re_to_real, star_trivial]; ring)

theorem integral_sq (f : L2) : ∫ y, (f : Plane → ℝ) y ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner, RCLike.re_to_real, star_trivial]
  ring

/-- `P f²` is integrable for `f ∈ L²` and `P` measurable, nonnegative and bounded. -/
theorem integrable_mul_sq {P : Plane → ℝ} (hPm : Measurable P) (hP0 : ∀ y, 0 ≤ P y)
    {B : ℝ} (hPB : ∀ y, P y ≤ B) (f : L2) :
    Integrable fun y => P y * (f : Plane → ℝ) y ^ 2 :=
  (integrable_sq f).bdd_mul (c := B) hPm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hP0 y)]; exact hPB y)

/-! ### Numerical facts -/

/-- `e^{2d} ≤ 2` for `d ≤ 1/10`, since `log 2 > 1/5`. -/
theorem exp_two_mul_le_two {d : ℝ} (hd : d ≤ 1 / 10) : Real.exp (2 * d) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc Real.exp (2 * d) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

/-- `e^{-2d} ≥ 1 − 2d ≥ 1/2` for `d ≤ 1/10`. -/
theorem half_le_exp_neg_two_mul {d : ℝ} (hd : d ≤ 1 / 10) : 1 / 2 ≤ Real.exp (-(2 * d)) := by
  have := Real.add_one_le_exp (-(2 * d))
  linarith

/-! ### Marks -/

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem mem_fast_iff {κ : ℝ} {i : ι} :
    i ∈ cfg.fast g κ ↔ 2 * Scales.d₀' g < cfg.mark g κ i := by
  unfold Config.fast
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_active_iff {κ : ℝ} {i : ι} :
    i ∈ cfg.active g κ ↔ |cfg.mark g κ i| ≤ 2 * Scales.d₀' g := by
  unfold Config.active
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem notMem_fast_of_mem_active {κ : ℝ} {i : ι} (hi : i ∈ cfg.active g κ) :
    i ∉ cfg.fast g κ := by
  rw [mem_active_iff] at hi
  rw [mem_fast_iff, not_lt]
  exact (le_abs_self _).trans hi

/-- A site which is not fast has `a_i = p_i/κ ≤ e^{2d}`. -/
theorem a_le_of_notMem_fast {κ : ℝ} (hκ : 0 < κ) {i : ι} (hp : 0 < cfg.pl g i)
    (hi : i ∉ cfg.fast g κ) : cfg.pl g i / κ ≤ Real.exp (2 * Scales.d₀' g) := by
  rw [mem_fast_iff, not_lt] at hi
  exact (Real.log_le_iff_le_exp (div_pos hp hκ)).1 hi

/-- An active site has `a_i = p_i/κ ≥ e^{-2d}`. -/
theorem le_a_of_mem_active {κ : ℝ} (hκ : 0 < κ) {i : ι} (hp : 0 < cfg.pl g i)
    (hi : i ∈ cfg.active g κ) : Real.exp (-(2 * Scales.d₀' g)) ≤ cfg.pl g i / κ := by
  rw [mem_active_iff] at hi
  exact (Real.le_log_iff_exp_le (div_pos hp hκ)).1 (neg_le_of_abs_le hi)

/-- The poles of the fast sites exceed those of the other sites. -/
theorem pl_lt_of_fast {κ : ℝ} (hκ : 0 < κ) {i j : ι} (hpi : 0 < cfg.pl g i)
    (hpj : 0 < cfg.pl g j) (hi : i ∉ cfg.fast g κ) (hj : j ∈ cfg.fast g κ) :
    cfg.pl g i < cfg.pl g j := by
  rw [mem_fast_iff, not_lt] at hi
  rw [mem_fast_iff] at hj
  have h : Real.log (cfg.pl g i / κ) < Real.log (cfg.pl g j / κ) := lt_of_le_of_lt hi hj
  have := (Real.log_lt_log_iff (div_pos hpi hκ) (div_pos hpj hκ)).1 h
  exact (div_lt_div_iff_of_pos_right hκ).1 this

omit [Fintype ι] in
/-- `t_j ≤ 2p_j` from `|log(p_j/t_j)| ≤ 1/10`. -/
theorem t_le_two_mul_pl (hb : cfg.Basic g) {j : ι} (hp : 0 < cfg.pl g j)
    (hpc : |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10) : cfg.t j ≤ 2 * cfg.pl g j := by
  have ht := hb.t_pos j
  have h1 := (Config.le_of_abs_log_div_le hp ht hpc).1
  have he : 1 / 2 ≤ Real.exp (-(1 / 10)) := by
    have := Real.add_one_le_exp (-(1 / 10) : ℝ); linarith
  have := mul_le_mul_of_nonneg_right he ht.le
  linarith

/-! ### The fast unit disks -/

/-- A point of the fast unit disks lies, in physical units, within `1/p_j` of a fast center. -/
theorem exists_of_mem_siteDisks (hg : 0 < g) {κ : ℝ} (hκ : 0 < κ) {y : Plane}
    (hy : y ∈ siteDisks (cfg.fast g κ) (fun j => κ • cfg.x j) (fun j => cfg.pl g j / κ) 1) :
    ∃ j ∈ cfg.fast g κ, dist (κ⁻¹ • y) (cfg.x j) < 1 / cfg.pl g j := by
  simp only [siteDisks, mem_iUnion, mem_ball, exists_prop] at hy
  obtain ⟨j, hj, hy⟩ := hy
  refine ⟨j, hj, ?_⟩
  have hp := cfg.pl_pos_of_mem_fast hg hj
  rw [dist_inv_smul hκ]
  rw [one_div_div] at hy
  calc κ⁻¹ * dist y (κ • cfg.x j) < κ⁻¹ * (κ / cfg.pl g j) :=
        mul_lt_mul_of_pos_left hy (inv_pos.2 hκ)
    _ = 1 / cfg.pl g j := by field_simp

/-- **The nonfast cores vanish on the fast unit disks.** If `t_i ≤ t_j` the support of `C_i`
keeps distance `K/t_j ≥ 2/t_j ≥ 1/p_j` from `x_j`; otherwise `C_i` lies within
`e^{-β/g}/t_i ≤ 1/t_i` of `x_i`, which keeps distance `K/t_i ≥ 3/t_i` from `x_j`, while
`1/p_j < 1/p_i ≤ 2/t_i`. -/
theorem C_eq_zero_of_mem_siteDisks {c β ν c₀ : ℝ} (hg : 0 < g) (hβ : 0 < β)
    (hK : 3 ≤ Scales.K g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (hpc : ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10) {κ : ℝ} (hκ : 0 < κ) {i : ι}
    (hi : i ∉ cfg.fast g κ) {y : Plane}
    (hy : y ∈ siteDisks (cfg.fast g κ) (fun j => κ • cfg.x j) (fun j => cfg.pl g j / κ) 1) :
    cfg.C g i (κ⁻¹ • y) = 0 := by
  obtain ⟨j, hj, hdist⟩ := exists_of_mem_siteDisks cfg hg hκ hy
  by_contra hC
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hpi := Config.pl_pos hg hb hh i
  have hpj := Config.pl_pos hg hb hh j
  have hti := hb.t_pos i
  have htj := hb.t_pos j
  have h2j := t_le_two_mul_pl cfg hb hpj (hpc j)
  have h2i := t_le_two_mul_pl cfg hb hpi (hpc i)
  rcases le_total (cfg.t i) (cfg.t j) with hle | hle
  · have hs := hh.sep_core i j hij hle (κ⁻¹ • y) hC
    have h1 : 1 / cfg.pl g j ≤ 2 / cfg.t j := by
      rw [div_le_div_iff₀ hpj htj]; linarith
    have h2 : 2 / cfg.t j ≤ Scales.K g / cfg.t j :=
      div_le_div_of_nonneg_right (by linarith) htj.le
    linarith
  · have hs := hh.sep_center j i (Ne.symm hij) hle
    have hsupp := cfg.t_mul_dist_le_of_C_ne_zero hb hh i hC
    have he : Real.exp (-β / g) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
    have hzi : dist (κ⁻¹ • y) (cfg.x i) ≤ 1 / cfg.t i := by
      rw [le_div_iff₀ hti, mul_comm]; linarith
    have hlt := pl_lt_of_fast cfg hκ hpi hpj hi hj
    have h1 : 1 / cfg.pl g j ≤ 2 / cfg.t i := by
      rw [div_le_div_iff₀ hpj hti]; linarith
    have htri := dist_triangle_left (cfg.x j) (cfg.x i) (κ⁻¹ • y)
    have h3 : 3 / cfg.t i ≤ Scales.K g / cfg.t i := div_le_div_of_nonneg_right hK hti.le
    have h4 : 1 / cfg.t i + 2 / cfg.t i = 3 / cfg.t i := by ring
    linarith

/-- **The residual vanishes on the fast unit disks**: they lie in the disks `U_j`, since
`1/p_j ≤ 2/t_j ≤ K/t_j`. -/
theorem R_eq_zero_of_mem_siteDisks {c β ν c₀ : ℝ} (hg : 0 < g) (hK : 3 ≤ Scales.K g)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (hpc : ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10) {κ : ℝ} (hκ : 0 < κ) {y : Plane}
    (hy : y ∈ siteDisks (cfg.fast g κ) (fun j => κ • cfg.x j) (fun j => cfg.pl g j / κ) 1) :
    cfg.R g (κ⁻¹ • y) = 0 := by
  obtain ⟨j, hj, hdist⟩ := exists_of_mem_siteDisks cfg hg hκ hy
  have hpj := Config.pl_pos hg hb hh j
  have htj := hb.t_pos j
  have h2j := t_le_two_mul_pl cfg hb hpj (hpc j)
  refine hh.R_zero j _ ?_
  show κ⁻¹ • y ∈ ball (cfg.x j) (Scales.K g / cfg.t j)
  rw [mem_ball]
  have h1 : 1 / cfg.pl g j ≤ 2 / cfg.t j := by rw [div_le_div_iff₀ hpj htj]; linarith
  have h2 : 2 / cfg.t j ≤ Scales.K g / cfg.t j := div_le_div_of_nonneg_right (by linarith) htj.le
  linarith

/-! ### The tails in band units -/

/-- The tail of an active site in band units:
`(σ_i)_κ(y) ≤ 4e^{-1/g} a_i² e^{-10⁴ a_i|y − κx_i|} ≤ 16 e^{-1/g} e^{-100|y − κx_i|}`, since
`1/2 ≤ e^{-2d} ≤ a_i ≤ e^{2d} ≤ 2`. -/
theorem bandScale_tail_le_of_active (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ) {i : ι}
    (hp : 0 < cfg.pl g i) (hpc : |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10)
    (ha1 : 1 / 2 ≤ cfg.pl g i / κ)
    (ha2 : cfg.pl g i / κ ≤ 2) (y : Plane) :
    Config.bandScale κ (cfg.tail g i) y ≤
      16 * Real.exp (-(1 / g)) * Real.exp (-(100 * dist y (κ • cfg.x i))) := by
  set a := cfg.pl g i / κ with ha
  have h1 := cfg.tail_le_fast hb hp hpc (κ⁻¹ • y)
  rw [dist_inv_smul hκ] at h1
  have hD := dist_nonneg (x := y) (y := κ • cfg.x i)
  have e1 : (κ ^ 2)⁻¹ * cfg.pl g i ^ 2 = a ^ 2 := by rw [ha]; field_simp
  have e2 : 10 ^ 4 * cfg.pl g i * (κ⁻¹ * dist y (κ • cfg.x i)) =
      10 ^ 4 * a * dist y (κ • cfg.x i) := by rw [ha]; field_simp
  rw [e2] at h1
  have h3 : Real.exp (-(10 ^ 4 * a * dist y (κ • cfg.x i))) ≤
      Real.exp (-(100 * dist y (κ • cfg.x i))) := Real.exp_le_exp.2 (by nlinarith)
  have ha4 : a ^ 2 ≤ 4 := by nlinarith
  calc Config.bandScale κ (cfg.tail g i) y = (κ ^ 2)⁻¹ * cfg.tail g i (κ⁻¹ • y) := rfl
    _ ≤ (κ ^ 2)⁻¹ * (4 * Real.exp (-(1 / g)) * cfg.pl g i ^ 2 *
          Real.exp (-(10 ^ 4 * a * dist y (κ • cfg.x i)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * Real.exp (-(1 / g)) * a ^ 2 * Real.exp (-(10 ^ 4 * a * dist y (κ • cfg.x i))) := by
        rw [← e1]; ring
    _ ≤ 4 * Real.exp (-(1 / g)) * 4 * Real.exp (-(100 * dist y (κ • cfg.x i))) := by gcongr
    _ = 16 * Real.exp (-(1 / g)) * Real.exp (-(100 * dist y (κ • cfg.x i))) := by ring

/-- **The tails of the sites which are not fast, together**: the assigned sets are disjoint, so
at each point at most one tail is nonzero, and `(σ_i)_κ ≤ 4e^{-1/g} a_i² ≤ 16 e^{-1/g}` since
`a_i ≤ e^{2d} ≤ 2`. -/
theorem sum_bandScale_tail_le (hb : cfg.Basic g) (hd : Scales.d₀' g ≤ 1 / 10)
    (hp : ∀ j, 0 < cfg.pl g j) (hpc : ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10)
    {κ : ℝ} (hκ : 0 < κ) (s : Finset ι) (hs : ∀ i ∈ s, i ∉ cfg.fast g κ) (y : Plane) :
    ∑ i ∈ s, Config.bandScale κ (cfg.tail g i) y ≤ 16 * Real.exp (-(1 / g)) := by
  have hone : ∀ i ∈ s, Config.bandScale κ (cfg.tail g i) y ≤ 16 * Real.exp (-(1 / g)) := by
    intro i hi
    have h1 := cfg.tail_le_fast hb (hp i) (hpc i) (κ⁻¹ • y)
    have ha := (a_le_of_notMem_fast cfg hκ (hp i) (hs i hi)).trans (exp_two_mul_le_two hd)
    have ha0 : 0 ≤ cfg.pl g i / κ := (div_pos (hp i) hκ).le
    have ha4 : (cfg.pl g i / κ) ^ 2 ≤ 4 := by nlinarith
    have he : Real.exp (-(10 ^ 4 * cfg.pl g i * dist (κ⁻¹ • y) (cfg.x i))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := (hp i).le; positivity))
    have e1 : (κ ^ 2)⁻¹ * cfg.pl g i ^ 2 = (cfg.pl g i / κ) ^ 2 := by field_simp
    calc Config.bandScale κ (cfg.tail g i) y = (κ ^ 2)⁻¹ * cfg.tail g i (κ⁻¹ • y) := rfl
      _ ≤ (κ ^ 2)⁻¹ * (4 * Real.exp (-(1 / g)) * cfg.pl g i ^ 2 *
            Real.exp (-(10 ^ 4 * cfg.pl g i * dist (κ⁻¹ • y) (cfg.x i)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (κ ^ 2)⁻¹ * (4 * Real.exp (-(1 / g)) * cfg.pl g i ^ 2 * 1) := by gcongr
      _ = 4 * Real.exp (-(1 / g)) * (cfg.pl g i / κ) ^ 2 := by rw [← e1]; ring
      _ ≤ 4 * Real.exp (-(1 / g)) * 4 := by gcongr
      _ = 16 * Real.exp (-(1 / g)) := by ring
  by_cases hz : ∃ i₀ ∈ s, κ⁻¹ • y ∈ cfg.assign i₀
  · obtain ⟨i₀, hi₀, hz₀⟩ := hz
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i _ hne => ?_]
    · exact hone i₀ hi₀
    · have hzi : κ⁻¹ • y ∉ cfg.assign i := fun h =>
        Set.disjoint_left.1 (hb.assign_disj hne) h hz₀
      rw [bandScale_apply, Config.tail, indicator_of_notMem hzi, mul_zero]
  · simp only [not_exists, not_and] at hz
    rw [Finset.sum_eq_zero fun i hi => by
      rw [bandScale_apply, Config.tail, indicator_of_notMem (hz i hi), mul_zero]]
    positivity

/-! ### The band coordinates -/

/-- The band coordinate is the coordinate of the chosen native site vector. -/
theorem xi_eq {c₀ CZ β : ℝ} {κc : BandConsts} (hsv : cfg.SiteVecs g κc) (n : ℤ) (i : ι)
    (z : ℂ) (y : Plane) :
    (cfg.bandSites g c₀ CZ β n).xi κc i z y =
      (hsv i).some.ξ (z + (Real.log (bandMom g n / cfg.t i) : ℂ))
        ((cfg.t i / bandMom g n) • y - cfg.t i • cfg.x i) := by
  show nativeXi g κc.ρ κc.cξ κc.Cξ (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)
      (z + (Real.log (bandMom g n / cfg.t i) : ℂ))
      ((cfg.t i / bandMom g n) • y - cfg.t i • cfg.x i) = _
  rw [nativeXi, dite_eq_left (hsv i)]

omit [Fintype ι] in
/-- The native site disk: `x + log(κ/t)` lies in the disk of radius `ρ` about the native log pole
`log(p/t)` as soon as `|x − log(p/κ)| < ρ`. -/
theorem mem_siteDisk_nativeWell {t : ℝ} (ht : 0 < t) {xc : Plane} {C σ : Plane → ℝ}
    (hp : 0 < pole (C + σ)) {κ x ρ : ℝ} (hκ : 0 < κ)
    (hx : |x - Real.log (pole (C + σ) / κ)| < ρ) :
    ((x : ℂ) + (Real.log (κ / t) : ℂ)) ∈ siteDisk (nativeWell t xc C σ) ρ := by
  rw [siteDisk, mem_ball, nativeWell, ← OneSiteBasic.rescale_add, pole_rescale ht,
    ← Complex.ofReal_add, Complex.dist_of_im_eq (by rw [Complex.ofReal_im, Complex.ofReal_im]),
    Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq]
  have e : x + Real.log (κ / t) - Real.log (t⁻¹ * pole (C + σ)) =
      x - Real.log (pole (C + σ) / κ) := by
    rw [Real.log_div hκ.ne' ht.ne', Real.log_mul (inv_ne_zero ht.ne') hp.ne', Real.log_inv,
      Real.log_div hp.ne' hκ.ne']
    ring
  rwa [e]

/-- **The band coordinates of the active sites** at a point `x` with `|x| ≤ (11/20) d`: the
point `x + log(κ/t_i)` lies in the native site disk, since `|x − z_i| ≤ (51/20) d < ρ`; hence
the coordinate is measurable, bounded by `C_ξ`, and real (it commutes with conjugation). -/
theorem xi_facts {c β ν c₀ CZ : ℝ} {κc : BandConsts} (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (hρ : 3 * Scales.d₀' g ≤ κc.ρ) (n : ℤ)
    {x : ℝ} (hx : x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g)) {i : ι}
    (hi : i ∈ cfg.active g (bandMom g n)) :
    Measurable ((cfg.bandSites g c₀ CZ β n).xi κc i x) ∧
      (∀ y, ‖(cfg.bandSites g c₀ CZ β n).xi κc i x y‖ ≤ κc.Cξ) ∧
      ∀ y, ((cfg.bandSites g c₀ CZ β n).xi κc i x y).im = 0 := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have ht := hb.t_pos i
  have hd0 := Scales.d₀'_pos hg
  have hz : ((x : ℂ) + (Real.log (bandMom g n / cfg.t i) : ℂ)) ∈
      siteDisk (nativeWell (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) κc.ρ := by
    refine mem_siteDisk_nativeWell ht (Config.pl_pos hg hb hh i) hκ ?_
    have hm : Real.log (pole (cfg.C g i + cfg.tail g i) / bandMom g n) =
        cfg.mark g (bandMom g n) i := rfl
    rw [hm]
    rw [mem_active_iff] at hi
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hm1, hm2⟩ := abs_le.1 hi
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · have e : (cfg.bandSites g c₀ CZ β n).xi κc i x = fun y =>
        (hsv i).some.ξ ((x : ℂ) + (Real.log (bandMom g n / cfg.t i) : ℂ))
          ((cfg.t i / bandMom g n) • y - cfg.t i • cfg.x i) :=
      funext (xi_eq cfg hsv n i x)
    rw [e]
    exact ((hsv i).some.measurable _).comp ((measurable_const_smul _).sub_const _)
  · rw [xi_eq cfg hsv n i]
    exact (hsv i).some.bound _ hz _
  · rw [xi_eq cfg hsv n i]
    have h := (hsv i).some.conj_eq _ hz ((cfg.t i / bandMom g n) • y - cfg.t i • cfg.x i)
    rw [map_add, Complex.conj_ofReal, Complex.conj_ofReal] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith

/-! ### Form bounds by pointwise domination -/

omit [Fintype ι] in
/-- **Form bounds by pointwise domination.** If `0 ≤ P_i ≤ Q_i + T_i` on `s` with `P_i`
measurable and bounded, `Σ_{i ∈ s} T_i ≤ E` pointwise and `∫ (Σ_{i ∈ s} Q_i) φ² ≤ A ‖φ‖²`, then
`Σ_{i ∈ s} ∫ P_i φ² ≤ (4A + 4E) ⟨φ, φ⟩_k` for `k ≥ 1/2`. -/
theorem sum_integral_le {k A E : ℝ} (hk : 1 / 2 ≤ k) (hA : 0 ≤ A) (hE : 0 ≤ E) (s : Finset ι)
    {P Q T : ι → Plane → ℝ} (hPm : ∀ i ∈ s, Measurable (P i)) (hP0 : ∀ i ∈ s, ∀ y, 0 ≤ P i y)
    {B : ℝ} (hPB : ∀ i ∈ s, ∀ y, P i y ≤ B) (hPQT : ∀ i ∈ s, ∀ y, P i y ≤ Q i y + T i y)
    (hTE : ∀ y, ∑ i ∈ s, T i y ≤ E) (φ : H1)
    (hQi : Integrable fun y => (∑ i ∈ s, Q i y) * toL2 φ y ^ 2)
    (hQ : ∫ y, (∑ i ∈ s, Q i y) * toL2 φ y ^ 2 ≤ A * ‖φ‖ ^ 2) :
    ∑ i ∈ s, ∫ y, P i y * toL2 φ y ^ 2 ≤ (4 * A + 4 * E) * innerU k φ φ := by
  have hPi : ∀ i ∈ s, Integrable fun y => P i y * toL2 φ y ^ 2 := fun i hi =>
    integrable_mul_sq (hPm i hi) (hP0 i hi) (hPB i hi) (toL2 φ)
  rw [← integral_finsetSum s hPi]
  have hpt : ∀ y, ∑ i ∈ s, P i y * toL2 φ y ^ 2 ≤
      (∑ i ∈ s, Q i y) * toL2 φ y ^ 2 + E * toL2 φ y ^ 2 := by
    intro y
    have h1 : ∑ i ∈ s, P i y ≤ ∑ i ∈ s, Q i y + E :=
      calc ∑ i ∈ s, P i y ≤ ∑ i ∈ s, (Q i y + T i y) := Finset.sum_le_sum fun i hi => hPQT i hi y
        _ = ∑ i ∈ s, Q i y + ∑ i ∈ s, T i y := Finset.sum_add_distrib
        _ ≤ ∑ i ∈ s, Q i y + E := by linarith [hTE y]
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hE2 := (integrable_sq (toL2 φ)).const_mul E
  have hR : Integrable fun y => (∑ i ∈ s, Q i y) * toL2 φ y ^ 2 + E * toL2 φ y ^ 2 :=
    hQi.add hE2
  have hint := integral_mono (integrable_finsetSum s hPi) hR hpt
  rw [integral_add hQi hE2, integral_const_mul, integral_sq] at hint
  have h1 := norm_sq_le_innerU hk φ
  have h2 := norm_toL2_sq_le_innerU hk φ
  have h3 : A * ‖φ‖ ^ 2 ≤ A * (4 * innerU k φ φ) := mul_le_mul_of_nonneg_left h1 hA
  have h4 : E * ‖toL2 φ‖ ^ 2 ≤ E * (4 * innerU k φ φ) := mul_le_mul_of_nonneg_left h2 hE
  linarith

/-- `⟨φ, φ⟩_k ≥ ‖φ‖²_{H¹}/4 ≥ 0` for `k ≥ 1/2`. -/
theorem innerU_self_nonneg {k : ℝ} (hk : 1 / 2 ≤ k) (φ : H1) : 0 ≤ innerU k φ φ := by
  have h1 := norm_sq_le_innerU hk φ
  have h2 : 0 ≤ ‖φ‖ ^ 2 := sq_nonneg _
  linarith

/-! ### The wells on and off the fast unit disks -/

omit [Fintype ι] in
theorem Y_nonneg (hb : cfg.Basic g) (i : ι) (y : Plane) : 0 ≤ cfg.Y g i y :=
  add_nonneg (cfg.C_nonneg g i y) (cfg.tail_nonneg g hb.V_nonneg i y)

omit [Fintype ι] in
/-- In band units `Y_i = C_i + σ_i`. -/
theorem bandScale_Y (κ : ℝ) (i : ι) (y : Plane) :
    Config.bandScale κ (cfg.Y g i) y =
      Config.bandScale κ (cfg.C g i) y + Config.bandScale κ (cfg.tail g i) y :=
  mul_add _ _ _

omit [Fintype ι] in
/-- A restricted well in band units is bounded by `κ^{-2} sup V`. -/
theorem indicator_bandScale_Y_le (hb : cfg.Basic g) {B : ℝ} (hB : ∀ y, cfg.V y ≤ B) (κ : ℝ)
    (s : Set Plane) (i : ι) (y : Plane) :
    s.indicator (Config.bandScale κ (cfg.Y g i)) y ≤ (κ ^ 2)⁻¹ * B :=
  (Set.indicator_le_self' (fun z _ => bandScale_nonneg κ (Y_nonneg cfg hb i) z) y).trans
    (mul_le_mul_of_nonneg_left ((cfg.Y_le_V g hb.V_nonneg i _).trans (hB _))
      (inv_nonneg.2 (sq_nonneg κ)))

omit [Fintype ι] in
theorem indicator_bandScale_Y_nonneg (hb : cfg.Basic g) (κ : ℝ) (s : Set Plane) (i : ι)
    (y : Plane) : 0 ≤ s.indicator (Config.bandScale κ (cfg.Y g i)) y :=
  Set.indicator_nonneg (fun z _ => bandScale_nonneg κ (Y_nonneg cfg hb i) z) y

theorem measurable_indicator_bandScale_Y (hb : cfg.Basic g) (κ : ℝ) {s : Set Plane}
    (hs : MeasurableSet s) (i : ι) : Measurable (s.indicator (Config.bandScale κ (cfg.Y g i))) :=
  (measurable_bandScale κ (cfg.measurable_Y g hb i)).indicator hs

/-! ### The inner pieces and the fast weight -/

/-- The inner pieces of the sites which are not very fast, in band units, form `D_m`. -/
theorem midPiece_eq {c₀ CZ β : ℝ} (n : ℤ) :
    (cfg.bandSites g c₀ CZ β n).midPiece = cfg.innerMidBand g n := by
  have hF : (Finset.univ.filter fun j => j ∉ (cfg.bandSites g c₀ CZ β n).veryFast) =
      Finset.univ.filter (fun j => cfg.pl g j / bandMom g n ≤ 100 * Scales.K g) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter, BandSites.veryFast, Finset.mem_filter, not_and,
      not_lt]
    exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  funext y
  rw [BandSites.midPiece, hF]
  simp only [BandSites.bs, Config.bandScale, Config.innerMidBand, Config.innerMid, rescale,
    zero_add, inv_pow]
  rfl

omit [Fintype ι] in
/-- The fast weight in band units is `g Σ_{j ∈ F} μ̂_j⁰` over the retained fast sites. -/
theorem qb_eq (S : BandSites ι) (hκ : 0 < S.κ) (y : Plane) :
    S.qb y = S.g * ∑ j ∈ S.fast \ S.omitted, dens (S.bs (S.C j)) y := by
  simp only [BandSites.qb, BandSites.bs, bandScale_apply, fastWeight, dens_bandScale hκ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### One band -/

/-- **The geometric facts of one band.** For a configuration with (i)–(iii) and site vectors,
in the band `n` at a point `|x| ≤ (11/20) d`, under explicit smallness conditions on `γ` and the
form bounds of the nonfast cores (`nonfastCore_form`, constant `C₁`) and of `D_m`
(`innerMid_form`, rate `c₁`), all the fields of `SquaresGeom` hold with
`B_c = (4C₁ + 64)/γ`, `B_t = e^{-1/(2γ)}` and `B_m = e^{-(c₁/2)J}`. -/
theorem squaresGeom_band {c β ν c₀ CZ C₁ c₁ : ℝ} {κc : BandConsts} (hβ : 0 < β)
    (hν2 : ν ≤ 1 / 2) (hC₁ : 0 < C₁) (hg : 0 < g) (hg1 : g ≤ 1) (hK : 3 ≤ Scales.K g)
    (hd : Scales.d₀' g ≤ 1 / 10) (hdρ : 3 * Scales.d₀' g ≤ κc.ρ)
    (hε : Real.exp (-(c * Scales.J g)) ≤ 1 / 10)
    (h64 : 64 * Real.exp (-(1 / g)) ≤ Real.exp (-(1 / (2 * g))))
    (h4 : 4 * Real.exp (-(c₁ * Scales.J g)) ≤ Real.exp (-(c₁ / 2 * Scales.J g)))
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) (hsv : cfg.SiteVecs g κc) (n : ℤ)
    (hNF : ∀ w : H1,
      Integrable (fun y => (∑ j ∈ Finset.univ.filter (fun j => j ∉ cfg.fast g (bandMom g n)),
          Config.bandScale (bandMom g n) (cfg.C g j) y) * toL2 w y ^ 2) ∧
      ∫ y, (∑ j ∈ Finset.univ.filter (fun j => j ∉ cfg.fast g (bandMom g n)),
          Config.bandScale (bandMom g n) (cfg.C g j) y) * toL2 w y ^ 2 ≤ C₁ / g * ‖w‖ ^ 2)
    (hIM : ∀ w : H1, Integrable (fun y => cfg.innerMidBand g n y * toL2 w y ^ 2) ∧
      ∫ y, cfg.innerMidBand g n y * toL2 w y ^ 2 ≤ Real.exp (-(c₁ * Scales.J g)) * ‖w‖ ^ 2)
    {x : ℝ} (hx : x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g)) :
    (cfg.bandSites g c₀ CZ β n).SquaresGeom κc x ((4 * C₁ + 64) / g)
      (Real.exp (-(1 / (2 * g)))) (Real.exp (-(c₁ / 2 * Scales.J g))) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hd0 := Scales.d₀'_pos hg
  have hp : ∀ j, 0 < cfg.pl g j := fun j => Config.pl_pos hg hb hh j
  have hpc : ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10 := fun j =>
    (hh.pole_close j).trans hε
  have hk : 1 / 2 ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith [hx.1]
  obtain ⟨B, hB⟩ := hb.V_bdd
  have hVB : ∀ y, cfg.V y ≤ B := fun y => hB ⟨y, rfl⟩
  have hpart : (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow =
      Finset.univ.filter fun i => i ∉ (cfg.bandSites g c₀ CZ β n).fast := by
    ext i
    have ha : i ∈ (cfg.bandSites g c₀ CZ β n).active ↔
        |cfg.mark g (bandMom g n) i| ≤ 2 * Scales.d₀' g := mem_active_iff cfg
    have hs : i ∈ (cfg.bandSites g c₀ CZ β n).slow ↔ cfg.IsSlow g (bandMom g n) i :=
      ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    have hf : i ∈ (cfg.bandSites g c₀ CZ β n).fast ↔
        2 * Scales.d₀' g < cfg.mark g (bandMom g n) i := mem_fast_iff cfg
    rw [Finset.mem_union, Finset.mem_filter, ha, hs, hf, not_lt]
    simp only [Finset.mem_univ, true_and]
    show _ ∨ cfg.mark g (bandMom g n) i < -(2 * Scales.d₀' g) ↔ _
    constructor
    · rintro (h | h)
      · exact (le_abs_self _).trans h
      · linarith
    · intro h
      by_cases h' : cfg.mark g (bandMom g n) i < -(2 * Scales.d₀' g)
      · exact Or.inr h'
      · exact Or.inl (abs_le.2 ⟨by linarith, h⟩)
  have hnf : ∀ i ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow,
      i ∉ cfg.fast g (bandMom g n) := by
    intro i hi
    rw [hpart] at hi
    exact (Finset.mem_filter.1 hi).2
  have hUb : MeasurableSet (cfg.bandSites g c₀ CZ β n).Ub := measurableSet_siteDisks _ _ _ _
  have hU := innerU_self_nonneg hk
  refine
    { part := hpart
      disj := ?_
      core_int := fun j _ => integrable_bandScale hκ (cfg.integrable_C hb j)
      core_mass_le := fun j _ => ?_
      core_zero := fun i hi y hy => ?_
      res_zero := fun y hy => ?_
      act_tail := fun i hi y _ => ?_
      act_mass := fun i hi => ?_
      act_int := fun i _ =>
        integrable_bandScale hκ ((cfg.integrable_C hb i).add (cfg.integrable_tail hb i))
      xi_meas := fun i hi => (xi_facts cfg hg hb hh hsv hdρ n hx hi).1
      xi_le := fun i hi => (xi_facts cfg hg hb hh hsv hdρ n hx hi).2.1
      xi_real := fun i hi => (xi_facts cfg hg hb hh hsv hdρ n hx hi).2.2
      form_off := fun φ => ?_
      form_on := fun φ => ?_
      form_mid := fun φ => ?_
      qb_le := fun y => ?_
      qb_nonneg := fun y => ?_ }
  · rw [Finset.disjoint_left]
    intro i hia his
    have h1 : i ∈ cfg.active g (bandMom g n) := hia
    have h2 : cfg.IsSlow g (bandMom g n) i := (Finset.mem_filter.1 his).2
    rw [mem_active_iff] at h1
    have h3 : cfg.mark g (bandMom g n) i < -(2 * Scales.d₀' g) := h2
    linarith [neg_abs_le (cfg.mark g (bandMom g n) i)]
  · show mass (Config.bandScale (bandMom g n) (cfg.C g j)) ≤ 6 * Real.pi * g
    rw [mass_bandScale hκ]
    have h1 := (hh.template j).abs_mass_sub_le
    rw [mass_rescale (hb.t_pos j)] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := mul_le_mul_of_nonneg_right hν2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) hg.le)
    linarith
  · show Config.bandScale (bandMom g n) (cfg.C g i) y = 0
    rw [bandScale_apply, C_eq_zero_of_mem_siteDisks cfg hg hβ hK hb hh hpc hκ hi hy, mul_zero]
  · show Config.bandScale (bandMom g n) (cfg.R g) y = 0
    rw [bandScale_apply, R_eq_zero_of_mem_siteDisks cfg hg hK hb hh hpc hκ hy, mul_zero]
  · have ha1 : 1 / 2 ≤ cfg.pl g i / bandMom g n :=
      (half_le_exp_neg_two_mul hd).trans (le_a_of_mem_active cfg hκ (hp i) hi)
    have ha2 : cfg.pl g i / bandMom g n ≤ 2 :=
      (a_le_of_notMem_fast cfg hκ (hp i) (notMem_fast_of_mem_active cfg hi)).trans
        (exp_two_mul_le_two hd)
    exact bandScale_tail_le_of_active cfg hb hκ (hp i) (hpc i) ha1 ha2 y
  · show 2 * Real.pi * g ≤ mass (Config.bandScale (bandMom g n) (cfg.Y g i))
    rw [mass_bandScale hκ]
    have h1 := cfg.mass_C_ge hb hh i
    have h2 := cfg.mass_C_le_mass_Y hb i
    have h3 := mul_le_mul_of_nonneg_left hν2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) hg.le)
    linarith
  · obtain ⟨hQi, hQ⟩ := hNF φ
    have key := sum_integral_le (k := Real.exp x) (A := C₁ / g)
      (E := 16 * Real.exp (-(1 / g))) hk (div_pos hC₁ hg).le (by positivity)
      ((cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow)
      (P := fun i => (cfg.bandSites g c₀ CZ β n).offPiece i)
      (Q := fun i => Config.bandScale (bandMom g n) (cfg.C g i))
      (T := fun i => Config.bandScale (bandMom g n) (cfg.tail g i))
      (fun i _ => measurable_indicator_bandScale_Y cfg hb _ hUb.compl i)
      (fun i _ y => indicator_bandScale_Y_nonneg cfg hb _ _ i y)
      (fun i _ y => indicator_bandScale_Y_le cfg hb hVB _ _ i y)
      (fun i _ y => (Set.indicator_le_self' (fun z _ =>
        bandScale_nonneg _ (Y_nonneg cfg hb i) z) y).trans_eq (bandScale_Y cfg _ i y))
      (fun y => sum_bandScale_tail_le cfg hb hd hp hpc hκ _ hnf y) φ
      (by rw [hpart]; exact hQi) (by rw [hpart]; exact hQ)
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (hU φ))
    have he1 : Real.exp (-(1 / g)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := one_div_pos.2 hg; linarith)
    have hg1' : 1 ≤ 1 / g := by rw [le_div_iff₀ hg]; linarith
    have e : (4 * C₁ + 64) / g = 4 * (C₁ / g) + 64 * (1 / g) := by ring
    rw [e]
    linarith
  · refine (sum_integral_le (k := Real.exp x) (A := 0)
      (E := 16 * Real.exp (-(1 / g))) hk le_rfl (by positivity)
      ((cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow)
      (P := fun i => (cfg.bandSites g c₀ CZ β n).onPiece i)
      (Q := fun _ _ => 0)
      (T := fun i => Config.bandScale (bandMom g n) (cfg.tail g i))
      (fun i _ => measurable_indicator_bandScale_Y cfg hb _ hUb i)
      (fun i _ y => indicator_bandScale_Y_nonneg cfg hb _ _ i y)
      (fun i _ y => indicator_bandScale_Y_le cfg hb hVB _ _ i y)
      (fun i hi y => ?_)
      (fun y => sum_bandScale_tail_le cfg hb hd hp hpc hκ _ hnf y) φ
      (by simp) (by simp)).trans (mul_le_mul_of_nonneg_right ?_ (hU φ))
    · show (cfg.bandSites g c₀ CZ β n).Ub.indicator
        (Config.bandScale (bandMom g n) (cfg.Y g i)) y ≤
          0 + Config.bandScale (bandMom g n) (cfg.tail g i) y
      by_cases hy : y ∈ (cfg.bandSites g c₀ CZ β n).Ub
      · rw [Set.indicator_of_mem hy, bandScale_Y, bandScale_apply (W := cfg.C g i),
          C_eq_zero_of_mem_siteDisks cfg hg hβ hK hb hh hpc hκ (hnf i hi) hy, mul_zero]
      · rw [Set.indicator_of_notMem hy, zero_add]
        exact bandScale_nonneg _ (cfg.tail_nonneg g hb.V_nonneg i) y
    · linarith
  · obtain ⟨-, hle⟩ := hIM φ
    rw [midPiece_eq cfg n]
    have h1 := norm_sq_le_innerU hk φ
    have h2 : Real.exp (-(c₁ * Scales.J g)) * ‖φ‖ ^ 2 ≤
        Real.exp (-(c₁ * Scales.J g)) * (4 * innerU (Real.exp x) φ φ) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_right h4 (hU φ)
    linarith
  · rw [qb_eq (cfg.bandSites g c₀ CZ β n) hκ y]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun j _ _ => dens_nonneg (bandScale_nonneg (bandMom g n) (cfg.C_nonneg g j)) y) hg.le
  · rw [qb_eq (cfg.bandSites g c₀ CZ β n) hκ y]
    exact mul_nonneg hg.le (Finset.sum_nonneg fun j _ =>
      dens_nonneg (bandScale_nonneg (bandMom g n) (cfg.C_nonneg g j)) y)

end Squares.Geometry

open Squares.Geometry in
/-- **The geometric facts of the bands** (`Config.SquaresGeomStatement`): with
`C = 4C₁ + 64` from the form bound of the nonfast cores and `c'' = c₁/2` from that of `D_m`,
eventually in `γ` every band of every configuration satisfies `SquaresGeom` (`squaresGeom_band`):
eventually `γ ≤ 1`, `K ≥ 3`, `d ≤ min(1/10, ρ/3)`, `e^{-cJ} ≤ 1/10`, `e^{-(c₁/2)J} ≤ 1/4` and
`e^{-1/(2γ)} ≤ 1/64`. -/
theorem Config.squaresGeom : Config.SquaresGeomStatement := by
  intro c β ν hc hβ hν hν2 κc hρ _ _ c₀ _
  obtain ⟨C₁, hC₁, hNF⟩ := nonfastCore_form c β ν c₀ hc hβ hν hν2
  obtain ⟨c₁, hc₁, hIM⟩ := innerMid_form c hc
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ min (1 / 10) (κc.ρ / 3) := by
    have h := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (lt_min (by norm_num) (div_pos hρ (by norm_num))))
  have hε : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c * Scales.J g)) ≤ 1 / 10 :=
    (tendsto_exp_neg_J hc).eventually (ge_mem_nhds (by norm_num))
  have hJ4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c₁ / 2 * Scales.J g)) ≤ 1 / 4 :=
    (tendsto_exp_neg_J (half_pos hc₁)).eventually (ge_mem_nhds (by norm_num))
  have h64 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(1 / (2 * g))) ≤ 1 / 64 := by
    have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))).mono fun g hg => ?_
    have e : 1 / (2 * g) = 1 / 2 * g⁻¹ := by ring
    rw [e]
    exact hg
  refine ⟨4 * C₁ + 64, c₁ / 2, by linarith, half_pos hc₁, ?_⟩
  filter_upwards [hNF, hIM β ν c₀, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    Scales.tendsto_K.eventually_ge_atTop 3, hd, hε, hJ4, h64]
    with g hNFg hIMg hg hK hdg hεg hJ4g h64g
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb hh hsv CZ n x hx
  have hexp1 : Real.exp (-(1 / g)) =
      Real.exp (-(1 / (2 * g))) * Real.exp (-(1 / (2 * g))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(c₁ * Scales.J g)) =
      Real.exp (-(c₁ / 2 * Scales.J g)) * Real.exp (-(c₁ / 2 * Scales.J g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hu1 := (Real.exp_pos (-(1 / (2 * g)))).le
  have hu2 := (Real.exp_pos (-(c₁ / 2 * Scales.J g))).le
  have hdρ : 3 * Scales.d₀' g ≤ κc.ρ := by
    have := hdg.trans (min_le_right _ _)
    linarith
  exact squaresGeom_band cfg hβ hν2 hC₁ hg0 hg1.le hK (hdg.trans (min_le_left _ _)) hdρ hεg
    (by rw [hexp1]; nlinarith) (by rw [hexp2]; nlinarith) hb hh hsv n (hNFg ι cfg hb hh n)
    (hIMg ι cfg hb hh n) hx

end LTSmallExp.Comparison
