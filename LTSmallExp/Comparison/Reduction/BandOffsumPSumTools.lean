import LTSmallExp.Comparison.Reduction.BandOffsumPBand
import LTSmallExp.Comparison.Reduction.BandOffsumPPair
import LTSmallExp.Comparison.Reduction.BandOffsumSumTools
import LTSmallExp.Comparison.Reduction.BandOffsumPairPart

/-!
# Section 10: (offsum), the slow receivers summed over the bands (lines 1737–1775)

The band term of `PᵀP` is at most `3H`, `H = Σ_k Σ_{j slow} 4π² ∫ μ_j ℓ_k²`, with the envelope
`ℓ_k(y) = C' L(e^{−d}κ|y − x_k|)` (`BandSites.SlowBandHyp.offP_le`). Over the bands
`κ_n = e^{dn}`: a site is active (`|log(p_i/κ_n)| ≤ 2d`) in at most five bands, in each of them
`κ_n^r ≤ 2p_i^r`, and if `i` is active and `j` is slow (`log(p_j/κ_n) < −2d`), then `p_j < p_i`
and `e^{−d}κ_n ≥ q_ij = max(e^{−3d}p_i, e^d p_j)`, so `L(e^{−d}κ_n|y − x_i|) ≤ L(q_ij|y − x_i|)`.
Hence `Σ_n κ_n^r · 3H_n ≤ 30 (2π)² C'² Σ_j ∫ μ_j Γ_j`, `Γ_j = OffsumP.recvWeight` with `t = p`.

* `OffsumPBands.exp_band_le`: `κ_n^r ≤ 2p_i^r` for `e^{2dr} ≤ 2`.
* `OffsumPBands.lt_of_band`, `OffsumPBands.max_le_of_band`: `p_j < p_i` and `q_ij ≤ e^{−d}κ`.
* `OffsumPBands.envH_slowEnv_eq`: `H` as a sum over the active sites.
* `OffsumPBands.band_le`: the bound of one band by the sender weights `W_i` (`sendW`).
* `OffsumPBands.sum_band_le`: each site is counted in at most five bands.
* `OffsumPBands.sum_sendW_eq`: `Σ_i W_i = Σ_j ∫ μ_j Γ_j`.
* `OffsumPBands.tsum_envH_le`: the sum over the bands of a family of bands with common poles,
  centers and wells (for configurations: `Config.bandSum_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumPBands

/-- A slow site is slower than an active one: `p_j < p_i`. -/
theorem lt_of_band {d κ p q : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hq : 0 < q)
    (hi : |Real.log (p / κ)| ≤ 2 * d) (hj : Real.log (q / κ) < -(2 * d)) : q < p := by
  have h : Real.log (q / κ) < Real.log (p / κ) := by linarith [(abs_le.1 hi).1]
  exact (div_lt_div_iff_of_pos_right hκ).1
    ((Real.log_lt_log_iff (div_pos hq hκ) (div_pos hp hκ)).1 h)

/-- `q_ij = max(e^{−3d}p_i, e^d p_j) ≤ e^{−d}κ` for `i` active and `j` slow in the band `κ`. -/
theorem max_le_of_band {d κ p q : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hq : 0 < q)
    (hi : |Real.log (p / κ)| ≤ 2 * d) (hj : Real.log (q / κ) < -(2 * d)) :
    max (Real.exp (-(3 * d)) * p) (Real.exp d * q) ≤ Real.exp (-d) * κ := by
  refine max_le ?_ ?_
  · have h1 : p / κ ≤ Real.exp (2 * d) :=
      (Real.log_le_iff_le_exp (div_pos hp hκ)).1 (abs_le.1 hi).2
    have h2 : p ≤ Real.exp (2 * d) * κ := (div_le_iff₀ hκ).1 h1
    calc Real.exp (-(3 * d)) * p ≤ Real.exp (-(3 * d)) * (Real.exp (2 * d) * κ) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-(3 * d) + 2 * d) * κ := by rw [Real.exp_add]; ring
      _ = Real.exp (-d) * κ := by rw [show -(3 * d) + 2 * d = -d by ring]
  · have h1 : q / κ < Real.exp (-(2 * d)) := (Real.log_lt_iff_lt_exp (div_pos hq hκ)).1 hj
    have h2 : q ≤ Real.exp (-(2 * d)) * κ := ((div_lt_iff₀ hκ).1 h1).le
    calc Real.exp d * q ≤ Real.exp d * (Real.exp (-(2 * d)) * κ) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (d + -(2 * d)) * κ := by rw [Real.exp_add]; ring
      _ = Real.exp (-d) * κ := by rw [show d + -(2 * d) = -d by ring]

/-- `e^{r dn} ≤ 2p^r` when `|log p − dn| ≤ 2d`, `0 ≤ r` and `e^{2dr} ≤ 2`. -/
theorem exp_band_le {r d p : ℝ} (hr : 0 ≤ r) (hr2 : Real.exp (2 * d * r) ≤ 2) (hp : 0 < p)
    {n : ℤ} (hn : |Real.log p - d * n| ≤ 2 * d) : Real.exp (r * (d * n)) ≤ 2 * p ^ r := by
  rw [Real.rpow_def_of_pos hp]
  have h1 : r * (d * n) ≤ Real.log p * r + 2 * d * r := by
    have h := mul_le_mul_of_nonneg_left
      (show d * n ≤ Real.log p + 2 * d by linarith [(abs_le.1 hn).1]) hr
    linarith
  calc Real.exp (r * (d * n)) ≤ Real.exp (Real.log p * r + 2 * d * r) := Real.exp_le_exp.2 h1
    _ = Real.exp (2 * d * r) * Real.exp (Real.log p * r) := by rw [Real.exp_add, mul_comm]
    _ ≤ 2 * Real.exp (Real.log p * r) := mul_le_mul_of_nonneg_right hr2 (Real.exp_pos _).le

theorem Lfun_sq_le_one {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 ≤ 1 := by
  have h1 : Lfun v ≤ 1 := by
    unfold Lfun
    rw [div_le_one (Real.sqrt_pos.2 (by linarith))]
    calc Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      _ ≤ Real.sqrt (1 + v) := Real.one_le_sqrt.2 (by linarith)
  exact pow_le_one₀ (Lfun_nonneg v) h1

theorem integrable_dens_mul_Lfun_sq {W : Plane → ℝ} (hW : Integrable (dens W)) {a : ℝ}
    (ha : 0 ≤ a) (z : Plane) : Integrable fun y => dens W y * Lfun (a * dist y z) ^ 2 := by
  refine hW.mul_bdd (c := 1) ?_ (Eventually.of_forall fun y => ?_)
  · have : Measurable fun y : Plane => Lfun (a * dist y z) ^ 2 := by
      unfold Lfun
      fun_prop
    exact this.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Lfun_sq_le_one (mul_nonneg ha dist_nonneg)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- `H = Σ_{i active} Σ_{j slow} 4π² ∫ μ_j (C' L(e^{−d}κ|y − x_i|))²`. -/
theorem envH_slowEnv_eq (S : BandSites ι) (C' d : ℝ) :
    S.envH (S.slowEnv C' d) = ∑ i ∈ S.active, ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
      ∫ y, dens (S.Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (S.x i)))) ^ 2 :=
  OffsumPair.sum_site S fun i => ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
    ∫ y, dens (S.Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (S.x i)))) ^ 2

open Classical in
/-- The sender weight `W_i = Σ_{p_j < p_i} p_i^r ∫ μ_j L(q_ij|y − x_i|)²`,
`q_ij = max(e^{−3d}p_i, e^d p_j)`. -/
def sendW (g d : ℝ) (pl : ι → ℝ) (x : ι → Plane) (Y : ι → Plane → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => pl j < pl i), pl i ^ r g *
    ∫ y, dens (Y j) y * Lfun (max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) *
      dist y (x i)) ^ 2

theorem sendW_nonneg {g d : ℝ} {pl : ι → ℝ} (hpos : ∀ i, 0 < pl i) (x : ι → Plane)
    {Y : ι → Plane → ℝ} (hY0 : ∀ j y, 0 ≤ dens (Y j) y) (i : ι) : 0 ≤ sendW g d pl x Y i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hpos i).le _)
    (integral_nonneg fun y => mul_nonneg (hY0 j y) (sq_nonneg _))

open Classical in
/-- **One band**: `κ^r · 3H ≤ Σ_{i active} 6 (2π)² C'² W_i` for the band `κ = e^{dn}`. -/
theorem band_le {g d C' : ℝ} (hr : 0 ≤ r g) (hr2 : Real.exp (2 * d * r g) ≤ 2) (S : BandSites ι) (n : ℤ)
    (pl : ι → ℝ) (x : ι → Plane) (Y : ι → Plane → ℝ) (hpos : ∀ i, 0 < pl i)
    (hκ : S.κ = Real.exp (d * n)) (hx : S.x = x) (hY : S.Y = Y)
    (hact : ∀ i ∈ S.active, |Real.log (pl i / S.κ)| ≤ 2 * d)
    (hslow : ∀ j ∈ S.slow, Real.log (pl j / S.κ) < -(2 * d))
    (hY0 : ∀ j y, 0 ≤ dens (Y j) y) (hYi : ∀ j, Integrable (dens (Y j))) :
    Real.exp (r g * (d * n)) * (3 * S.envH (S.slowEnv C' d)) ≤
      ∑ i ∈ S.active, 6 * (2 * Real.pi) ^ 2 * C' ^ 2 * sendW g d pl x Y i := by
  have hκ0 : 0 < S.κ := by rw [hκ]; exact Real.exp_pos _
  rw [envH_slowEnv_eq, hY, hx]
  have e1 : Real.exp (r g * (d * n)) * (3 * ∑ i ∈ S.active, ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
      ∫ y, dens (Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (x i)))) ^ 2) =
      ∑ i ∈ S.active, Real.exp (r g * (d * n)) * (3 * ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
        ∫ y, dens (Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (x i)))) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [e1]
  refine Finset.sum_le_sum fun i hi => ?_
  have he : Real.exp (r g * (d * n)) ≤ 2 * pl i ^ r g := by
    refine exp_band_le hr hr2 (hpos i) ?_
    have h := hact i hi
    rwa [hκ, Real.log_div (hpos i).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have hterm : ∀ j ∈ S.slow, (2 * Real.pi) ^ 2 *
      ∫ y, dens (Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (x i)))) ^ 2 ≤
      (2 * Real.pi) ^ 2 * C' ^ 2 * ∫ y, dens (Y j) y *
        Lfun (max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) * dist y (x i)) ^ 2 := by
    intro j hj
    have hqle := max_le_of_band hκ0 (hpos i) (hpos j) (hact i hi) (hslow j hj)
    have hq0 : 0 ≤ max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) :=
      le_max_of_le_left (mul_nonneg (Real.exp_pos _).le (hpos i).le)
    have e : ∫ y, dens (Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (x i)))) ^ 2 =
        C' ^ 2 * ∫ y, dens (Y j) y * Lfun (Real.exp (-d) * (S.κ * dist y (x i))) ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by positivity)
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun y => mul_nonneg (hY0 j y) (sq_nonneg _))
      (integrable_dens_mul_Lfun_sq (hYi j) hq0 (x i)) (Eventually.of_forall fun y => ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lfun_nonneg _)
      (Lfun_le_of_le (mul_nonneg hq0 dist_nonneg) ?_) 2) (hY0 j y)
    calc max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) * dist y (x i)
        ≤ Real.exp (-d) * S.κ * dist y (x i) := mul_le_mul_of_nonneg_right hqle dist_nonneg
      _ = Real.exp (-d) * (S.κ * dist y (x i)) := mul_assoc _ _ _
  have hsub : S.slow ⊆ Finset.univ.filter (fun j => pl j < pl i) := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      lt_of_band hκ0 (hpos i) (hpos j) (hact i hi) (hslow j hj)⟩
  have hsum : ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
      ∫ y, dens (Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (x i)))) ^ 2 ≤
      (2 * Real.pi) ^ 2 * C' ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => pl j < pl i),
        ∫ y, dens (Y j) y *
          Lfun (max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) * dist y (x i)) ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun j _ _ => mul_nonneg (by positivity)
        (integral_nonneg fun y => mul_nonneg (hY0 j y) (sq_nonneg _)))
  calc Real.exp (r g * (d * n)) * (3 * ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
        ∫ y, dens (Y j) y * (C' * Lfun (Real.exp (-d) * (S.κ * dist y (x i)))) ^ 2)
      ≤ 2 * pl i ^ r g * (3 * ((2 * Real.pi) ^ 2 * C' ^ 2 *
          ∑ j ∈ Finset.univ.filter (fun j => pl j < pl i), ∫ y, dens (Y j) y *
            Lfun (max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) * dist y (x i)) ^ 2)) := by
        refine mul_le_mul he (mul_le_mul_of_nonneg_left hsum (by norm_num)) ?_
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (hpos i).le _))
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
          (integral_nonneg fun y => mul_nonneg (hY0 j y) (sq_nonneg _)))
    _ = 6 * (2 * Real.pi) ^ 2 * C' ^ 2 * sendW g d pl x Y i := by
        rw [sendW, ← Finset.mul_sum]
        ring

/-- **Each site is counted in at most five bands**: if `i ∈ act n` implies
`|log p_i − dn| ≤ 2d`, then `Σ_{n ∈ A} Σ_{i ∈ act n} c W_i ≤ 5c Σ_i W_i` for `c, W ≥ 0`. -/
theorem sum_band_le {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (pl : ι → ℝ) (act : ℤ → Finset ι)
    (hact : ∀ n i, i ∈ act n → |Real.log (pl i) - d * n| ≤ 2 * d) (W : ι → ℝ)
    (hW : ∀ i, 0 ≤ W i) (A : Finset ℤ) :
    ∑ n ∈ A, ∑ i ∈ act n, c * W i ≤ 5 * c * ∑ i, W i := by
  classical
  have e : ∑ n ∈ A, ∑ i ∈ act n, c * W i =
      ∑ i, ∑ n ∈ A.filter (fun n => i ∈ act n), c * W i :=
    Finset.sum_comm' fun n i => by simp [Finset.mem_filter]
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (A.filter fun n => i ∈ act n).card ≤ 5 :=
    le_trans (Finset.card_le_card fun n hn => by
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hact n i hn.2⟩) (OffsumBands.card_filter_band_le hd (Real.log (pl i)) A)
  have h5 : ((A.filter fun n => i ∈ act n).card : ℝ) ≤ 5 := by exact_mod_cast hcard
  nlinarith [mul_nonneg hc (hW i)]

/-- `Σ_i W_i = Σ_j ∫ μ_j Γ_j`. -/
theorem sum_sendW_eq {g d : ℝ} {pl : ι → ℝ} (hpos : ∀ i, 0 < pl i) (x : ι → Plane)
    {Y : ι → Plane → ℝ} (hYi : ∀ j, Integrable (dens (Y j))) :
    ∑ i, sendW g d pl x Y i = ∑ j, ∫ y, dens (Y j) y * OffsumP.recvWeight g d pl x j y := by
  classical
  have e1 : ∀ j, ∫ y, dens (Y j) y * OffsumP.recvWeight g d pl x j y =
      ∑ i ∈ Finset.univ.filter (fun i => pl j < pl i), pl i ^ r g * ∫ y, dens (Y j) y *
        Lfun (max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) * dist y (x i)) ^ 2 := by
    intro j
    simp only [OffsumP.recvWeight, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    · have hq0 : 0 ≤ max (Real.exp (-(3 * d)) * pl i) (Real.exp d * pl j) :=
        le_max_of_le_left (mul_nonneg (Real.exp_pos _).le (hpos i).le)
      exact ((integrable_dens_mul_Lfun_sq (hYi j) hq0 (x i)).const_mul (pl i ^ r g)).congr
        (Eventually.of_forall fun y => by simp only; ring)
  simp only [e1, sendW]
  exact Finset.sum_comm' fun i j => by simp

open Classical in
/-- **The slow receivers summed over the bands**: for a family of bands `κ_n = e^{dn}` with
common poles, centers and wells, whose active sites have `|log(p_i/κ_n)| ≤ 2d` and whose slow
sites have `log(p_j/κ_n) < −2d`, `Σ_n κ_n^r · 3H_n ≤ 30 (2π)² C'² Σ_j ∫ μ_j Γ_j`. -/
theorem tsum_envH_le {g d C' : ℝ} (hr : 0 ≤ r g) (hd : 0 < d) (hr2 : Real.exp (2 * d * r g) ≤ 2)
    (S : ℤ → BandSites ι) (pl : ι → ℝ) (x : ι → Plane) (Y : ι → Plane → ℝ)
    (hpos : ∀ i, 0 < pl i) (hκ : ∀ n, (S n).κ = Real.exp (d * n)) (hx : ∀ n, (S n).x = x)
    (hY : ∀ n, (S n).Y = Y)
    (hact : ∀ n i, i ∈ (S n).active → |Real.log (pl i / (S n).κ)| ≤ 2 * d)
    (hslow : ∀ n j, j ∈ (S n).slow → Real.log (pl j / (S n).κ) < -(2 * d))
    (hY0 : ∀ j y, 0 ≤ dens (Y j) y) (hYi : ∀ j, Integrable (dens (Y j))) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (d * n))) *
        ENNReal.ofReal (3 * (S n).envH ((S n).slowEnv C' d)) ≤
      ENNReal.ofReal (30 * (2 * Real.pi) ^ 2 * C' ^ 2 *
        ∑ j, ∫ y, dens (Y j) y * OffsumP.recvWeight g d pl x j y) := by
  have hact' : ∀ n i, i ∈ (S n).active → |Real.log (pl i) - d * n| ≤ 2 * d := by
    intro n i hi
    have h := hact n i hi
    rwa [hκ, Real.log_div (hpos i).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = Finset.univ.biUnion fun i =>
      Finset.Icc (⌊Real.log (pl i) / d⌋ - 2) (⌊Real.log (pl i) / d⌋ + 2) := ⟨_, rfl⟩
  have hact0 : ∀ n ∉ T, (S n).active = ∅ := by
    intro n hn
    refine Finset.eq_empty_of_forall_notMem fun i hi => hn ?_
    rw [hT, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, OffsumBands.mem_Icc_of_band hd (hact' n i hi)⟩
  have hH0 : ∀ n, 0 ≤ (S n).envH ((S n).slowEnv C' d) := fun n => by
    rw [envH_slowEnv_eq, hY n]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
      (integral_nonneg fun y => mul_nonneg (hY0 j y) (sq_nonneg _))
  rw [tsum_eq_sum (s := T) fun n hn => by rw [envH_slowEnv_eq, hact0 n hn]; simp]
  rw [Finset.sum_congr rfl fun n _ => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (hH0 n))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ n ∈ T, Real.exp (r g * (d * n)) * (3 * (S n).envH ((S n).slowEnv C' d))
      ≤ ∑ n ∈ T, ∑ i ∈ (S n).active, 6 * (2 * Real.pi) ^ 2 * C' ^ 2 * sendW g d pl x Y i :=
        Finset.sum_le_sum fun n _ => band_le hr hr2 (S n) n pl x Y hpos (hκ n) (hx n) (hY n)
          (hact n) (hslow n) hY0 hYi
    _ ≤ 5 * (6 * (2 * Real.pi) ^ 2 * C' ^ 2) * ∑ i, sendW g d pl x Y i :=
        sum_band_le hd (by positivity) pl (fun n => (S n).active) hact' _
          (sendW_nonneg hpos x hY0) T
    _ = 30 * (2 * Real.pi) ^ 2 * C' ^ 2 *
          ∑ j, ∫ y, dens (Y j) y * OffsumP.recvWeight g d pl x j y := by
        rw [sum_sendW_eq hpos x hYi]
        ring

end OffsumPBands

end LTSmallExp.Comparison
