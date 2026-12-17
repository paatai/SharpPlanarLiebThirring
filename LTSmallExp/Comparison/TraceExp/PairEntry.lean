import LTSmallExp.Comparison.TraceExp.PairEntryComplex
import LTSmallExp.Comparison.TraceExp.PairSaving
import LTSmallExp.Comparison.TraceExp.Summation

/-!
# Entries of the active coupling matrix (paper, lines 1720–1745 and 1866–1872)

In the physical log-momentum `z` (`k = e^z`) the entry coupling two sites with site vectors is
`Q_ij(z) = 2π (f_i(z), G_{e^z} f_j(z))`, with the sources `f(z) = ξ(z) μ_Y` of the site vectors
(paper, lines 1241–1248). On the real segment between the two log-poles,
`Q_ij = (1 + O(e^{−c/g})) K₀(kD_ij)` and `Q_ij' = −(1 + O(e^{−c/g})) kD_ij K₁(kD_ij)`
(paper, lines 1724–1732).

* (PE1) `pairEntry_segment`: the approximation for two real source families which are concentrated
  about centers at distance `D`, at the measure level.
* (PE2) `pairEntry_site`: the same for two sites with site vectors, with `ε = e^{−c'/g}`.
* (PE3) `pairEntry_norm_le`, `pairEntry_neutral_le`: the complex bounds for (offsum),
  `‖Q_ij(z)‖ ≤ 6 C² L(Re(e^z) D)` and, for `h` neutral for site `j` with `‖h‖_{L²(μ_j)} ≤ 1`,
  `‖∫ h u_i(z) dμ_j‖ ≤ e^{−c'/g} C L(Re(e^z) D)`, on both half disks and for `D ≥ 5`.
* (PE4) `pairEntry_bandSaving`: the band-summed pair saving for `s ≤ d` (paper, lines 1866–1872).

The entry `pairEntry` and its restriction `pairEntryRe` to real momenta are defined in
`PairEntrySite`; the complex estimates are prepared in `PairEntryComplex`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 besselP)

open PairEntry

/-- **(PE1) The entries on a real segment** (paper, lines 1724–1732). Let `u_x, v_x` be two real
source families with derivatives `∂u_x, ∂v_x` for `x` in an open set `U`, with a common integrable
majorant `F` whose kernel potentials `∫ K₀(κ|y − w|) F(w) dw` are bounded, `κ ≤ eˣ` on `U`. At a
point `x ∈ U` with `k = eˣ` and center distance `D = |c − c'|`, `kD ≥ 1/2`, suppose that
`u_x, v_x` are concentrated about `c, c'` with mass `1 + O(ε)` and `∂u_x, ∂v_x` with mass `O(ε)`:
total variation at most `N`, first absolute displacement moments at most `ε` with weight
`e^{k|y − center|}`, pointwise tails at most `ε k² e^{−2kD}` beyond `D/8` (`ConcSource`). Then the
coupling `Q(x) = ∬ u_x(y) K₀(k|y − w|) v_x(w)` is differentiable at `x` with derivative
`Q'(x) = ∬ ∂u_x K₀ v_x + ∬ u_x (K₀ ∂v_x − P v_x)`, and
`|Q(x) − K₀(kD)| ≤ C (1 + N) ε K₀(kD)`,
`|Q'(x) + kD K₁(kD)| ≤ C (1 + N) ε (K₀(kD) + kD K₁(kD))`.
These are the hypotheses of `pairSaving_perturbed_min` with `Q y = coupling (e^y) (u y) (v y)`.
The proof: the mean value theorem with `(tK₁)' = −tK₀` and `K₀' = −K₁` for displacements at most
`D/4`, the pointwise tails and the `L¹` norms of `K₀(k·)` and `P(k·)` beyond. -/
theorem pairEntry_segment : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (U : Set ℝ) (c c' : Plane) (u v du dv : ℝ → Plane → ℝ) (F : Plane → ℝ) (κ B N ε x : ℝ),
      IsOpen U → x ∈ U → 0 < κ → (∀ x ∈ U, κ ≤ Real.exp x) →
      (∀ x ∈ U, Measurable (u x) ∧ Measurable (v x) ∧ Measurable (du x) ∧ Measurable (dv x)) →
      (∀ x ∈ U, ∀ y, HasDerivAt (fun x => u x y) (du x y) x ∧
        HasDerivAt (fun x => v x y) (dv x y) x) →
      (∀ x ∈ U, ∀ y, |u x y| ≤ F y ∧ |v x y| ≤ F y ∧ |du x y| ≤ F y ∧ |dv x y| ≤ F y) →
      Integrable F → (∀ y, Integrable fun w => besselK0 (κ * dist y w) * F w) →
      (∀ y, ∫ w, besselK0 (κ * dist y w) * F w ≤ B) →
      ε ≤ 1 → 1 / 2 ≤ Real.exp x * dist c c' →
      ConcSource (Real.exp x) (dist c c') ε N 1 c (u x) →
      ConcSource (Real.exp x) (dist c c') ε N 1 c' (v x) →
      ConcSource (Real.exp x) (dist c c') ε N 0 c (du x) →
      ConcSource (Real.exp x) (dist c c') ε N 0 c' (dv x) →
      HasDerivAt (fun x => coupling (Real.exp x) (u x) (v x))
          (couplingDeriv (Real.exp x) (u x) (v x) (du x) (dv x)) x ∧
        |coupling (Real.exp x) (u x) (v x) - besselK0 (Real.exp x * dist c c')| ≤
          C₀ * (1 + N) * ε * besselK0 (Real.exp x * dist c c') ∧
        |couplingDeriv (Real.exp x) (u x) (v x) (du x) (dv x) +
            Real.exp x * dist c c' * besselK1 (Real.exp x * dist c c')| ≤
          C₀ * (1 + N) * ε * (besselK0 (Real.exp x * dist c c') +
            Real.exp x * dist c c' * besselK1 (Real.exp x * dist c c')) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_coupling_sub_le
  obtain ⟨C₃, hC₃, h3⟩ := abs_couplingP_sub_le
  refine ⟨2 * C₁ + C₃ + 4, by positivity, ?_⟩
  intro U c c' u v du dv F κ B N ε x hU hx hκ hκU hm hd hb hFi hpot hpotB hε1 hkD hu hv hdu hdv
  have hk : 0 < Real.exp x := Real.exp_pos x
  have hε := hu.ε_nonneg
  have hN := hu.N_nonneg
  have hD : 0 < Real.exp x * dist c c' := by linarith
  have hK0 := LTFixedRank.besselK0_nonneg (Real.exp x * dist c c')
  have hP0 : 0 ≤ besselP (Real.exp x * dist c c') := besselP_nonneg hD.le
  have hKle : ∀ y w : Plane, besselK0 (Real.exp x * dist y w) ≤ besselK0 (κ * dist y w) :=
    fun y w => besselK0_exp_mul_le hκ (hκU x hx) dist_nonneg
  have hpotg : ∀ g : Plane → ℝ, Measurable g → (∀ w, |g w| ≤ F w) → ∀ y,
      Integrable (fun w => besselK0 (Real.exp x * dist y w) * |g w|) ∧
        ∫ w, besselK0 (Real.exp x * dist y w) * |g w| ≤ B := by
    intro g hg hgF y
    have hle : ∀ w, besselK0 (Real.exp x * dist y w) * |g w| ≤ besselK0 (κ * dist y w) * F w :=
      fun w => mul_le_mul (hKle y w) (hgF w) (abs_nonneg _) (LTFixedRank.besselK0_nonneg _)
    have hI : Integrable (fun w => besselK0 (Real.exp x * dist y w) * |g w|) :=
      (hpot y).mono' ((measurable_besselK0_dist _ y).mul hg.abs).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (LTFixedRank.besselK0_nonneg _)
            (abs_nonneg _))]
          exact hle w)
    exact ⟨hI, (integral_mono hI (hpot y) hle).trans (hpotB y)⟩
  have hpotF : ∀ y, Integrable (fun w => besselK0 (Real.exp x * dist y w) * F w) ∧
      ∫ w, besselK0 (Real.exp x * dist y w) * F w ≤ B := by
    intro y
    have hF0 : ∀ w, 0 ≤ F w := fun w => (abs_nonneg _).trans (hb x hx w).1
    have hle : ∀ w, besselK0 (Real.exp x * dist y w) * F w ≤ besselK0 (κ * dist y w) * F w :=
      fun w => mul_le_mul_of_nonneg_right (hKle y w) (hF0 w)
    have hI : Integrable (fun w => besselK0 (Real.exp x * dist y w) * F w) :=
      (hpot y).mono' ((measurable_besselK0_dist _ y).aestronglyMeasurable.mul
        hFi.aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (LTFixedRank.besselK0_nonneg _)
            (hF0 w))]
          exact hle w)
    exact ⟨hI, (integral_mono hI (hpot y) hle).trans (hpotB y)⟩
  have hpotP : ∀ y, Integrable (fun w => besselP (Real.exp x * dist y w) * |v x w|) ∧
      ∫ w, besselP (Real.exp x * dist y w) * |v x w| ≤ N := by
    intro y
    have hP : ∀ w, 0 ≤ besselP (Real.exp x * dist y w) := fun w =>
      besselP_nonneg (by positivity)
    have hle : ∀ w, besselP (Real.exp x * dist y w) * |v x w| ≤ |v x w| := fun w =>
      mul_le_of_le_one_left (abs_nonneg _) (besselP_le_one' (by positivity))
    have hI : Integrable (fun w => besselP (Real.exp x * dist y w) * |v x w|) :=
      hv.integrable.abs.mono' ((measurable_besselP_dist _ y).mul
        hv.measurable.abs).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP w) (abs_nonneg _))]
          exact hle w)
    exact ⟨hI, (integral_mono hI hv.integrable.abs hle).trans hv.norm_le⟩
  have hQ := h1 _ ε N 1 1 B c c' (u x) (v x) hk hkD hε1 hu hv
    (fun y => (hpotg (v x) hv.measurable (fun w => (hb x hx w).2.1) y).1)
    (fun y => (hpotg (v x) hv.measurable (fun w => (hb x hx w).2.1) y).2)
  have hQ1 := h1 _ ε N 0 1 B c c' (du x) (v x) hk hkD hε1 hdu hv
    (fun y => (hpotg (v x) hv.measurable (fun w => (hb x hx w).2.1) y).1)
    (fun y => (hpotg (v x) hv.measurable (fun w => (hb x hx w).2.1) y).2)
  have hQ2 := h1 _ ε N 1 0 B c c' (u x) (dv x) hk hkD hε1 hu hdv
    (fun y => (hpotg (dv x) hdv.measurable (fun w => (hb x hx w).2.2.2) y).1)
    (fun y => (hpotg (dv x) hdv.measurable (fun w => (hb x hx w).2.2.2) y).2)
  have hQ3 := h3 _ ε N 1 1 N c c' (u x) (v x) hk hkD hε1 hu hv (fun y => (hpotP y).1)
    (fun y => (hpotP y).2)
  have hIu := hu.abs_integral_le
  have hIv := hv.abs_integral_le
  have hmu := hu.mass_le
  have hmv := hv.mass_le
  have hmdu : |∫ y, du x y| ≤ ε := by simpa only [sub_zero] using hdu.mass_le
  have hmdv : |∫ y, dv x y| ≤ ε := by simpa only [sub_zero] using hdv.mass_le
  have hmass : |(∫ y, u x y) * (∫ w, v x w) - 1| ≤ (1 + N) * ε := by
    have e : (∫ y, u x y) * (∫ w, v x w) - 1 =
        ((∫ y, u x y) - 1) * (∫ w, v x w) + ((∫ w, v x w) - 1) := by ring
    rw [e]
    calc |((∫ y, u x y) - 1) * (∫ w, v x w) + ((∫ w, v x w) - 1)|
        ≤ |(∫ y, u x y) - 1| * |∫ w, v x w| + |(∫ w, v x w) - 1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ε * N + ε := add_le_add (mul_le_mul hmu hIv (abs_nonneg _) hε) hmv
      _ = (1 + N) * ε := by ring
  refine ⟨hasDerivAt_coupling hU hx hκ hκU (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2.1)
    (fun x hx => (hm x hx).2.2.1) (fun x hx => (hm x hx).2.2.2) (fun x hx y => (hd x hx y).1)
    (fun x hx y => (hd x hx y).2) hb hFi hpot hpotB, ?_, ?_⟩
  · have e : coupling (Real.exp x) (u x) (v x) - besselK0 (Real.exp x * dist c c') =
        (coupling (Real.exp x) (u x) (v x) -
          (∫ y, u x y) * (∫ w, v x w) * besselK0 (Real.exp x * dist c c')) +
        ((∫ y, u x y) * (∫ w, v x w) - 1) * besselK0 (Real.exp x * dist c c') := by ring
    rw [e]
    have hm2 : |((∫ y, u x y) * (∫ w, v x w) - 1) * besselK0 (Real.exp x * dist c c')| ≤
        (1 + N) * ε * besselK0 (Real.exp x * dist c c') := by
      rw [abs_mul, abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_right hmass hK0
    have hrest : 0 ≤ (C₁ + C₃ + 3) * ((1 + N) * ε * besselK0 (Real.exp x * dist c c')) := by
      positivity
    calc _ ≤ |coupling (Real.exp x) (u x) (v x) -
            (∫ y, u x y) * (∫ w, v x w) * besselK0 (Real.exp x * dist c c')| +
          |((∫ y, u x y) * (∫ w, v x w) - 1) * besselK0 (Real.exp x * dist c c')| :=
          abs_add_le _ _
      _ ≤ C₁ * (1 + N) * ε * besselK0 (Real.exp x * dist c c') +
          (1 + N) * ε * besselK0 (Real.exp x * dist c c') := add_le_add hQ hm2
      _ = (2 * C₁ + C₃ + 4) * (1 + N) * ε * besselK0 (Real.exp x * dist c c') -
          (C₁ + C₃ + 3) * ((1 + N) * ε * besselK0 (Real.exp x * dist c c')) := by ring
      _ ≤ _ := by linarith
  · have hderiv := couplingDeriv_eq (k := Real.exp x) (B := B) (du := du x) hk.le hu.measurable
      hv.measurable
      hdv.measurable (fun y => ⟨(hb x hx y).1, (hb x hx y).2.1, (hb x hx y).2.2.2⟩) hFi
      (fun y => (hpotF y).1) (fun y => (hpotF y).2)
    have hP : Real.exp x * dist c c' * besselK1 (Real.exp x * dist c c') =
        besselP (Real.exp x * dist c c') := rfl
    rw [hP, hderiv]
    set K := besselK0 (Real.exp x * dist c c') with hK
    set P := besselP (Real.exp x * dist c c') with hPdef
    set Iu := ∫ y, u x y
    set Iv := ∫ w, v x w
    set Idu := ∫ y, du x y
    set Idv := ∫ w, dv x w
    set a1 := couplingK (fun ρ => besselK0 (Real.exp x * ρ)) (du x) (v x) - Idu * Iv * K
    set a2 := couplingK (fun ρ => besselK0 (Real.exp x * ρ)) (u x) (dv x) - Iu * Idv * K
    set a3 := couplingK (fun ρ => besselP (Real.exp x * ρ)) (u x) (v x) - Iu * Iv * P
    have e : couplingK (fun ρ => besselK0 (Real.exp x * ρ)) (du x) (v x) +
        couplingK (fun ρ => besselK0 (Real.exp x * ρ)) (u x) (dv x) -
        couplingK (fun ρ => besselP (Real.exp x * ρ)) (u x) (v x) + P =
        a1 + Idu * Iv * K + a2 + Iu * Idv * K - a3 - (Iu * Iv - 1) * P := by ring
    rw [e]
    have b1 : |a1| ≤ C₁ * (1 + N) * ε * K := hQ1
    have b2 : |Idu * Iv * K| ≤ ε * N * K := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hmdu hIv (abs_nonneg _) hε) hK0
    have b3 : |a2| ≤ C₁ * (1 + N) * ε * K := hQ2
    have b4 : |Iu * Idv * K| ≤ N * ε * K := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hIu hmdv (abs_nonneg _) hN) hK0
    have b5 : |a3| ≤ C₃ * (1 + N) * ε * (K + P) := hQ3
    have b6 : |(Iu * Iv - 1) * P| ≤ (1 + N) * ε * P := by
      rw [abs_mul, abs_of_nonneg hP0]; exact mul_le_mul_of_nonneg_right hmass hP0
    have hsum : |a1 + Idu * Iv * K + a2 + Iu * Idv * K - a3 - (Iu * Iv - 1) * P| ≤
        |a1| + |Idu * Iv * K| + |a2| + |Iu * Idv * K| + |a3| + |(Iu * Iv - 1) * P| := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [neg_abs_le a1, neg_abs_le (Idu * Iv * K), neg_abs_le a2,
          neg_abs_le (Iu * Idv * K), le_abs_self a3, le_abs_self ((Iu * Iv - 1) * P)]
      · linarith [le_abs_self a1, le_abs_self (Idu * Iv * K), le_abs_self a2,
          le_abs_self (Iu * Idv * K), neg_abs_le a3, neg_abs_le ((Iu * Iv - 1) * P)]
    have hrest : 0 ≤ 2 * C₁ * (1 + N) * ε * P + (4 + 2 * N) * ε * K + 3 * (1 + N) * ε * P := by
      positivity
    calc _ ≤ |a1| + |Idu * Iv * K| + |a2| + |Iu * Idv * K| + |a3| + |(Iu * Iv - 1) * P| := hsum
      _ ≤ C₁ * (1 + N) * ε * K + ε * N * K + C₁ * (1 + N) * ε * K + N * ε * K +
          C₃ * (1 + N) * ε * (K + P) + (1 + N) * ε * P := by linarith
      _ = (2 * C₁ + C₃ + 4) * (1 + N) * ε * (K + P) -
          (2 * C₁ * (1 + N) * ε * P + (4 + 2 * N) * ε * K + 3 * (1 + N) * ε * P) := by ring
      _ ≤ _ := by linarith

namespace PairEntry

variable {g β ρ c C : ℝ}

lemma exists_pair_potential_bound {ti tj κ : ℝ} {xi xj : Plane} {Yi Yj : Plane → ℝ}
    (hDi : SiteDens g β ti xi Yi) (hDj : SiteDens g β tj xj Yj) (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ B : ℝ, ∀ y : Plane,
      Integrable (fun w => besselK0 (κ * dist y w) * (C * dens Yi w + C * dens Yj w)) ∧
        ∫ w, besselK0 (κ * dist y w) * (C * dens Yi w + C * dens Yj w) ≤ B := by
  obtain ⟨Bi, hBi⟩ := exists_potential_bound hDi.g_pos hκ hDi.nonneg hDi.memLp
  obtain ⟨Bj, hBj⟩ := exists_potential_bound hDi.g_pos hκ hDj.nonneg hDj.memLp
  refine ⟨C * Bi + C * Bj, fun y => ?_⟩
  have e : (fun w => besselK0 (κ * dist y w) * (C * dens Yi w + C * dens Yj w)) =
      fun w => C * (besselK0 (κ * dist y w) * dens Yi w) +
        C * (besselK0 (κ * dist y w) * dens Yj w) := by
    funext w; ring
  have i1 := (hBi y).1.const_mul C
  have i2 := (hBj y).1.const_mul C
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hBi y).2 hC)
    (mul_le_mul_of_nonneg_left (hBj y).2 hC)

/-- Real points of the half site disk have momenta comparable to the nominal momentum. -/
lemma mom_range_real {t : ℝ} {x : Plane} {Y : Plane → ℝ} (hD : SiteDens g β t x Y)
    (hρ1 : ρ ≤ 1) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y (ρ / 2)) :
    t / 4 ≤ Real.exp s ∧ Real.exp s ≤ 2 * t := by
  have hs' : (s : ℂ) ∈ siteDisk Y (1 / 2) := ball_subset_ball (by linarith) hs
  have h := exp_re_mem_of_mem_siteDisk hD.t_pos hD.pole_pos hD.pole_near hs'
  rw [Complex.ofReal_re] at h
  have hE : Real.exp (3 / 5) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
  have h1 : Real.exp (-(3 / 5)) * Real.exp (3 / 5) = 1 := by
    rw [← Real.exp_add]; simp
  have ht := hD.t_pos
  refine ⟨?_, h.2⟩
  have : 1 / 4 ≤ Real.exp (-(3 / 5)) := by nlinarith [Real.exp_pos (-(3 / 5))]
  nlinarith

lemma ofReal_mem_of_mem_Ioo {Y : Plane → ℝ} {s : ℝ}
    (hs : s ∈ Ioo (Real.log (pole Y) - ρ / 2) (Real.log (pole Y) + ρ / 2)) :
    (s : ℂ) ∈ siteDisk Y (ρ / 2) :=
  ofReal_mem_siteDisk.2 (abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- (PE2) for site densities, with the concentration scale `srcEps`. -/
theorem pairEntry_dens : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (g β ρ c C ti tj : ℝ) (xi xj : Plane) (Yi Yj : Plane → ℝ)
      (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ c C),
      SiteDens g β ti xi Yi → SiteDens g β tj xj Yj → 0 < ρ → ρ ≤ 1 → 0 < c →
      Real.exp (-β / g) < 1 / 32 → Real.exp (-(1 / (2 * g))) ≤ 1 / 2 → srcEps g β c C ≤ 1 →
      |Real.log (pole Yi) - Real.log (pole Yj)| < ρ / 2 →
      1 ≤ Real.exp (min (Real.log (pole Yi)) (Real.log (pole Yj))) * dist xi xj →
      ∀ y ∈ uIcc (Real.log (pole Yi)) (Real.log (pole Yj)),
        (pairEntry svi svj y).im = 0 ∧
        HasDerivAt (pairEntryRe svi svj) (deriv (pairEntryRe svi svj) y) y ∧
        |pairEntryRe svi svj y - besselK0 (Real.exp y * dist xi xj)| ≤
          C₀ * (1 + C) * srcEps g β c C * besselK0 (Real.exp y * dist xi xj) ∧
        |deriv (pairEntryRe svi svj) y +
            Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)| ≤
          C₀ * (1 + C) * srcEps g β c C * (besselK0 (Real.exp y * dist xi xj) +
            Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)) := by
  obtain ⟨C₀, hC₀, hPE1⟩ := pairEntry_segment
  refine ⟨C₀, hC₀, ?_⟩
  intro g β ρ c C ti tj xi xj Yi Yj svi svj hDi hDj hρ hρ1 hc hβg hg2 hε1 hab hD y hy
  set a := Real.log (pole Yi) with ha
  set b := Real.log (pole Yj) with hb
  set U : Set ℝ := Ioo (a - ρ / 2) (a + ρ / 2) ∩ Ioo (b - ρ / 2) (b + ρ / 2) with hU
  have hUo : IsOpen U := isOpen_Ioo.inter isOpen_Ioo
  have hyU : y ∈ U := by
    have h1 := abs_sub_left_of_mem_uIcc hy
    have h2 := abs_sub_right_of_mem_uIcc hy
    rw [abs_sub_comm b a] at h1 h2
    obtain ⟨h1a, h1b⟩ := abs_lt.1 (h1.trans_lt hab)
    obtain ⟨h2a, h2b⟩ := abs_lt.1 (h2.trans_lt hab)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hUi : ∀ x ∈ U, (x : ℂ) ∈ siteDisk Yi (ρ / 2) := fun x hx => ofReal_mem_of_mem_Ioo hx.1
  have hUj : ∀ x ∈ U, (x : ℂ) ∈ siteDisk Yj (ρ / 2) := fun x hx => ofReal_mem_of_mem_Ioo hx.2
  have hUi' : ∀ x ∈ U, (x : ℂ) ∈ siteDisk Yi ρ := fun x hx => siteDisk_half_subset hρ (hUi x hx)
  have hUj' : ∀ x ∈ U, (x : ℂ) ∈ siteDisk Yj ρ := fun x hx => siteDisk_half_subset hρ (hUj x hx)
  have hC0 : 0 ≤ C := C_nonneg svi hρ
  set κ := Real.exp (a - ρ / 2) with hκ
  have hκU : ∀ x ∈ U, κ ≤ Real.exp x := fun x hx => Real.exp_le_exp.2 hx.1.1.le
  obtain ⟨B, hB⟩ := exists_pair_potential_bound hDi hDj (Real.exp_pos (a - ρ / 2)) hC0
  have hkD : 1 / 2 ≤ Real.exp y * dist xi xj := by
    have : Real.exp (min a b) ≤ Real.exp y := Real.exp_le_exp.2 hy.1
    nlinarith [dist_nonneg (x := xi) (y := xj)]
  obtain ⟨hki, hki2⟩ := mom_range_real hDi hρ1 (hUi y hyU)
  obtain ⟨hkj, hkj2⟩ := mom_range_real hDj hρ1 (hUj y hyU)
  have hcu := concSource_reSrc hDi svi hρ hc hβg (hUi y hyU) hki hki2 hkD
  have hcv := concSource_reSrc hDj svj hρ hc hβg (hUj y hyU) hkj hkj2 hkD
  have hcdu := concSource_reSrcDeriv hDi svi hρ hβg hg2 (hUi y hyU) hki hki2 hkD
  have hcdv := concSource_reSrcDeriv hDj svj hρ hβg hg2 (hUj y hyU) hkj hkj2 hkD
  obtain ⟨hder, hQ, hQ'⟩ := hPE1 U xi xj (reSrc svi) (reSrc svj) (reSrcDeriv svi)
    (reSrcDeriv svj) (fun w => C * dens Yi w + C * dens Yj w) κ B C (srcEps g β c C) y hUo hyU
    (Real.exp_pos _) hκU
    (fun x hx => ⟨measurable_reSrc svi hDi.measurable x, measurable_reSrc svj hDj.measurable x,
      measurable_reSrcDeriv svi hDi.measurable (hUi' x hx),
      measurable_reSrcDeriv svj hDj.measurable (hUj' x hx)⟩)
    (fun x hx w => ⟨hasDerivAt_reSrc svi (hUi' x hx) w, hasDerivAt_reSrc svj (hUj' x hx) w⟩)
    (fun x hx w => by
      have h1 := abs_reSrc_le svi (hUi' x hx) hDi.nonneg w
      have h2 := abs_reSrc_le svj (hUj' x hx) hDj.nonneg w
      have h3 := abs_reSrcDeriv_le svi (hUi x hx) hDi.nonneg w
      have h4 := abs_reSrcDeriv_le svj (hUj x hx) hDj.nonneg w
      have h5 := mul_nonneg hC0 (hDi.nonneg w)
      have h6 := mul_nonneg hC0 (hDj.nonneg w)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    ((hDi.integrable.const_mul C).add (hDj.integrable.const_mul C))
    (fun w => (hB w).1) (fun w => (hB w).2) hε1 hkD hcu hcv hcdu hcdv
  have hQeq : ∀ x ∈ U, pairEntry svi svj x =
      (coupling (Real.exp x) (reSrc svi x) (reSrc svj x) : ℂ) := by
    intro x hx
    rw [pairEntry, src_ofReal svi (hUi' x hx), src_ofReal svj (hUj' x hx), ← Complex.ofReal_exp,
      two_pi_mul_pairC_ofReal]
  have hev : pairEntryRe svi svj =ᶠ[𝓝 y]
      fun x => coupling (Real.exp x) (reSrc svi x) (reSrc svj x) := by
    filter_upwards [hUo.mem_nhds hyU] with x hx
    rw [pairEntryRe, hQeq x hx, Complex.ofReal_re]
  have hQd := hder.congr_of_eventuallyEq hev
  have hre : pairEntryRe svi svj y = coupling (Real.exp y) (reSrc svi y) (reSrc svj y) :=
    hev.eq_of_nhds
  refine ⟨by rw [hQeq y hyU, Complex.ofReal_im], by rw [hQd.deriv]; exact hQd, ?_, ?_⟩
  · rw [hre]; exact hQ
  · rw [hQd.deriv]; exact hQ'

lemma eventually_mul_exp_le_exp {M a b : ℝ} (hb : b < a) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), M * Real.exp (-(a / g)) ≤ Real.exp (-(b / g)) / 3 := by
  filter_upwards [eventually_mul_exp_neg_div_le (3 * M) (sub_pos.2 hb), self_mem_nhdsWithin]
    with g h (hg : 0 < g)
  have e : Real.exp (-(a / g)) = Real.exp (-(b / g)) * Real.exp (-((a - b) / g)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  have := Real.exp_pos (-(b / g))
  nlinarith [mul_le_mul_of_nonneg_left h this.le]

/-- The concentration scale is eventually below any `e^{−c'/g}` with `c' < min(c/2, β, 1/2)`,
after multiplication by a constant. -/
lemma eventually_mul_srcEps_le {β c C M c' : ℝ} (h1 : c' < c / 2) (h2 : c' < β)
    (h3 : c' < 1 / 2) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), M * srcEps g β c C ≤ Real.exp (-(c' / g)) := by
  filter_upwards [eventually_mul_exp_le_exp (M := M) h1,
    eventually_mul_exp_le_exp (M := M * (16 * C)) h2,
    eventually_mul_exp_le_exp (M := M * (16 * C)) h3] with g e1 e2 e3
  have q1 : Real.exp (-(c / (2 * g))) = Real.exp (-(c / 2 / g)) := by congr 1; ring
  have q2 : Real.exp (-β / g) = Real.exp (-(β / g)) := by congr 1; ring
  have q3 : Real.exp (-(1 / (2 * g))) = Real.exp (-(1 / 2 / g)) := by congr 1; ring
  unfold srcEps
  rw [q1, q2, q3]
  nlinarith

end PairEntry

/-- **(PE2) The entries of two site vectors on the real segment** (paper, lines 1724–1732).
Let `ρ ≤ 1`. There is `c' > 0` such that for small `g` the following holds for any two wells
satisfying the site hypotheses, with site vectors `svi, svj` (with the constants `ρ, c, C`)
whose log-poles `a = log p_i`, `b = log p_j` satisfy `|a − b| < ρ/2` (so that the segment between
them lies in both half disks), and with `e^{min(a,b)} D ≥ 1`, `D = |x_i − x_j|`: at every real `y`
between `a` and `b` the entry `Q_ij(y) = 2π (f_i(y), G_{e^y} f_j(y))` is real, differentiable,
and
`|Q_ij(y) − K₀(e^y D)| ≤ e^{−c'/g} K₀(e^y D)`,
`|Q_ij'(y) + e^y D K₁(e^y D)| ≤ e^{−c'/g} (K₀(e^y D) + e^y D K₁(e^y D))`.
These are the hypotheses of `pairSaving_perturbed_min`. They follow from (PE1) with the real
sources `Re ξ(y) μ`, using (O4) `mean_close` for the masses, (O5) `deriv_small` and
`deriv_bound` for the derivatives, and the template support and (B2) for the concentration. -/
theorem pairEntry_site {ρ β c C ν : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : 0 < β) (hc : 0 < c)
    (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) : ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
        SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
        ∀ (svi : SiteVector g (Cci + σi) ρ c C) (svj : SiteVector g (Ccj + σj) ρ c C),
        |Real.log (pole (Cci + σi)) - Real.log (pole (Ccj + σj))| < ρ / 2 →
        1 ≤ Real.exp (min (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj)))) *
          dist xi xj →
        ∀ y ∈ uIcc (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj))),
          (pairEntry svi svj y).im = 0 ∧
          HasDerivAt (pairEntryRe svi svj) (deriv (pairEntryRe svi svj) y) y ∧
          |pairEntryRe svi svj y - besselK0 (Real.exp y * dist xi xj)| ≤
            Real.exp (-(c' / g)) * besselK0 (Real.exp y * dist xi xj) ∧
          |deriv (pairEntryRe svi svj) y +
              Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)| ≤
            Real.exp (-(c' / g)) * (besselK0 (Real.exp y * dist xi xj) +
              Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj)) := by
  obtain ⟨C₀, hC₀, hPE⟩ := pairEntry_dens
  set c' := min (c / 2) (min β (1 / 2)) / 2 with hc'
  have hm : 0 < min (c / 2) (min β (1 / 2)) := lt_min (by linarith) (lt_min hβ (by norm_num))
  have h1 : c' < c / 2 := by
    have := min_le_left (c / 2) (min β (1 / 2)); rw [hc']; linarith
  have h2 : c' < β := by
    have := (min_le_right (c / 2) (min β (1 / 2))).trans (min_le_left β (1 / 2))
    rw [hc']; linarith
  have h3 : c' < 1 / 2 := by
    have := (min_le_right (c / 2) (min β (1 / 2))).trans (min_le_right β (1 / 2))
    rw [hc']; linarith
  refine ⟨c', by rw [hc']; linarith, ?_⟩
  have hsmallβ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-β / g) < 1 / 32 := by
    filter_upwards [eventually_mul_exp_neg_div_le 64 hβ] with g hg
    rw [neg_div]
    nlinarith [Real.exp_pos (-(β / g))]
  have hsmall2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(1 / (2 * g))) ≤ 1 / 2 := by
    filter_upwards [eventually_mul_exp_neg_div_le 2 (by norm_num : (0 : ℝ) < 1 / 2)] with g hg
    have : Real.exp (-(1 / (2 * g))) = Real.exp (-(1 / 2 / g)) := by congr 1; ring
    rw [this]; linarith
  have hsmallε : ∀ᶠ g in 𝓝[>] (0 : ℝ), srcEps g β c C ≤ 1 := by
    have h0 : (0 : ℝ) < 1 / 2 := by norm_num
    filter_upwards [eventually_mul_srcEps_le (β := β) (c := c) (C := C) (M := 1)
      (c' := 0) (by linarith) hβ h0] with g hg
    simpa using hg
  filter_upwards [siteDens_of_siteHyp hβ hν hν2, hsmallβ, hsmall2, hsmallε,
    eventually_mul_srcEps_le (β := β) (c := c) (C := C) (M := C₀ * (1 + C)) h1 h2 h3]
    with g hSD hβg hg2 hε1 hε
  intro ti tj xi xj Cci σi Ccj σj Hi Hj svi svj hab hD y hy
  have hC0 : 0 ≤ C := C_nonneg svi hρ
  obtain ⟨him, hder, hQ, hQ'⟩ := hPE g β ρ c C ti tj xi xj _ _ svi svj (hSD _ _ _ _ Hi)
    (hSD _ _ _ _ Hj) hρ hρ1 hc hβg hg2 hε1 hab hD y hy
  have hK0 : 0 ≤ besselK0 (Real.exp y * dist xi xj) := LTFixedRank.besselK0_nonneg _
  have hP0 : 0 ≤ Real.exp y * dist xi xj * besselK1 (Real.exp y * dist xi xj) :=
    besselP_nonneg (by positivity)
  refine ⟨him, hder, hQ.trans (mul_le_mul_of_nonneg_right hε hK0), hQ'.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hε (by positivity)

/-- **(PE4) The pair saving for `s ≤ d`** (paper, lines 1866–1872). Under the hypotheses of
(PE2), with the log-poles `a = log p_i`, `b = log p_j`, so that `v_ij = min(p_i, p_j) D ≥ 1` and
`s_ij = |log(p_i/p_j)| < ρ/2`: for `0 ≤ r ≤ 1` and `d > 0` the band-summed divided differences of
`Q_ij²` converge to the divided difference of `e^{ry} Q_ij(y)²`, and
`∑_n e^{rdn} [a − dn, b − dn](bandWeight · Q_ij²(dn + ·)) ≤ −c min(p_i,p_j)^r L(v_ij)² min(v_ij, 1/s_ij)`.
This combines (PS1) `hasSum_divDiff_band` with `pairSaving_perturbed_min` and (PE2). -/
theorem pairEntry_bandSaving {ρ β c C ν : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : 0 < β)
    (hc : 0 < c) (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
        SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
        ∀ (svi : SiteVector g (Cci + σi) ρ c C) (svj : SiteVector g (Ccj + σj) ρ c C),
        |Real.log (pole (Cci + σi) / pole (Ccj + σj))| < ρ / 2 →
        1 ≤ min (pole (Cci + σi)) (pole (Ccj + σj)) * dist xi xj →
        ∀ r d : ℝ, 0 ≤ r → r ≤ 1 → 0 < d →
          HasSum (fun n : ℤ => Real.exp (r * (d * n)) *
              divDiff (fun x => bandWeight r d x * pairEntryRe svi svj (d * n + x) ^ 2)
                (Real.log (pole (Cci + σi)) - d * n) (Real.log (pole (Ccj + σj)) - d * n))
            (divDiff (fun y => Real.exp (r * y) * pairEntryRe svi svj y ^ 2)
              (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj)))) ∧
          divDiff (fun y => Real.exp (r * y) * pairEntryRe svi svj y ^ 2)
              (Real.log (pole (Cci + σi))) (Real.log (pole (Ccj + σj))) ≤
            -(c₁ * min (pole (Cci + σi)) (pole (Ccj + σj)) ^ r *
              Lfun (min (pole (Cci + σi)) (pole (Ccj + σj)) * dist xi xj) ^ 2 *
              minInv (min (pole (Cci + σi)) (pole (Ccj + σj)) * dist xi xj)
                |Real.log (pole (Cci + σi) / pole (Ccj + σj))|) := by
  obtain ⟨c', hc', hev⟩ := pairEntry_site (C := C) hρ hρ1 hβ hc hν hν2
  obtain ⟨c₀, ε₀, hc₀, hε₀, hPS⟩ := pairSaving_perturbed_min
  refine ⟨c₀, hc₀, ?_⟩
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c' / g)) ≤ ε₀ := by
    filter_upwards [eventually_mul_exp_neg_div_le ε₀⁻¹ hc'] with g hg
    have := mul_le_mul_of_nonneg_left hg hε₀.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε₀.ne', one_mul, mul_one] at this
  filter_upwards [hev, hsmall, self_mem_nhdsWithin] with g hg hgε (hg0 : 0 < g)
  intro ti tj xi xj Cci σi Ccj σj Hi Hj svi svj hs hv r d hr0 hr1 hd
  have hpi := OneSiteGaps.pole_pos Hi hν2 hg0
  have hpj := OneSiteGaps.pole_pos Hj hν2 hg0
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log (pole (Cci + σi)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (pole (Ccj + σj)) := ⟨_, rfl⟩
  have hab : |a - b| = |Real.log (pole (Cci + σi) / pole (Ccj + σj))| := by
    rw [Real.log_div hpi.ne' hpj.ne', ha, hb]
  have hmin : Real.exp (min a b) = min (pole (Cci + σi)) (pole (Ccj + σj)) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, ha, Real.exp_log hpi, min_eq_left]
      rw [ha, hb] at h
      exact (Real.log_le_log_iff hpi hpj).1 h
    · rw [min_eq_right h, hb, Real.exp_log hpj, min_eq_right]
      rw [ha, hb] at h
      exact (Real.log_le_log_iff hpj hpi).1 h
  have hD : 1 ≤ Real.exp (min a b) * dist xi xj := by rw [hmin]; exact hv
  have hs' : |a - b| < ρ / 2 := by rw [hab]; exact hs
  have hfacts := hg ti tj xi xj Cci σi Ccj σj Hi Hj svi svj (by rw [ha, hb] at hs'; exact hs')
    (by rw [ha, hb] at hD; exact hD)
  rw [← ha, ← hb] at hfacts
  rw [← ha, ← hb]
  have hdiff : a = b → DifferentiableAt ℝ (fun y => pairEntryRe svi svj y ^ 2) a := by
    intro _
    exact ((hfacts a left_mem_uIcc).2.1.differentiableAt).pow 2
  refine ⟨hasSum_divDiff_band (r := r) (F := fun y => pairEntryRe svi svj y ^ 2) hd hdiff, ?_⟩
  have h := hPS r (dist xi xj) (Real.exp (-(c' / g))) a b (pairEntryRe svi svj)
    (deriv (pairEntryRe svi svj)) hr0 hr1 (Real.exp_pos _).le hgε hD
    (fun y hy => (hfacts y hy).2.1) (fun y hy => (hfacts y hy).2.2.1)
    (fun y hy => (hfacts y hy).2.2.2)
  have hpow : Real.exp (r * min a b) = min (pole (Cci + σi)) (pole (Ccj + σj)) ^ r := by
    rw [Real.rpow_def_of_pos (lt_min hpi hpj), ← hmin, Real.log_exp, mul_comm]
  rw [hpow, hmin, hab] at h
  exact h


namespace PairEntry

variable {g β ρ : ℝ}

lemma half_le_mom_mul_dist {t : ℝ} {x : Plane} {Y : Plane → ℝ} (hD : SiteDens g β t x Y)
    (hρ1 : ρ ≤ 1) {z : ℂ} (hz : z ∈ siteDisk Y (ρ / 2)) (ht : |Real.log t| ≤ 1) {D : ℝ}
    (hD5 : 5 ≤ D) : 1 / 2 ≤ (Complex.exp z).re * D := by
  obtain ⟨hk, -, -⟩ := mom_range_complex hD hρ1 hz
  have ht0 := hD.t_pos
  have ht1 : Real.exp (-1) ≤ t :=
    (Real.exp_le_exp.2 (abs_le.1 ht).1).trans_eq (Real.exp_log ht0)
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-1)
  have he' : 9 / 25 ≤ Real.exp (-1) := by
    nlinarith [mul_lt_mul_of_pos_left Real.exp_one_lt_d9 hpos]
  have hk0 : 0 ≤ (Complex.exp z).re := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hD5 hk0]

end PairEntry

/-- **(PE3) The complex entry bound** (paper, lines 1866–1872, used for (offsum)). For small
`g`, let two wells satisfy the site hypotheses, with site vectors `svi, svj` (with the constants
`ρ ≤ 1, c, C`), `|log t_i| ≤ 1` and center distance `D = |x_i − x_j| ≥ 5`. Then for `z` in both
half disks `siteDisk (ρ/2)`, `‖Q_ij(z)‖ ≤ 6 C² L(Re(e^z) D)`. The proof: `|f(z)| ≤ C μ` for both
sources, so `‖Q_ij(z)‖` is at most `C²` times the real coupling of `μ_i, μ_j` at
`k = Re e^z ≥ 7t_i/16`, which is `(1 + O(e^{−c/g})) K₀(kD)` by the concentration of the two
densities, and `K₀(v) ≤ 3 L(v)` for `v ≥ 1/2`. -/
theorem pairEntry_norm_le {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (ρ c C ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
        SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
        ∀ (svi : SiteVector g (Cci + σi) ρ c C) (svj : SiteVector g (Ccj + σj) ρ c C),
        0 < ρ → ρ ≤ 1 → |Real.log ti| ≤ 1 → 5 ≤ dist xi xj →
        ∀ z ∈ siteDisk (Cci + σi) (ρ / 2), z ∈ siteDisk (Ccj + σj) (ρ / 2) →
          ‖pairEntry svi svj z‖ ≤ 6 * C ^ 2 * Lfun ((Complex.exp z).re * dist xi xj) := by
  obtain ⟨C₁, hC₁, hQ⟩ := norm_pairEntry_le_aux
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), (64 * (C₁ + 1)) * Real.exp (-(β / g)) ≤ 1 ∧
      (64 * (C₁ + 1)) * Real.exp (-((1 / 2) / g)) ≤ 1 :=
    (eventually_mul_exp_neg_div_le _ hβ).and (eventually_mul_exp_neg_div_le _ (by norm_num))
  filter_upwards [siteDens_of_siteHyp hβ hν hν2, hsmall] with g hSD hg12
  obtain ⟨h1, h2⟩ := hg12
  intro ρ c C ti tj xi xj Cci σi Ccj σj Hi Hj svi svj hρ hρ1 hti hD5 z hzi hzj
  have hDi := hSD _ _ _ _ Hi
  have hDj := hSD _ _ _ _ Hj
  have hkD := half_le_mom_mul_dist hDi hρ1 hzi hti hD5
  have e1 : Real.exp (-β / g) = Real.exp (-(β / g)) := by rw [neg_div]
  have e2 : Real.exp (-(1 / (2 * g))) = Real.exp (-((1 / 2) / g)) := by rw [div_div]
  have hp1 := Real.exp_pos (-(β / g))
  have hp2 := Real.exp_pos (-((1 / 2) / g))
  have hβg : Real.exp (-β / g) < 1 / 32 := by
    rw [e1]; nlinarith [mul_nonneg hC₁.le hp1.le]
  have hε : densEps g β ≤ 1 / (2 * (C₁ + 1)) := by
    rw [densEps, e1, e2, le_div_iff₀ (by positivity)]; nlinarith
  have hε1 : densEps g β ≤ 1 := hε.trans (by rw [div_le_one (by positivity)]; linarith)
  have hε2 : 2 * C₁ * densEps g β ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 2 * C₁)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hK3 := besselK0_le_three_Lfun hkD
  calc ‖pairEntry svi svj z‖
      ≤ C ^ 2 * (1 + 2 * C₁ * densEps g β) * besselK0 ((Complex.exp z).re * dist xi xj) :=
        hQ g β ρ c C ti tj xi xj _ _ svi svj z hDi hDj hρ hρ1 hβg hε1 hzi hzj hkD
    _ ≤ C ^ 2 * 2 * (3 * Lfun ((Complex.exp z).re * dist xi xj)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C)) hK3
          (LTFixedRank.besselK0_nonneg _) (by positivity)
    _ = _ := by ring

/-- **(PE3) The neutral-receiving bound** (paper, lines 1866–1872, used for (offsum)). There is
`c' > 0` such that for small `g` the following holds. Let two wells satisfy the site hypotheses,
with a site vector `svi` of the first (with the constants `ρ ≤ 1, c, C`), `|log t_i| ≤ 1` and
center distance `D = |x_i − x_j| ≥ 5`, and let `z` lie in both half disks `siteDisk (ρ/2)`. Then
for every measurable `h` which is neutral for the second site, `∫ h dμ_j = 0`, with
`‖h‖_{L²(μ_j)} ≤ 1`,
`‖∫ h u_i(z) dμ_j‖ ≤ e^{−c'/g} C L(Re(e^z) D)`,
where `u_i(z) = G_{e^z} f_i(z)` is the field of `svi`. The proof subtracts the central value of
the kernel: with `U = h μ_j`, of total mass zero, and `V = f_i(z)`,
`∫ h u_i(z) dμ_j = (2π)⁻¹ ∬ U(y) K₀(e^z |y − w|) V(w)`, and the bilinear estimate applies, with
the mean value bound for `K₀(e^z ·)` on displacements at most `D/4`, the concentration of `μ_j`
(template support and (B2)) and Cauchy–Schwarz for the moments of `U`, and the tails of the two
densities beyond `D/8`. -/
theorem pairEntry_neutral_le {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (ρ c C ti tj : ℝ) (xi xj : Plane) (Cci σi Ccj σj : Plane → ℝ),
        SiteHyp g ν β ti xi Cci σi → SiteHyp g ν β tj xj Ccj σj →
        ∀ svi : SiteVector g (Cci + σi) ρ c C,
        0 < ρ → ρ ≤ 1 → |Real.log ti| ≤ 1 → 5 ≤ dist xi xj →
        ∀ z ∈ siteDisk (Cci + σi) (ρ / 2), z ∈ siteDisk (Ccj + σj) (ρ / 2) →
        ∀ h : Plane → ℂ, Measurable h → IsNeutral (Ccj + σj) h →
          Integrable (fun y => ‖h y‖ ^ 2) (siteMeasure (Ccj + σj)) →
          ∫ y, ‖h y‖ ^ 2 ∂siteMeasure (Ccj + σj) ≤ 1 →
          ‖∫ y, h y * svi.field z y ∂siteMeasure (Ccj + σj)‖ ≤
            Real.exp (-(c' / g)) * C * Lfun ((Complex.exp z).re * dist xi xj) := by
  obtain ⟨A, hA, hN⟩ := norm_neutral_le_aux
  set c' := min β (1 / 4) / 2 with hc'
  have hm : 0 < min β (1 / 4) := lt_min hβ (by norm_num)
  have h1 : c' < β := by have := min_le_left β (1 / 4); rw [hc']; linarith
  have h2 : c' < 1 / 4 := by have := min_le_right β (1 / 4); rw [hc']; linarith
  refine ⟨c', by rw [hc']; linarith, ?_⟩
  filter_upwards [siteDens_of_siteHyp hβ hν hν2, eventually_mul_exp_neg_div_le 64 hβ,
    eventually_mul_exp_neg_div_le 12 (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_exp_le_exp (M := A) h1, eventually_mul_exp_le_exp (M := A) h2]
    with g hSD hb1 hb2 hb3 hb4
  intro ρ c C ti tj xi xj Cci σi Ccj σj Hi Hj svi hρ hρ1 hti hD5 z hzi hzj h hmeas hneu hi hh1
  have hDi := hSD _ _ _ _ Hi
  have hDj := hSD _ _ _ _ Hj
  have hkD := half_le_mom_mul_dist hDi hρ1 hzi hti hD5
  have e1 : Real.exp (-β / g) = Real.exp (-(β / g)) := by rw [neg_div]
  have e2 : Real.exp (-(1 / (4 * g))) = Real.exp (-((1 / 4) / g)) := by rw [div_div]
  have hβg : Real.exp (-β / g) < 1 / 32 := by rw [e1]; linarith
  have hε6 : 6 * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) ≤ 1 := by
    rw [e1, e2]; linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (svi.bound z (siteDisk_half_subset hρ hzi) 0)
  have hL0 : 0 ≤ Lfun ((Complex.exp z).re * dist xi xj) :=
    div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hAε : A * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) ≤ Real.exp (-(c' / g)) := by
    rw [e1, e2, mul_add]
    have := Real.exp_pos (-(c' / g))
    linarith
  refine (hN g β ρ c C ti tj xi xj _ _ svi z h hDi hDj hρ hρ1 hβg hε6 hzi hzj hkD hmeas hneu hi
    hh1).trans ?_
  calc A * C * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) *
        Lfun ((Complex.exp z).re * dist xi xj)
      = A * (Real.exp (-β / g) + Real.exp (-(1 / (4 * g)))) * C *
          Lfun ((Complex.exp z).re * dist xi xj) := by ring
    _ ≤ Real.exp (-(c' / g)) * C * Lfun ((Complex.exp z).re * dist xi xj) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAε hC0) hL0

end LTSmallExp.Comparison
