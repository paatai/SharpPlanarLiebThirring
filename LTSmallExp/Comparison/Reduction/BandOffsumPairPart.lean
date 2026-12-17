import LTSmallExp.Comparison.Reduction.BandOffsumPair
import LTSmallExp.Comparison.Reduction.BandOffsumShell
import LTSmallExp.Comparison.Reduction.OffsumActive

/-!
# Section 10: (offsum), the active pairs of one band (lines 1713–1725)

`PairPartStatement`: `Q` and `NᵀN` of a band with `BandSites.PairHyp` are bounded by
`e^{−K/16} Σ_{i ≠ j active} L(v_ij)²`.

For distinct active sites the entries are `|Q_kl(z)| ≤ 6C²L(Re(e^z) D_kl)` and
`‖N_{jk}(z)‖ ≤ 2π e^{−c'/g} C L(Re(e^z) D_jk)` (`BandSites.norm_Qm_le`,
`BandSites.norm_nCol_le`), `D_kl = κ|x_k − x_l| ≥ K/2`. On the band rectangle
`Re e^z ≥ 99/100 = λ`, so the shell estimate applies to `Q` and to the columns of `N`, and
`e^{−λD/4} L(Re(e^z) D)² ≤ 2e^{−D/5} L(v)²` since `v ≤ e^{2d} D`. For `NᵀN(z) = ⟨N(z̄), N(z)⟩`,
Hölder's inequality gives `‖NᵀN(z)‖^{3/2}_{𝔖_{3/2}} ≤ ‖N(z̄)‖³_{𝔖_3} + ‖N(z)‖³_{𝔖_3}`. At the
marks, `|(NᵀN)_kk(z_k)| ≤ Σ_j ‖N_{jk}(z_k)‖²` with `Re e^{z_k} = a_k` and
`L(a_k D_jk) ≤ L(v_jk)`; there the factor `e^{−2c'/g}` is the gain.

* `OffsumPair.exp_mul_Lfun_sq_le`: `e^{−λD/4} L(ρD)² ≤ 2e^{−D/5} L(v)²`.
* `OffsumPair.Facts`: the facts about a band used here.
* `OffsumPair.Facts.schattenPow_Qm_le`, `OffsumPair.schattenPow_NtN_le`,
  `OffsumPair.Facts.famSchattenPow_nFam_le`, `OffsumPair.Facts.sum_norm_NtN_diag_le`: the three
  parts of a band.
* `BandSites.pairPart_le`: `PairPartStatement`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

namespace OffsumPair

open OffsumShell (shellConst shellConst_pos)

/-! ### Real inequalities -/

theorem Lfun_sq_eq {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 = Real.exp (-(2 * v)) / (1 + v) := by
  rw [Lfun, div_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * -v = -(2 * v) by push_cast; ring]

/-- `e^{−λD/4} L(ρD)² ≤ 2e^{−D/5} L(v)²` for `λ = 99/100 ≤ ρ` and `0 ≤ v ≤ 101D/100`. -/
theorem exp_mul_Lfun_sq_le {D ρ v : ℝ} (hD : 0 ≤ D) (hρ : 99 / 100 ≤ ρ) (hv : 0 ≤ v)
    (hvD : v ≤ 101 / 100 * D) :
    Real.exp (-(99 / 100 / 4 * D)) * Lfun (ρ * D) ^ 2 ≤
      2 * Real.exp (-(D / 5)) * Lfun v ^ 2 := by
  have hρD : 0 ≤ ρ * D := mul_nonneg (by linarith) hD
  have hρD' : 99 / 100 * D ≤ ρ * D := mul_le_mul_of_nonneg_right hρ hD
  have h1 : 0 < 1 + ρ * D := by linarith
  have h2 : 0 < 1 + v := by linarith
  rw [Lfun_sq_eq hρD, Lfun_sq_eq hv, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h1 h2]
  have e1 : Real.exp (-(99 / 100 / 4 * D)) * Real.exp (-(2 * (ρ * D))) ≤
      Real.exp (-(D / 5)) * Real.exp (-(2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e2 : 1 + v ≤ 2 * (1 + ρ * D) := by linarith
  calc Real.exp (-(99 / 100 / 4 * D)) * Real.exp (-(2 * (ρ * D))) * (1 + v)
      ≤ Real.exp (-(D / 5)) * Real.exp (-(2 * v)) * (2 * (1 + ρ * D)) :=
        mul_le_mul e1 e2 h2.le (by positivity)
    _ = 2 * Real.exp (-(D / 5)) * Real.exp (-(2 * v)) * (1 + ρ * D) := by ring

/-- `L(ρD) ≤ e^{−λD}` for `λ = 99/100 ≤ ρ`. -/
theorem Lfun_le_exp {ρ D : ℝ} (hρ : 99 / 100 ≤ ρ) (hD : 0 ≤ D) :
    Lfun (ρ * D) ≤ Real.exp (-(99 / 100 * D)) := by
  have h0 : 0 ≤ ρ * D := mul_nonneg (by linarith) hD
  have hρD' : 99 / 100 * D ≤ ρ * D := mul_le_mul_of_nonneg_right hρ hD
  unfold Lfun
  exact (div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))).trans
    (Real.exp_le_exp.2 (by linarith))

/-- `e^{2d} ≤ 101/100` for `0 ≤ d ≤ 1/400`. -/
theorem exp_two_mul_le {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 400) :
    Real.exp (2 * d) ≤ 101 / 100 := by
  have h := Real.exp_bound' (x := 2 * d) (by linarith) (by linarith) (n := 1) one_pos
  norm_num [Finset.sum_range_one] at h
  linarith

/-- `Re e^z ≥ 99/100` on the band rectangle for `0 ≤ d ≤ 1/100`. -/
theorem re_exp_ge {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 100) {z : ℂ} (hz : z ∈ bandRect d) :
    99 / 100 ≤ (Complex.exp z).re := by
  obtain ⟨hx, hy⟩ := hz
  rw [Complex.exp_re]
  have h1 : 1 - 7 / 10 * d ≤ Real.exp z.re := by
    have := Real.add_one_le_exp z.re
    have := (abs_lt.1 hx).1
    linarith
  have h2 : 1 - (7 / 10 * d) ^ 2 / 2 ≤ Real.cos z.im := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have : z.im ^ 2 ≤ (7 / 10 * d) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy.le 2
    linarith
  have h3 : (7 / 10 * d) ^ 2 ≤ 1 / 10000 := by nlinarith
  have h4 : 0 ≤ 1 - (7 / 10 * d) ^ 2 / 2 := by linarith
  have h5 := mul_le_mul h1 h2 h4 (Real.exp_pos _).le
  nlinarith

/-- `|Im z| < π/4` on the band rectangle for `d ≤ 1`. -/
theorem abs_im_lt {d : ℝ} (hd : d ≤ 1) {z : ℂ} (hz : z ∈ bandRect d) :
    |z.im| < Real.pi / 4 := by
  have := Real.pi_gt_three
  linarith [hz.2]

theorem conj_mem_bandRect {d : ℝ} {z : ℂ} (hz : z ∈ bandRect d) : conj z ∈ bandRect d :=
  ⟨by rw [Complex.conj_re]; exact hz.1, by rw [Complex.conj_im, abs_neg]; exact hz.2⟩

/-- The band rectangle lies in the disk of a site with `|log p̂| ≤ 2d`, `34d/10 ≤ ρ`. -/
theorem mem_siteDisk_of_mem_bandRect {Y : Plane → ℝ} {d ρ : ℝ} (hd : 34 / 10 * d ≤ ρ)
    (hY : |Real.log (pole Y)| ≤ 2 * d) {z : ℂ} (hz : z ∈ bandRect d) : z ∈ siteDisk Y ρ := by
  obtain ⟨hx, hy⟩ := hz
  rw [siteDisk, mem_ball, Complex.dist_eq]
  have h1 := Complex.norm_le_abs_re_add_abs_im (z - ((Real.log (pole Y) : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1
  have h2 := abs_sub (z.re) (Real.log (pole Y))
  linarith

theorem ofReal_mem_siteDisk {Y : Plane → ℝ} {s r : ℝ} (h : |s - Real.log (pole Y)| < r) :
    (s : ℂ) ∈ siteDisk Y r := by
  rw [siteDisk, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact h

/-! ### Eventual bounds of the constants -/

theorem eventually_mul_exp_K_le (A : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, A * Real.exp (-(Scales.K g / 10)) ≤ Real.exp (-(Scales.K g / 16)) / 2 := by
  have h : Tendsto (fun g => Real.exp (3 / 80 * Scales.K g)) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp (Scales.tendsto_K.const_mul_atTop (by norm_num))
  filter_upwards [h.eventually_ge_atTop (2 * A)] with g hg
  have e : Real.exp (-(Scales.K g / 10)) =
      Real.exp (-(3 / 80 * Scales.K g)) * Real.exp (-(Scales.K g / 16)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp (3 / 80 * Scales.K g) * Real.exp (-(3 / 80 * Scales.K g)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 := Real.exp_pos (-(3 / 80 * Scales.K g))
  have h3 := Real.exp_pos (-(Scales.K g / 16))
  have h4 : A * Real.exp (-(3 / 80 * Scales.K g)) ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hg h2.le]
  rw [e, ← mul_assoc]
  calc A * Real.exp (-(3 / 80 * Scales.K g)) * Real.exp (-(Scales.K g / 16))
      ≤ 1 / 2 * Real.exp (-(Scales.K g / 16)) := mul_le_mul_of_nonneg_right h4 h3.le
    _ = _ := by ring

theorem eventually_mul_exp_sq_le (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g in 𝓝[>] 0, A * Real.exp (-(c / g)) ^ 2 ≤ Real.exp (-(Scales.K g / 16)) / 2 := by
  have h1 : Tendsto (fun g : ℝ => Real.exp (c * g⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  filter_upwards [h1.eventually_ge_atTop (2 * A),
    eventually_rpow_le (a := 961 / 1000) (by norm_num) (by linarith : (0 : ℝ) < 16 * c),
    self_mem_nhdsWithin] with g hA hKg (hg : 0 < g)
  have hK : Scales.K g / 16 ≤ c / g := by
    have e : Scales.K g * g = g ^ (961 / 1000 : ℝ) := by
      rw [show Scales.K g = g ^ (-(39 / 1000 : ℝ)) from rfl, ← Real.rpow_add_one hg.ne']
      norm_num
    rw [div_le_div_iff₀ (by norm_num) hg]
    linarith
  have h2 : Real.exp (-(c / g)) ≤ Real.exp (-(Scales.K g / 16)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (c * g⁻¹) * Real.exp (-(c / g)) = 1 := by
    rw [← Real.exp_add, div_eq_mul_inv]
    simp
  have h4 := Real.exp_pos (-(c / g))
  have h5 : A * Real.exp (-(c / g)) ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hA h4.le]
  calc A * Real.exp (-(c / g)) ^ 2 = A * Real.exp (-(c / g)) * Real.exp (-(c / g)) := by ring
    _ ≤ 1 / 2 * Real.exp (-(c / g)) := mul_le_mul_of_nonneg_right h5 h4.le
    _ ≤ Real.exp (-(Scales.K g / 16)) / 2 := by linarith

/-! ### The sites of a band -/

section Band

variable {ι : Type*}

theorem site_mem (S : BandSites ι) (k : Fin S.nAct) : S.site k ∈ S.active := (S.enum k).2

theorem site_injective (S : BandSites ι) : Function.Injective S.site := fun _ _ h =>
  S.enum.injective (Subtype.ext h)

theorem sum_site (S : BandSites ι) (f : ι → ℝ) : ∑ k, f (S.site k) = ∑ i ∈ S.active, f i := by
  rw [← Finset.sum_coe_sort S.active]
  exact Equiv.sum_comp S.enum (fun i => f i.1)

open Classical in
theorem pairSum_eq' (S : BandSites ι) : S.pairSum =
    ∑ k, ∑ j ∈ S.active, if S.site k ≠ j then Lfun (vdist S.pl S.x (S.site k) j) ^ 2 else 0 :=
  (sum_site S fun i => ∑ j ∈ S.active, if i ≠ j then Lfun (vdist S.pl S.x i j) ^ 2 else 0).symm

open Classical in
theorem pairSum_eq (S : BandSites ι) : S.pairSum =
    ∑ k, ∑ m, if S.site k ≠ S.site m then
      Lfun (vdist S.pl S.x (S.site k) (S.site m)) ^ 2 else 0 := by
  rw [pairSum_eq']
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (sum_site S fun j => if S.site k ≠ j then Lfun (vdist S.pl S.x (S.site k) j) ^ 2 else 0).symm

open Classical in
theorem pairSum_nonneg (S : BandSites ι) : 0 ≤ S.pairSum :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The facts about a band used for its active pairs: `PairHyp`, the site densities in physical
and band units, `d ≤ min(1/400, ρ/10)` and `K ≥ 10`. -/
structure Facts (S : BandSites ι) (κc : BandConsts) (ν β : ℝ) : Prop where
  pair : S.PairHyp κc ν β
  sd : ∀ i, PairEntry.SiteDens S.g β (S.t i) (S.x i) (S.Y i)
  sdb : ∀ i, PairEntry.SiteDens S.g β (S.t i / S.κ) (S.κ • S.x i) (S.bs (S.Y i))
  d_nonneg : 0 ≤ Scales.d₀' S.g
  d_le : Scales.d₀' S.g ≤ 1 / 400
  d_le_ρ : Scales.d₀' S.g ≤ κc.ρ / 10
  K_ge : 10 ≤ Scales.K S.g
  ρ_pos : 0 < κc.ρ
  ρ_le : κc.ρ ≤ 1
  C_nonneg : 0 ≤ κc.Cξ

namespace Facts

variable {S : BandSites ι} {κc : BandConsts} {ν β : ℝ} (hF : Facts S κc ν β)
include hF

theorem κ_pos : 0 < S.κ := hF.pair.vec.κ_pos

theorem pl_pos (i : ι) : 0 < S.pl i := by
  rw [hF.pair.pl_eq]
  exact (hF.sd i).pole_pos

theorem a_pos (i : ι) : 0 < S.a i := div_pos (hF.pl_pos i) hF.κ_pos

theorem log_pole_bs (i : ι) : Real.log (pole (S.bs (S.Y i))) = Real.log (S.a i) := by
  rw [S.pole_bs hF.κ_pos, ← hF.pair.pl_eq, BandSites.a, div_eq_inv_mul]

theorem a_le {i : ι} (hi : i ∈ S.active) : S.a i ≤ 101 / 100 := by
  have h := (abs_le.1 (hF.pair.mark i hi)).2
  calc S.a i = Real.exp (Real.log (S.a i)) := (Real.exp_log (hF.a_pos i)).symm
    _ ≤ Real.exp (2 * Scales.d₀' S.g) := Real.exp_le_exp.2 h
    _ ≤ 101 / 100 := exp_two_mul_le hF.d_nonneg hF.d_le

theorem abs_log_t_le {i : ι} (hi : i ∈ S.active) : |Real.log (S.t i / S.κ)| ≤ 1 := by
  have ht := (hF.sd i).t_pos
  have hp := (hF.sd i).pole_pos
  have hκ := hF.κ_pos
  have e : Real.log (S.t i / S.κ) =
      Real.log (S.a i) - Real.log (pole (S.Y i) / S.t i) := by
    rw [BandSites.a, hF.pair.pl_eq, Real.log_div ht.ne' hκ.ne', Real.log_div hp.ne' hκ.ne',
      Real.log_div hp.ne' ht.ne']
    ring
  rw [e]
  have h1 := hF.pair.mark i hi
  have h2 := (hF.sd i).pole_near
  have h3 := hF.d_le
  calc |Real.log (S.a i) - Real.log (pole (S.Y i) / S.t i)|
      ≤ |Real.log (S.a i)| + |Real.log (pole (S.Y i) / S.t i)| := abs_sub _ _
    _ ≤ 1 := by linarith

theorem mem_disk {i : ι} (hi : i ∈ S.active) {z : ℂ} (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2) := by
  have := hF.d_le_ρ
  have := hF.ρ_pos
  refine mem_siteDisk_of_mem_bandRect (by linarith) ?_ hz
  rw [hF.log_pole_bs]
  exact hF.pair.mark i hi

theorem mem_disk_mark {i j : ι} (hi : i ∈ S.active) (hj : j ∈ S.active) :
    ((Real.log (S.a i) : ℝ) : ℂ) ∈ siteDisk (S.bs (S.Y j)) (κc.ρ / 2) := by
  apply ofReal_mem_siteDisk
  rw [hF.log_pole_bs]
  have := hF.pair.mark i hi
  have := hF.pair.mark j hj
  have := hF.d_le_ρ
  have := hF.ρ_pos
  calc |Real.log (S.a i) - Real.log (S.a j)| ≤ |Real.log (S.a i)| + |Real.log (S.a j)| :=
        abs_sub _ _
    _ < κc.ρ / 2 := by linarith

theorem five_le_D {i j : ι} (hi : i ∈ S.active) (hj : j ∈ S.active) (hij : i ≠ j) :
    5 ≤ S.κ * dist (S.x i) (S.x j) := by
  have := hF.pair.sep i hi j hj hij
  have := hF.K_ge
  linarith

theorem dist_xb (i j : ι) : dist (S.xb i) (S.xb j) = S.κ * dist (S.x i) (S.x j) := by
  rw [BandSites.xb, BandSites.xb, dist_smul₀, Real.norm_of_nonneg hF.κ_pos.le]

theorem one_le_dist_xb {i j : ι} (hi : i ∈ S.active) (hj : j ∈ S.active) (hij : i ≠ j) :
    1 ≤ dist (S.xb i) (S.xb j) := by
  rw [hF.dist_xb]
  linarith [hF.five_le_D hi hj hij]

theorem vdist_nonneg (i j : ι) : 0 ≤ vdist S.pl S.x i j :=
  mul_nonneg (le_min (hF.pl_pos i).le (hF.pl_pos j).le) dist_nonneg

theorem vdist_le_mul (i j : ι) : vdist S.pl S.x i j ≤ S.a i * (S.κ * dist (S.x i) (S.x j)) := by
  have hκ := hF.κ_pos.ne'
  have e : S.a i * (S.κ * dist (S.x i) (S.x j)) = S.pl i * dist (S.x i) (S.x j) := by
    rw [BandSites.a]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg

/-- The comparison of a pair: `e^{−λD/4} L(ρD)² ≤ 2e^{−K/10} L(v)²` for `ρ ≥ λ = 99/100`. -/
theorem pair_le {i j : ι} (hi : i ∈ S.active) (hj : j ∈ S.active) (hij : i ≠ j) {ρ : ℝ}
    (hρ : 99 / 100 ≤ ρ) :
    Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x i) (S.x j)))) *
        Lfun (ρ * (S.κ * dist (S.x i) (S.x j))) ^ 2 ≤
      2 * Real.exp (-(Scales.K S.g / 10)) * Lfun (vdist S.pl S.x i j) ^ 2 := by
  have hD := hF.pair.sep i hi j hj hij
  have hD0 : 0 ≤ S.κ * dist (S.x i) (S.x j) := mul_nonneg hF.κ_pos.le dist_nonneg
  have hv : vdist S.pl S.x i j ≤ 101 / 100 * (S.κ * dist (S.x i) (S.x j)) :=
    (hF.vdist_le_mul i j).trans (mul_le_mul_of_nonneg_right (hF.a_le hi) hD0)
  refine (exp_mul_Lfun_sq_le hD0 hρ (hF.vdist_nonneg i j) hv).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by norm_num)) (sq_nonneg _)
  linarith

theorem dens_memLp (i : ι) : MemLp (dens (S.bs (S.Y i))) 2 :=
  memLp_two_of_le (hF.sdb i).measurable (hF.sdb i).nonneg (hF.sdb i).integrable
    (hF.pair.dens_bdd i).choose_spec

/-! ### `Q` -/

theorem norm_Qm_le' (hPN : PairNormBounds S.g ν β) {k m : Fin S.nAct} (hkm : k ≠ m) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    ‖S.Qm κc z k m‖ ≤ 6 * κc.Cξ ^ 2 *
      Lfun ((Complex.exp z).re * (S.κ * dist (S.x (S.site k)) (S.x (S.site m)))) :=
  S.norm_Qm_le hPN hF.pair.vec hF.pair.site hF.ρ_pos hF.ρ_le hF.dens_memLp hkm
    (hF.abs_log_t_le (site_mem S k))
    (hF.five_le_D (site_mem S k) (site_mem S m) fun h => hkm (site_injective S h))
    (hF.mem_disk (site_mem S k) hz) (hF.mem_disk (site_mem S m) hz)
    (abs_im_lt (by linarith [hF.d_le]) hz)

open Classical in
/-- **`Q` on the band rectangle**: `‖Q(z)‖³_{𝔖_3} ≤ C_λ M · M² · 2e^{−K/10} Σ L(v_ij)²`,
`M = 6C²`. -/
theorem schattenPow_Qm_le (hPN : PairNormBounds S.g ν β) {z : ℂ}
    (hz : z ∈ bandRect (Scales.d₀' S.g)) :
    schattenPow 3 (S.Qm κc z) ≤ shellConst (99 / 100) * (6 * κc.Cξ ^ 2) *
      ((6 * κc.Cξ ^ 2) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)))) * S.pairSum := by
  have hρz := re_exp_ge hF.d_nonneg (by linarith [hF.d_le]) hz
  have hM : 0 ≤ 6 * κc.Cξ ^ 2 := by positivity
  have hQkk : ∀ k, S.Qm κc z k k = 0 := fun k => by simp [BandSites.Qm]
  have henv : ∀ k m : Fin S.nAct, ‖S.Qm κc z k m‖ ≤
      6 * κc.Cξ ^ 2 * Real.exp (-(99 / 100 * dist (S.xb (S.site k)) (S.xb (S.site m)))) := by
    intro k m
    by_cases hkm : k = m
    · subst hkm
      rw [hQkk, norm_zero]
      positivity
    · refine (hF.norm_Qm_le' hPN hkm hz).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [hF.dist_xb]
      exact Lfun_le_exp hρz (mul_nonneg hF.κ_pos.le dist_nonneg)
  refine (OffsumShell.schattenPow_three_le_of_decay (fun k => S.xb (S.site k)) (S.Qm κc z) hM
    (by norm_num) (fun k m hkm => hF.one_le_dist_xb (site_mem S k) (site_mem S m)
      fun h => hkm (site_injective S h)) henv).trans ?_
  rw [mul_assoc (shellConst (99 / 100) * (6 * κc.Cξ ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (shellConst_pos (by norm_num)).le hM)
  have hterm : ∀ k m : Fin S.nAct,
      Real.exp (-(99 / 100 / 4 * dist (S.xb (S.site k)) (S.xb (S.site m)))) *
          ‖S.Qm κc z k m‖ ^ 2 ≤
        (6 * κc.Cξ ^ 2) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10))) *
          (if S.site k ≠ S.site m then Lfun (vdist S.pl S.x (S.site k) (S.site m)) ^ 2
            else 0) := by
    intro k m
    by_cases hkm : k = m
    · subst hkm
      simp [hQkk]
    · have hs : S.site k ≠ S.site m := fun h => hkm (site_injective S h)
      rw [ite_eq_left_iff.2 (fun h => absurd hs h), hF.dist_xb]
      have hQ := hF.norm_Qm_le' hPN hkm hz
      have hL := hF.pair_le (site_mem S k) (site_mem S m) hs hρz
      calc Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x (S.site k)) (S.x (S.site m))))) *
            ‖S.Qm κc z k m‖ ^ 2
          ≤ Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x (S.site k)) (S.x (S.site m))))) *
            (6 * κc.Cξ ^ 2 * Lfun ((Complex.exp z).re *
              (S.κ * dist (S.x (S.site k)) (S.x (S.site m))))) ^ 2 := by
            gcongr
        _ = (6 * κc.Cξ ^ 2) ^ 2 *
            (Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x (S.site k)) (S.x (S.site m))))) *
              Lfun ((Complex.exp z).re * (S.κ * dist (S.x (S.site k)) (S.x (S.site m)))) ^ 2) := by
            ring
        _ ≤ (6 * κc.Cξ ^ 2) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)) *
              Lfun (vdist S.pl S.x (S.site k) (S.site m)) ^ 2) :=
            mul_le_mul_of_nonneg_left hL (sq_nonneg _)
        _ = _ := by ring
  calc ∑ m, ∑ k, Real.exp (-(99 / 100 / 4 * dist (S.xb (S.site k)) (S.xb (S.site m)))) *
          ‖S.Qm κc z k m‖ ^ 2
      ≤ ∑ m, ∑ k, (6 * κc.Cξ ^ 2) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10))) *
          (if S.site k ≠ S.site m then Lfun (vdist S.pl S.x (S.site k) (S.site m)) ^ 2
            else 0) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => hterm k m
    _ = _ := by
        rw [Finset.sum_comm, pairSum_eq S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]

end Facts

/-! ### `NᵀN` -/

/-- The columns `(N_{jk}(w))_{j active}` of `N(w)`. -/
def nFam (S : BandSites ι) (κc : BandConsts) (w : ℂ) (k : Fin S.nAct) :
    PiLp 2 (fun _ : ↥S.active => L2C) :=
  WithLp.toLp 2 fun j => S.nCol κc j.1 (S.site k) w

/-- `NᵀN(z) = ⟨N(z̄), N(z)⟩`. -/
theorem NtN_eq_sesqMatrix (S : BandSites ι) (κc : BandConsts) (z : ℂ) :
    S.NtN κc z =
      sesqMatrix (nFam S κc (conj z)) (ContinuousLinearMap.id ℂ _) (nFam S κc z) := by
  ext k l
  rw [BandSites.NtN, Matrix.of_apply, sesqMatrix, Matrix.of_apply, ContinuousLinearMap.id_apply,
    PiLp.inner_apply, ← Finset.sum_coe_sort S.active]
  rfl

/-- **Hölder for `NᵀN`**: `‖NᵀN(z)‖^{3/2}_{𝔖_{3/2}} ≤ ‖N(z̄)‖³_{𝔖_3} + ‖N(z)‖³_{𝔖_3}`. -/
theorem schattenPow_NtN_le (S : BandSites ι) (κc : BandConsts) (z : ℂ) :
    schattenPow (3 / 2) (S.NtN κc z) ≤
      famSchattenPow ℂ 3 (nFam S κc (conj z)) + famSchattenPow ℂ 3 (nFam S κc z) := by
  rw [NtN_eq_sesqMatrix]
  refine (schattenPow_sesqMatrix_le (p := 3) (q := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ _).trans ?_
  have ha := famSchattenPow_nonneg (𝕜 := ℂ) 3 (nFam S κc (conj z))
  have hb := famSchattenPow_nonneg (𝕜 := ℂ) 3 (nFam S κc z)
  have hn : ‖ContinuousLinearMap.id ℂ (PiLp 2 fun _ : ↥S.active => L2C)‖ ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) ContinuousLinearMap.norm_id_le (by norm_num)
  have hn0 : 0 ≤ ‖ContinuousLinearMap.id ℂ (PiLp 2 fun _ : ↥S.active => L2C)‖ ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have e : ∀ c : ℝ, 0 ≤ c → (c ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) = Real.sqrt c := fun c hc => by
    rw [← Real.rpow_mul hc, Real.sqrt_eq_rpow]
    norm_num
  rw [famSchattenNorm, famSchattenNorm, e _ ha, e _ hb]
  have hsa := Real.sqrt_nonneg (famSchattenPow ℂ 3 (nFam S κc (conj z)))
  have hsb := Real.sqrt_nonneg (famSchattenPow ℂ 3 (nFam S κc z))
  nlinarith [sq_nonneg (Real.sqrt (famSchattenPow ℂ 3 (nFam S κc (conj z))) -
      Real.sqrt (famSchattenPow ℂ 3 (nFam S κc z))), Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_le_mul_of_nonneg_right hn (mul_nonneg hsa hsb)]

namespace Facts

variable {S : BandSites ι} {κc : BandConsts} {ν β : ℝ} (hF : Facts S κc ν β)
include hF

theorem norm_nCol_le' {c' : ℝ} (hPNe : PairNeutralBounds S.g ν β c') {i j : ι}
    (hi : i ∈ S.active) (hj : j ∈ S.active) (hij : i ≠ j) {w : ℂ}
    (hwi : w ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2)) (hwj : w ∈ siteDisk (S.bs (S.Y j)) (κc.ρ / 2))
    (hw : |w.im| < Real.pi / 4) :
    ‖S.nCol κc j i w‖ ≤ 2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ *
      Lfun ((Complex.exp w).re * (S.κ * dist (S.x i) (S.x j)))) :=
  S.norm_nCol_le hPNe hF.pair.vec hF.pair.site hF.ρ_pos hF.ρ_le hF.sdb hF.pair.dens_bdd
    (hF.abs_log_t_le hi) (hF.five_le_D hi hj hij) hwi hwj hw

open Classical in
/-- **The columns of `N` on the band rectangle**:
`‖N(w)‖³_{𝔖_3} ≤ C_λ M · M² · 2e^{−K/10} Σ L(v_ij)²`, `M = 2πC`. -/
theorem famSchattenPow_nFam_le {c' : ℝ} (hPNe : PairNeutralBounds S.g ν β c')
    (hc' : 0 ≤ c' / S.g) {w : ℂ} (hw : w ∈ bandRect (Scales.d₀' S.g)) :
    famSchattenPow ℂ 3 (nFam S κc w) ≤ shellConst (99 / 100) * (2 * Real.pi * κc.Cξ) *
      ((2 * Real.pi * κc.Cξ) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)))) * S.pairSum := by
  have hρw := re_exp_ge hF.d_nonneg (by linarith [hF.d_le]) hw
  have hwim := abs_im_lt (by linarith [hF.d_le]) hw
  have hC := hF.C_nonneg
  have hM : 0 ≤ 2 * Real.pi * κc.Cξ := by positivity
  have he : Real.exp (-(c' / S.g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hentry : ∀ (k : Fin S.nAct) (j : ι), j ∈ S.active → j ≠ S.site k →
      ‖S.nCol κc j (S.site k) w‖ ≤ 2 * Real.pi * κc.Cξ *
        Lfun ((Complex.exp w).re * (S.κ * dist (S.x (S.site k)) (S.x j))) := by
    intro k j hj hjk
    refine (hF.norm_nCol_le' hPNe (site_mem S k) hj (Ne.symm hjk) (hF.mem_disk (site_mem S k) hw)
      (hF.mem_disk hj hw) hwim).trans ?_
    have hL := Lfun_nonneg ((Complex.exp w).re * (S.κ * dist (S.x (S.site k)) (S.x j)))
    calc 2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ *
          Lfun ((Complex.exp w).re * (S.κ * dist (S.x (S.site k)) (S.x j))))
        ≤ 2 * Real.pi * (1 * κc.Cξ *
          Lfun ((Complex.exp w).re * (S.κ * dist (S.x (S.site k)) (S.x j)))) := by
          gcongr
      _ = _ := by ring
  have hzero : ∀ k : Fin S.nAct, S.nCol κc (S.site k) (S.site k) w = 0 := fun k => by
    simp [BandSites.nCol]
  have henv : ∀ (j : ↥S.active) (k : Fin S.nAct), ‖(nFam S κc w k).ofLp j‖ ≤
      2 * Real.pi * κc.Cξ * Real.exp (-(99 / 100 * dist (S.xb j.1) (S.xb (S.site k)))) := by
    intro j k
    show ‖S.nCol κc j.1 (S.site k) w‖ ≤ _
    by_cases hjk : j.1 = S.site k
    · rw [hjk, hzero, norm_zero]
      positivity
    · refine (hentry k j.1 j.2 hjk).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [hF.dist_xb, dist_comm (S.x j.1)]
      exact Lfun_le_exp hρw (mul_nonneg hF.κ_pos.le dist_nonneg)
  refine (OffsumShell.famSchattenPow_three_le_of_decay (𝕜 := ℂ) (fun j : ↥S.active => S.xb j.1)
    (fun k => S.xb (S.site k)) (nFam S κc w) hM (by norm_num)
    (fun j j' hjj' => hF.one_le_dist_xb j.2 j'.2 fun h => hjj' (Subtype.ext h))
    (fun k k' hkk' => hF.one_le_dist_xb (site_mem S k) (site_mem S k')
      fun h => hkk' (site_injective S h)) henv).trans ?_
  rw [mul_assoc (shellConst (99 / 100) * (2 * Real.pi * κc.Cξ))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (shellConst_pos (by norm_num)).le hM)
  have hterm : ∀ (k : Fin S.nAct) (j : ↥S.active),
      Real.exp (-(99 / 100 / 4 * dist (S.xb j.1) (S.xb (S.site k)))) *
          ‖(nFam S κc w k).ofLp j‖ ^ 2 ≤
        (2 * Real.pi * κc.Cξ) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10))) *
          (if S.site k ≠ j.1 then Lfun (vdist S.pl S.x (S.site k) j.1) ^ 2 else 0) := by
    intro k j
    show Real.exp (-(99 / 100 / 4 * dist (S.xb j.1) (S.xb (S.site k)))) *
        ‖S.nCol κc j.1 (S.site k) w‖ ^ 2 ≤ _
    by_cases hjk : j.1 = S.site k
    · rw [hjk, hzero]
      simp
    · have hs : S.site k ≠ j.1 := Ne.symm hjk
      rw [ite_eq_left_iff.2 (fun h => absurd hs h), hF.dist_xb, dist_comm (S.x j.1)]
      have hN := hentry k j.1 j.2 hjk
      have hL := hF.pair_le (site_mem S k) j.2 hs hρw
      calc Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x (S.site k)) (S.x j.1)))) *
            ‖S.nCol κc j.1 (S.site k) w‖ ^ 2
          ≤ Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x (S.site k)) (S.x j.1)))) *
            (2 * Real.pi * κc.Cξ *
              Lfun ((Complex.exp w).re * (S.κ * dist (S.x (S.site k)) (S.x j.1)))) ^ 2 := by
            gcongr
        _ = (2 * Real.pi * κc.Cξ) ^ 2 *
            (Real.exp (-(99 / 100 / 4 * (S.κ * dist (S.x (S.site k)) (S.x j.1)))) *
              Lfun ((Complex.exp w).re * (S.κ * dist (S.x (S.site k)) (S.x j.1))) ^ 2) := by
            ring
        _ ≤ (2 * Real.pi * κc.Cξ) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)) *
              Lfun (vdist S.pl S.x (S.site k) j.1) ^ 2) :=
            mul_le_mul_of_nonneg_left hL (sq_nonneg _)
        _ = _ := by ring
  calc ∑ k, ∑ j : ↥S.active, Real.exp (-(99 / 100 / 4 * dist (S.xb j.1) (S.xb (S.site k)))) *
          ‖(nFam S κc w k).ofLp j‖ ^ 2
      ≤ ∑ k, ∑ j : ↥S.active, (2 * Real.pi * κc.Cξ) ^ 2 *
          (2 * Real.exp (-(Scales.K S.g / 10))) *
          (if S.site k ≠ j.1 then Lfun (vdist S.pl S.x (S.site k) j.1) ^ 2 else 0) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hterm k j
    _ = _ := by
        rw [pairSum_eq' S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_coe_sort S.active]

open Classical in
/-- **The diagonal of `NᵀN` at a mark**: `|(NᵀN)_kk(z_k)| ≤ (2πe^{−c'/g}C)² Σ_j L(v_kj)²`. -/
theorem norm_NtN_diag_le {c' : ℝ} (hPNe : PairNeutralBounds S.g ν β c') (k : Fin S.nAct) :
    ‖S.NtN κc (S.zmk k) k k‖ ≤ (2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ)) ^ 2 *
      ∑ j ∈ S.active, if S.site k ≠ j then Lfun (vdist S.pl S.x (S.site k) j) ^ 2 else 0 := by
  have hk := site_mem S k
  have hre : (Complex.exp ((Real.log (S.a (S.site k)) : ℝ) : ℂ)).re = S.a (S.site k) := by
    rw [Complex.exp_ofReal_re, Real.exp_log (hF.a_pos _)]
  rw [BandSites.NtN, Matrix.of_apply, Complex.conj_ofReal, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  by_cases hjk : j = S.site k
  · subst hjk
    simp [BandSites.nCol]
  · have hs : S.site k ≠ j := Ne.symm hjk
    rw [ite_eq_left_iff.2 (fun h => absurd hs h)]
    have hN := hF.norm_nCol_le' hPNe hk hj hs (hF.mem_disk_mark hk hk) (hF.mem_disk_mark hk hj)
      (by rw [Complex.ofReal_im, abs_zero]; positivity)
    rw [hre] at hN
    have hL : Lfun (S.a (S.site k) * (S.κ * dist (S.x (S.site k)) (S.x j))) ≤
        Lfun (vdist S.pl S.x (S.site k) j) :=
      Lfun_le_of_le (hF.vdist_nonneg _ _) (hF.vdist_le_mul _ _)
    have hC := hF.C_nonneg
    have h0 := norm_nonneg (S.nCol κc j (S.site k) ((S.zmk k : ℝ) : ℂ))
    calc ‖S.nCol κc j (S.site k) ((S.zmk k : ℝ) : ℂ)‖ ^ 2
        ≤ (2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ *
            Lfun (vdist S.pl S.x (S.site k) j))) ^ 2 := by
          gcongr
          exact hN.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL
            (mul_nonneg (Real.exp_pos _).le hC)) (by positivity))
      _ = _ := by ring

theorem sum_norm_NtN_diag_le {c' : ℝ} (hPNe : PairNeutralBounds S.g ν β c') :
    ∑ k, ‖S.NtN κc (S.zmk k) k k‖ ≤
      (2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ)) ^ 2 * S.pairSum := by
  rw [pairSum_eq' S, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hF.norm_NtN_diag_le hPNe k

end Facts

end Band

end OffsumPair

open OffsumPair OffsumShell in
/-- **(offsum), the active pairs of one band** (lines 1713–1725). -/
theorem BandSites.pairPart_le : PairPartStatement := by
  intro β ν hβ hν hν2 κc hρ hρ1 hC
  obtain ⟨c', hc', hneu⟩ := pairEntry_neutral_le hβ hν hν2
  set A₁ : ℝ := shellConst (99 / 100) * (6 * κc.Cξ ^ 2) * ((6 * κc.Cξ ^ 2) ^ 2 * 2) +
    2 * (shellConst (99 / 100) * (2 * Real.pi * κc.Cξ) * ((2 * Real.pi * κc.Cξ) ^ 2 * 2))
    with hA₁
  set A₂ : ℝ := (2 * Real.pi * κc.Cξ) ^ 2 with hA₂
  have hev_d : ∀ᶠ g in 𝓝[>] 0, Scales.d₀' g ≤ min (1 / 400) (κc.ρ / 10) :=
    eventually_rpow_le (a := 30 / 1000) (by norm_num) (lt_min (by norm_num) (by linarith))
  filter_upwards [pairEntry_norm_le hβ hν hν2, hneu, PairEntry.siteDens_of_siteHyp hβ hν hν2,
    hev_d, Scales.tendsto_K.eventually_ge_atTop 10, eventually_mul_exp_K_le A₁,
    eventually_mul_exp_sq_le A₂ hc', self_mem_nhdsWithin]
    with g hPN hPNe hSDf hd hK hE₁ hE₂ (hg : 0 < g)
  intro ι _ S hSg hP
  subst hSg
  have hF : Facts S κc ν β :=
    { pair := hP
      sd := fun i => hSDf _ _ _ _ (hP.site i)
      sdb := fun i => by
        have h := hSDf _ _ _ _ ((hP.site i).rescale_origin hP.vec.κ_pos)
        rwa [← S.bs_Y_eq i] at h
      d_nonneg := Real.rpow_nonneg hg.le _
      d_le := hd.trans (min_le_left _ _)
      d_le_ρ := hd.trans (min_le_right _ _)
      K_ge := hK
      ρ_pos := hρ
      ρ_le := hρ1
      C_nonneg := hC.le }
  have hps := pairSum_nonneg S
  have hcg : 0 ≤ c' / S.g := div_nonneg hc'.le hg.le
  rw [BandSites.offQN]
  have h1 : (⨆ z ∈ bandRect (Scales.d₀' S.g), ENNReal.ofReal (schattenPow 3 (S.Qm κc z) +
      schattenPow (3 / 2) (S.NtN κc z))) ≤
        ENNReal.ofReal (Real.exp (-(Scales.K S.g / 16)) / 2 * S.pairSum) := by
    refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_
    have hQ := hF.schattenPow_Qm_le hPN hz
    have hN := schattenPow_NtN_le S κc z
    have hP1 := hF.famSchattenPow_nFam_le hPNe hcg (conj_mem_bandRect hz)
    have hP2 := hF.famSchattenPow_nFam_le hPNe hcg hz
    calc schattenPow 3 (S.Qm κc z) + schattenPow (3 / 2) (S.NtN κc z)
        ≤ shellConst (99 / 100) * (6 * κc.Cξ ^ 2) *
            ((6 * κc.Cξ ^ 2) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)))) * S.pairSum +
          (shellConst (99 / 100) * (2 * Real.pi * κc.Cξ) *
            ((2 * Real.pi * κc.Cξ) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)))) * S.pairSum +
          shellConst (99 / 100) * (2 * Real.pi * κc.Cξ) *
            ((2 * Real.pi * κc.Cξ) ^ 2 * (2 * Real.exp (-(Scales.K S.g / 10)))) * S.pairSum) :=
          add_le_add hQ (hN.trans (add_le_add hP1 hP2))
      _ = A₁ * Real.exp (-(Scales.K S.g / 10)) * S.pairSum := by rw [hA₁]; ring
      _ ≤ Real.exp (-(Scales.K S.g / 16)) / 2 * S.pairSum := mul_le_mul_of_nonneg_right hE₁ hps
  have h2 : ∑ k, ENNReal.ofReal ‖S.NtN κc (S.zmk k) k k‖ ≤
      ENNReal.ofReal (Real.exp (-(Scales.K S.g / 16)) / 2 * S.pairSum) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
    refine ENNReal.ofReal_le_ofReal ((hF.sum_norm_NtN_diag_le hPNe).trans ?_)
    calc (2 * Real.pi * (Real.exp (-(c' / S.g)) * κc.Cξ)) ^ 2 * S.pairSum
        = A₂ * Real.exp (-(c' / S.g)) ^ 2 * S.pairSum := by rw [hA₂]; ring
      _ ≤ Real.exp (-(Scales.K S.g / 16)) / 2 * S.pairSum := mul_le_mul_of_nonneg_right hE₂ hps
  calc _ ≤ ENNReal.ofReal (Real.exp (-(Scales.K S.g / 16)) / 2 * S.pairSum) +
        ENNReal.ofReal (Real.exp (-(Scales.K S.g / 16)) / 2 * S.pairSum) := add_le_add h1 h2
    _ = ENNReal.ofReal (Real.exp (-(Scales.K S.g / 16)) * S.pairSum) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end LTSmallExp.Comparison
