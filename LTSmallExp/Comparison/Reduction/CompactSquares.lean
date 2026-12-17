import LTSmallExp.Comparison.Reduction.Squares.Final
import LTSmallExp.Comparison.Reduction.Squares.Geometry
import LTSmallExp.Comparison.Reduction.Squares.Transport
import LTSmallExp.Comparison.Reduction.CompactBandGeom
import LTSmallExp.Comparison.Reduction.BandDataAnalyticSrc
import LTSmallExp.Comparison.Fields.Variance.ConfigTails
import LTSmallExp.Comparison.Fields.Variance.CompactVariance

/-!
# Section 9: the facts for completing the squares on the bands of a compact configuration

(paper, lines 1203–1207, 1250–1270, 1438–1448, 1536–1559, 1712.) The facts of `SquaresData` for
the band `n` of a compact configuration at a real `x` with `|x| ≤ 11d/20`, from which
`CompactConfig.realform_squares` follows as `realform_squares_of_facts` does:

* (variance) in band units (`compact_varianceB`): `compact_variance` at the physical momentum
  `κe^x ≥ κ/2`, transported by `y ↦ κy` (`varianceB_of`). (tails) and (very) hold with any
  nonnegative factor, since there are no tails and no inner pieces, and `θ = 0`, `Z_κ = 0`
  (`CompactConfig.tailsB`, `CompactConfig.veryB`).
* The form bound of the nonfast cores (`compact_nonfast_form`):
  `∫ (Σ_{j nonfast} (C_j)_κ) w² ≤ C g⁻¹ ‖w‖²_{H¹}`. In band units
  `‖(C_j)_κ‖_p = a_j^{2−2/p} ‖C_j^♮‖_p` for the native template `C_j^♮ = rescale_{t_j,x_j} C_j`,
  with `a_j ≤ e^{2d} ≤ 2` for nonfast `j`, and `‖C_j^♮‖_p = (∫C_j) ‖μ_j‖_p ≤ 6πg C_B` by (B1).
  The supports of two nonfast cores are `A/4`-separated, so a unit square meets at most one of
  them, and the form bound by unit squares applies with `q = p`.
* The band coordinates of the active sites are measurable, bounded by `C_ξ` and real at real
  `x` (`CompactConfig.xi_facts`), since `|x − log(t_i/κ)| ≤ 2.55d < ρ`.
* `CompactConfig.squaresGeom_band`, `compact_squaresGeom`: the fields of `SquaresGeom` with
  `B_c = 4C/g` and `B_t = B_m = 0`, since the nonfast cores vanish on the fast unit disks and
  `D_m = 0`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (H1 toL2 innerU rescale)
open LTFixedRank.Exps (p)

namespace CompactSquares

/-- Two points of a unit square are at distance less than `2`. -/
theorem dist_lt_two_of_mem_unitSquare {m : Fin 2 → ℤ} {y y' : Plane} (hy : y ∈ unitSquare m)
    (hy' : y' ∈ unitSquare m) : dist y y' < 2 := by
  have h : ∀ a, |y a - y' a| < 1 := fun a => by
    obtain ⟨h1, h2⟩ := hy a
    obtain ⟨h3, h4⟩ := hy' a
    rw [abs_lt]
    constructor <;> linarith
  have e0 : |y 0 - y' 0| ^ 2 < 1 := by nlinarith [abs_nonneg (y 0 - y' 0), h 0]
  have e1 : |y 1 - y' 1| ^ 2 < 1 := by nlinarith [abs_nonneg (y 1 - y' 1), h 1]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_lt' two_pos]
  have e4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  linarith

/-- On a set any two points of which are closer than `r`, a sum of functions whose supports are
pairwise at distance at least `r` is a single summand, so its `L^q` norm there is at most the
largest `L^q` norm of a summand. -/
theorem eLpNorm_sum_restrict_le {ι : Type*} (T : Finset ι) (W : ι → Plane → ℝ) {Q : Set Plane}
    (hQ : MeasurableSet Q) {r : ℝ} (hQr : ∀ y ∈ Q, ∀ y' ∈ Q, dist y y' < r)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ y y', W a y ≠ 0 → W b y' ≠ 0 → r ≤ dist y y')
    {q E : ℝ≥0∞} (hE : ∀ a ∈ T, eLpNorm (W a) q volume ≤ E) :
    eLpNorm (fun y => ∑ a ∈ T, W a y) q (volume.restrict Q) ≤ E := by
  classical
  by_cases h : ∃ a ∈ T, ∃ y₀ ∈ Q, W a y₀ ≠ 0
  · obtain ⟨a, ha, y₀, hy₀, hW⟩ := h
    have hsum : ∀ y ∈ Q, ∑ b ∈ T, W b y = W a y := fun y hy =>
      Finset.sum_eq_single a (fun b hb hba => by
        by_contra hne
        exact absurd (hsep b hb a ha hba y y₀ hne hW) (not_le.2 (hQr y hy y₀ hy₀)))
        (fun h' => absurd ha h')
    calc eLpNorm (fun y => ∑ b ∈ T, W b y) q (volume.restrict Q)
        = eLpNorm (W a) q (volume.restrict Q) :=
          eLpNorm_congr_ae (ae_restrict_of_forall_mem hQ hsum)
      _ ≤ eLpNorm (W a) q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ E := hE a ha
  · simp only [not_exists, not_and, ne_eq, not_not] at h
    have h0 : (fun y => ∑ b ∈ T, W b y) =ᵐ[volume.restrict Q] 0 :=
      ae_restrict_of_forall_mem hQ fun y hy => Finset.sum_eq_zero fun b hb => h b hb y hy
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le

/-- `‖X‖_q = (∫X) ‖μ_X‖_q` for the density `μ_X = X/∫X` of a function of positive mass. -/
theorem eLpNorm_eq_mass_mul {X : Plane → ℝ} (hX : 0 < mass X) (q : ℝ≥0∞) :
    eLpNorm X q volume = ENNReal.ofReal (mass X) * eLpNorm (dens X) q volume := by
  have hm : mass X ≠ 0 := hX.ne'
  have e : X = mass X • dens X := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, dens]
    field_simp
  conv_lhs => rw [e]
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hX.le]

theorem rpow_le_four {a e : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (he0 : 0 ≤ e) (he2 : e ≤ 2) :
    a ^ e ≤ 4 :=
  calc a ^ e ≤ 2 ^ e := Real.rpow_le_rpow ha.le ha2 he0
    _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he2
    _ = 4 := by rw [Real.rpow_two]; norm_num

end CompactSquares

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-! ### (tails) and (very) -/

/-- (tails) in band units, compact case: there are no tails, so it holds with any nonnegative
factor. -/
theorem tailsB (n : ℤ) {a : ℝ} (ha : 0 ≤ a) : (cc.bandSites g n).TailsB a := by
  intro w
  have hσ : ∀ j y, (cc.bandSites g n).bs ((cc.bandSites g n).σ j) y = 0 := fun j y => by
    rw [BandSites.bs_apply, cc.bandSites_σ, Pi.zero_apply, mul_zero]
  simp only [hσ, zero_mul, integral_zero, Finset.sum_const_zero]
  exact mul_nonneg ha (add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (tsum_nonneg fun l => mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y => sq_nonneg _)))

/-- (very) in band units, compact case: there are no inner pieces, and `θ = 0`, `Z_κ = 0`, so it
holds with any nonnegative factor. -/
theorem veryB (n : ℤ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) : (cc.bandSites g n).VeryB x b := by
  intro f h
  have hD : ∀ j y, (cc.bandSites g n).bs ((cc.bandSites g n).Din j) y = 0 := fun j y => by
    rw [BandSites.bs_apply]
    show ((cc.bandSites g n).κ ^ 2)⁻¹ * 0 = 0
    exact mul_zero _
  have hθ : ∀ y, (cc.bandSites g n).ext.θ y = 0 := fun _ => rfl
  have hZ : ∀ y, (cc.bandSites g n).ext.Z y = 0 := fun _ => rfl
  simp only [hD, hθ, hZ, zero_mul, integral_zero, Finset.sum_const_zero, mul_zero, add_zero]
  exact mul_nonneg hb (add_nonneg (integral_nonneg fun y => sq_nonneg _)
    (Finset.sum_nonneg fun j _ => sq_nonneg _))

end CompactConfig

/-! ### (variance) in band units -/

/-- (variance) in band units for the bands of a compact configuration, at `k = e^x ≥ 1/2`. -/
def CompactVarianceBStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ ε : ℝ, 0 < ε →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      ∀ (n : ℤ) (x : ℝ), -Real.log 2 ≤ x →
        (cc.bandSites g n).VarianceB (Real.exp x) ε (Real.exp (-(c' / g)))

open Squares.Transport in
/-- **(variance) in band units, compact case** (lines 1250–1258): `compact_variance` at the
physical momentum `κe^x ≥ κ/2`, transported by `y ↦ κy`. -/
theorem compact_varianceB : CompactVarianceBStatement := by
  intro β hβ ε hε
  obtain ⟨ν₀, hν₀, c', hc', hev⟩ := compact_variance β hβ ε hε
  refine ⟨ν₀, hν₀, c', hc', ?_⟩
  filter_upwards [hev] with g hg
  intro ν hν hνν₀ ι _ cc hh n x hx
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hex : (2 : ℝ)⁻¹ ≤ Real.exp x := by
    have := Real.exp_le_exp.2 hx
    rwa [Real.exp_neg, Real.exp_log two_pos] at this
  have hk : bandMom g n / 2 ≤ bandMom g n * Real.exp x := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hex hκ.le
  refine varianceB_of (cc.bandSites g n) hκ ?_
  intro src c hsrc hbound u v hweak
  exact hg ν hν hνν₀ ι cc hh (bandMom g n) (bandMom g n * Real.exp x) hκ hk src c hsrc hbound u
    v hweak

/-! ### The form bound of the nonfast cores -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-- In band units the core of a site, rescaled by `a_i` around `x̄_i`, is the native template:
`rescale_{a_i, x̄_i} (C_i)_κ = rescale_{t_i, x_i} C_i`. -/
theorem rescale_bs_C (hh : cc.Hyp g β ν) (n : ℤ) (i : ι) :
    rescale ((cc.bandSites g n).a i) ((cc.bandSites g n).xb i)
        ((cc.bandSites g n).bs ((cc.bandSites g n).C i)) =
      rescale (cc.t i) (cc.x i) (cc.C i) := by
  have hκ : bandMom g n ≠ 0 := (Real.exp_pos _).ne'
  have ht : cc.t i ≠ 0 := (hh.t_pos i).ne'
  funext z
  show (cc.t i / bandMom g n)⁻¹ ^ 2 * ((bandMom g n ^ 2)⁻¹ *
      cc.C i ((bandMom g n)⁻¹ • (bandMom g n • cc.x i + (cc.t i / bandMom g n)⁻¹ • z))) =
    (cc.t i)⁻¹ ^ 2 * cc.C i (cc.x i + (cc.t i)⁻¹ • z)
  have e1 : (bandMom g n)⁻¹ • (bandMom g n • cc.x i + (cc.t i / bandMom g n)⁻¹ • z) =
      cc.x i + (cc.t i)⁻¹ • z := by
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    congr 2
    rw [inv_div]
    field_simp
  have e2 : (cc.t i / bandMom g n)⁻¹ ^ 2 * (bandMom g n ^ 2)⁻¹ = (cc.t i)⁻¹ ^ 2 := by
    rw [inv_div]
    field_simp
  rw [e1, ← mul_assoc, e2]

/-- `‖(C_i)_κ‖_q = a_i^{2−2/q} ‖C_i^♮‖_q` for the native template
`C_i^♮ = rescale_{t_i,x_i} C_i`. -/
theorem eLpNorm_bs_C (hh : cc.Hyp g β ν) (n : ℤ) (i : ι) {q : ℝ} (hq : 0 < q) :
    eLpNorm ((cc.bandSites g n).bs ((cc.bandSites g n).C i)) (ENNReal.ofReal q) volume =
      ENNReal.ofReal ((cc.bandSites g n).a i ^ (2 - 2 / q)) *
        eLpNorm (rescale (cc.t i) (cc.x i) (cc.C i)) (ENNReal.ofReal q) volume := by
  have ha : 0 < (cc.bandSites g n).a i := div_pos (hh.t_pos i) (Real.exp_pos _)
  rw [← cc.rescale_bs_C hh n i]
  exact eLpNorm_eq_mul_eLpNorm_rescale ha _ (cc.measurable_bs_C hh n i) hq

/-- **The `L^p` norm of a nonfast core in band units** (B1, lines 1203–1207, 1438):
`‖(C_i)_κ‖_p ≤ 4 · 6π · C_B` for nonfast `i`, where `C_B` bounds the `L^p` norms of the native
densities, since `a_i ≤ e^{2d} ≤ 2` and `∫C_i ≤ 6πg ≤ 6π`. -/
theorem eLpNorm_bs_C_le (hh : cc.Hyp g β ν) (hg : 0 < g) (hg1 : g ≤ 1) (hν : ν ≤ 1 / 2)
    (hd : Real.exp (2 * Scales.d₀' g) ≤ 2) {CB : ℝ}
    (hB : ∀ i, eLpNorm (dens (rescale (cc.t i) (cc.x i) (cc.C i))) (ENNReal.ofReal (p g))
      volume ≤ ENNReal.ofReal CB) {n : ℤ} {i : ι} (hi : i ∉ (cc.bandSites g n).fast) :
    eLpNorm ((cc.bandSites g n).bs ((cc.bandSites g n).C i)) (ENNReal.ofReal (p g)) volume ≤
      ENNReal.ofReal (24 * Real.pi * CB) := by
  have hp1 : 1 ≤ p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hp0 : 0 < p g := by linarith
  have ht := hh.t_pos i
  have hmN : mass (rescale (cc.t i) (cc.x i) (cc.C i)) = mass (cc.C i) := mass_rescale ht _ _
  have hm1 := cc.le_mass_bs_C hh hg hν n i
  have hm2 := cc.mass_bs_C_le hh hg hν n i
  rw [cc.mass_bs_C] at hm1 hm2
  have hpos : 0 < mass (rescale (cc.t i) (cc.x i) (cc.C i)) := by
    rw [hmN]
    exact lt_of_lt_of_le (by positivity) hm1
  have hmle : mass (rescale (cc.t i) (cc.x i) (cc.C i)) ≤ 6 * Real.pi := by
    rw [hmN]
    nlinarith [Real.pi_pos]
  have ha0 : 0 < (cc.bandSites g n).a i := div_pos ht (Real.exp_pos _)
  have ha2 : (cc.bandSites g n).a i ≤ 2 := (cc.t_div_le_of_not_fast hh hi).trans hd
  have he0 : 0 ≤ 2 - 2 / p g := by
    have : 2 / p g ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
    linarith
  have he2 : 2 - 2 / p g ≤ 2 := by
    have : 0 ≤ 2 / p g := by positivity
    linarith
  have ha4 := CompactSquares.rpow_le_four ha0 ha2 he0 he2
  rw [cc.eLpNorm_bs_C hh n i hp0, CompactSquares.eLpNorm_eq_mass_mul hpos]
  calc ENNReal.ofReal ((cc.bandSites g n).a i ^ (2 - 2 / p g)) *
        (ENNReal.ofReal (mass (rescale (cc.t i) (cc.x i) (cc.C i))) *
          eLpNorm (dens (rescale (cc.t i) (cc.x i) (cc.C i))) (ENNReal.ofReal (p g)) volume)
      ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (6 * Real.pi) * ENNReal.ofReal CB) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal ha4)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hmle) (hB i))
    _ = ENNReal.ofReal (24 * Real.pi * CB) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end CompactConfig

open Classical in
/-- **The form bound of the nonfast cores, compact case** (lines 1438–1448): eventually in `g`,
`∫ (Σ_{j nonfast} (C_j)_κ) w² ≤ C₁ g⁻¹ ‖w‖²_{H¹}` on every band of every compact
configuration. -/
def CompactNonfastFormStatement : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → ∀ (n : ℤ) (w : H1),
      Integrable (fun y => (∑ j ∈ Finset.univ.filter fun j => j ∉ (cc.bandSites g n).fast,
          (cc.bandSites g n).bs ((cc.bandSites g n).C j) y) * toL2 w y ^ 2) ∧
      ∫ y, (∑ j ∈ Finset.univ.filter fun j => j ∉ (cc.bandSites g n).fast,
          (cc.bandSites g n).bs ((cc.bandSites g n).C j) y) * toL2 w y ^ 2 ≤ C₁ / g * ‖w‖ ^ 2

open Classical in
/-- **The form bound of the nonfast cores, compact case** (lines 1438–1448), with
`C₁ = 2 · 24π C_B` times the constant of the form bound by unit squares: on a unit square the
nonfast cores reduce to one core, of `L^p` norm at most `24π C_B`, and `p/(p − 1) ≤ 2/g`. -/
theorem compact_nonfast_form : CompactNonfastFormStatement := by
  obtain ⟨CB, hCB, hB1⟩ := eLpNorm_dens_le
  have hF := formBoundConst_pos
  refine ⟨formBoundConst * 2 * (24 * Real.pi * CB), by positivity, fun β ν hβ hν hν2 => ?_⟩
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ 1 / 10 := by
    have h := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hB1 β hβ ν hν hν2, Scales.tendsto_A.eventually_ge_atTop 8, hd,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hBg hA hdg hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cc hh n w
  have hd2 := Squares.Geometry.exp_two_mul_le_two hdg
  have hp : 1 < p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hp2 : p g ≤ 2 := by simp only [LTFixedRank.Exps.p]; linarith
  have hB : ∀ i, eLpNorm (dens (rescale (cc.t i) (cc.x i) (cc.C i))) (ENNReal.ofReal (p g))
      volume ≤ ENNReal.ofReal CB := fun i =>
    (hBg (cc.t i) (cc.x i) (cc.C i) 0 (cc.siteHyp hh i)).2
  have hsq : ∀ m, eLpNorm (fun y => ∑ j ∈ Finset.univ.filter fun j => j ∉ (cc.bandSites g n).fast,
      (cc.bandSites g n).bs ((cc.bandSites g n).C j) y) (ENNReal.ofReal (p g))
      (volume.restrict (unitSquare m)) ≤ ENNReal.ofReal (24 * Real.pi * CB) := fun m =>
    CompactSquares.eLpNorm_sum_restrict_le _ _ (measurableSet_unitSquare m)
      (fun y hy y' hy' => CompactSquares.dist_lt_two_of_mem_unitSquare hy hy')
      (fun a ha b hb hab y y' hy hy' => le_trans (by linarith)
        (cc.le_dist_of_bs_C_ne_zero hh hd2 (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
          hab hy hy'))
      (fun a ha => cc.eLpNorm_bs_C_le hh hg0 hg1.le hν2 hd2 hB (Finset.mem_filter.1 ha).2)
  obtain ⟨hint, hle⟩ := integral_mul_sq_le_of_unitSquare hp (by positivity) hsq w
  refine ⟨hint, hle.trans ?_⟩
  rw [LTFixedRank.Exps.p_sub_one]
  have hw := sq_nonneg ‖w‖
  calc formBoundConst * (p g / g) * (24 * Real.pi * CB) * ‖w‖ ^ 2
      ≤ formBoundConst * (2 / g) * (24 * Real.pi * CB) * ‖w‖ ^ 2 := by gcongr
    _ = formBoundConst * 2 * (24 * Real.pi * CB) / g * ‖w‖ ^ 2 := by ring

/-! ### The band coordinates -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-- The band coordinates of an active site are measurable, bounded by `C_ξ` and real at real `x`
with `|x| ≤ 11d/20`: `x + log(κ/t_i)` lies in the disk of radius `ρ` of the native site vector,
since `|x − log(t_i/κ)| ≤ 2.55d < ρ`. -/
theorem xi_facts {κc : BandConsts} (hg : 0 < g) (hh : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc)
    (hρ : 3 * Scales.d₀' g ≤ κc.ρ) (n : ℤ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g)) {i : ι}
    (hi : i ∈ (cc.bandSites g n).active) :
    Measurable ((cc.bandSites g n).xi κc i x) ∧
      (∀ y, ‖(cc.bandSites g n).xi κc i x y‖ ≤ κc.Cξ) ∧
      ∀ y, ((cc.bandSites g n).xi κc i x y).im = 0 := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have ht := hh.t_pos i
  have hd0 := Scales.d₀'_pos hg
  have hp : 0 < pole (cc.C i + 0) := by
    rw [add_zero]
    exact ht
  have hz : ((x : ℂ) + (Real.log (bandMom g n / cc.t i) : ℂ)) ∈
      siteDisk (nativeWell (cc.t i) (cc.x i) (cc.C i) 0) κc.ρ := by
    refine Squares.Geometry.mem_siteDisk_nativeWell ht hp hκ ?_
    rw [add_zero]
    show |x - Real.log (cc.t i / bandMom g n)| < κc.ρ
    rw [cc.mem_bandSites_active] at hi
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hm1, hm2⟩ := abs_le.1 hi
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨(cc.bandSites g n).measurable_xi κc i (hsv i) x,
    fun y => (cc.bandSites g n).norm_xi_le κc i (hsv i) hz y, fun y => ?_⟩
  have h := (cc.bandSites g n).xi_conj κc i (hsv i) hz y
  rw [Complex.conj_ofReal] at h
  have h2 := congrArg Complex.im h
  rw [Complex.conj_im] at h2
  linarith

/-! ### The geometric facts of a band -/

open Classical in
/-- **The geometric facts of a band of a compact configuration**: the fields of `SquaresGeom`
with `B_c = 4C₁/g` for the constant `C₁` of the nonfast form bound, and `B_t = B_m = 0`: the
nonfast cores vanish on the fast unit disks (`A > 2`), `D_m = 0`, and there are no tails. -/
theorem squaresGeom_band {κc : BandConsts} {C₁ : ℝ} (hC₁ : 0 < C₁) (hg : 0 < g)
    (hν : ν ≤ 1 / 2) (hA : 2 < Scales.A g) (hd : Scales.d₀' g ≤ 1 / 10)
    (hρ : 3 * Scales.d₀' g ≤ κc.ρ) (hh : cc.Hyp g β ν) (hsv : cc.SiteVecs g κc) (n : ℤ)
    (hNF : ∀ w : H1,
      Integrable (fun y => (∑ j ∈ Finset.univ.filter fun j => j ∉ (cc.bandSites g n).fast,
          (cc.bandSites g n).bs ((cc.bandSites g n).C j) y) * toL2 w y ^ 2) ∧
      ∫ y, (∑ j ∈ Finset.univ.filter fun j => j ∉ (cc.bandSites g n).fast,
          (cc.bandSites g n).bs ((cc.bandSites g n).C j) y) * toL2 w y ^ 2 ≤ C₁ / g * ‖w‖ ^ 2)
    {x : ℝ} (hx : x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g)) :
    (cc.bandSites g n).SquaresGeom κc x (4 * C₁ / g) 0 0 := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hd0 := Scales.d₀'_pos hg
  have hk : 1 / 2 ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith [hx.1]
  have hpart : (cc.bandSites g n).active ∪ (cc.bandSites g n).slow =
      Finset.univ.filter fun i => i ∉ (cc.bandSites g n).fast := by
    ext i
    rw [cc.mem_active_union_slow hd0.le n i, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hnf : ∀ i ∈ (cc.bandSites g n).active ∪ (cc.bandSites g n).slow,
      i ∉ (cc.bandSites g n).fast := fun i hi => (cc.mem_active_union_slow hd0.le n i).1 hi
  have hUb : MeasurableSet (cc.bandSites g n).Ub := measurableSet_siteDisks _ _ _ _
  have hU := Squares.Geometry.innerU_self_nonneg hk
  have hcz : ∀ i, i ∉ (cc.bandSites g n).fast → ∀ y ∈ (cc.bandSites g n).Ub,
      (cc.bandSites g n).bs ((cc.bandSites g n).C i) y = 0 :=
    fun i hi y hy => cc.bs_C_eq_zero_of_mem_disks hh hA hi hy
  have hY : ∀ i, (cc.bandSites g n).bs ((cc.bandSites g n).Y i) =
      (cc.bandSites g n).bs ((cc.bandSites g n).C i) := fun i => by
    rw [cc.bandSites_Y]
    rfl
  obtain ⟨BV, hBV⟩ := hh.V_bdd
  have hCB : ∀ i y, (cc.bandSites g n).bs ((cc.bandSites g n).C i) y ≤
      (bandMom g n ^ 2)⁻¹ * BV := fun i y => by
    rw [BandSites.bs_apply]
    exact mul_le_mul_of_nonneg_left ((cc.C_le_V hh i _).trans (hBV ⟨_, rfl⟩))
      (inv_nonneg.2 (sq_nonneg _))
  refine
    { part := hpart
      disj := cc.bandSites_disj n
      core_int := fun j _ => cc.integrable_bs_C hh hg hν n j
      core_mass_le := fun j _ => cc.mass_bs_C_le hh hg hν n j
      core_zero := hcz
      res_zero := fun y _ => by
        rw [cc.bandSites_resPiece]
        rfl
      act_tail := fun i _ y _ => ?_
      act_mass := fun i _ => by
        rw [hY]
        exact cc.le_mass_bs_C hh hg hν n i
      act_int := fun i _ => by
        rw [hY]
        exact cc.integrable_bs_C hh hg hν n i
      xi_meas := fun i hi => (cc.xi_facts hg hh hsv hρ n hx hi).1
      xi_le := fun i hi => (cc.xi_facts hg hh hsv hρ n hx hi).2.1
      xi_real := fun i hi => (cc.xi_facts hg hh hsv hρ n hx hi).2.2
      form_off := fun φ => ?_
      form_on := fun φ => ?_
      form_mid := fun φ => ?_
      qb_le := fun y => ?_
      qb_nonneg := fun y => ?_ }
  · rw [BandSites.bs_apply, cc.bandSites_σ, Pi.zero_apply, mul_zero]
    positivity
  · obtain ⟨hQi, hQ⟩ := hNF φ
    have hoff : ∀ i, (cc.bandSites g n).offPiece i =
        (cc.bandSites g n).Ubᶜ.indicator ((cc.bandSites g n).bs ((cc.bandSites g n).C i)) :=
      fun i => by
        show (cc.bandSites g n).Ubᶜ.indicator ((cc.bandSites g n).bs ((cc.bandSites g n).Y i)) = _
        rw [hY]
    have key := Squares.Geometry.sum_integral_le (k := Real.exp x) (A := C₁ / g) (E := 0) hk
      (div_pos hC₁ hg).le le_rfl ((cc.bandSites g n).active ∪ (cc.bandSites g n).slow)
      (P := fun i => (cc.bandSites g n).offPiece i)
      (Q := fun i => (cc.bandSites g n).bs ((cc.bandSites g n).C i))
      (T := fun _ _ => 0) (B := (bandMom g n ^ 2)⁻¹ * BV)
      (fun i _ => by
        rw [hoff]
        exact (cc.measurable_bs_C hh n i).indicator hUb.compl)
      (fun i _ y => by
        rw [hoff]
        exact Set.indicator_nonneg (fun z _ => cc.bs_C_nonneg hh n i z) y)
      (fun i _ y => by
        rw [hoff]
        exact (Set.indicator_le_self' (fun z _ => cc.bs_C_nonneg hh n i z) y).trans (hCB i y))
      (fun i _ y => by
        rw [hoff, add_zero]
        exact Set.indicator_le_self' (fun z _ => cc.bs_C_nonneg hh n i z) y)
      (fun y => by simp) φ (by rw [hpart]; exact hQi) (by rw [hpart]; exact hQ)
    refine key.trans_eq ?_
    ring
  · have h0 : ∀ i ∈ (cc.bandSites g n).active ∪ (cc.bandSites g n).slow,
        ∫ y, (cc.bandSites g n).onPiece i y * toL2 φ y ^ 2 = 0 := fun i hi => by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      show (cc.bandSites g n).Ub.indicator ((cc.bandSites g n).bs ((cc.bandSites g n).Y i)) y *
        toL2 φ y ^ 2 = 0
      rw [hY]
      by_cases hy : y ∈ (cc.bandSites g n).Ub
      · rw [Set.indicator_of_mem hy, hcz i (hnf i hi) y hy, zero_mul]
      · rw [Set.indicator_of_notMem hy, zero_mul]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_mul]
  · rw [cc.bandSites_midPiece]
    simp only [Pi.zero_apply, zero_mul, integral_zero, le_refl]
  · rw [Squares.Geometry.qb_eq (cc.bandSites g n) hκ y]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun j _ _ => dens_nonneg (cc.bs_C_nonneg hh n j) y) hg.le
  · rw [Squares.Geometry.qb_eq (cc.bandSites g n) hκ y]
    exact mul_nonneg hg.le (Finset.sum_nonneg fun j _ => dens_nonneg (cc.bs_C_nonneg hh n j) y)

end CompactConfig

/-- The geometric facts for the bands of a compact configuration at `|x| ≤ 11d/20`: eventually in
`g` they hold with `B_c = C/g` and `B_t = B_m = 0`. -/
def CompactSquaresGeomStatement : Prop :=
  ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ (n : ℤ) (x : ℝ), x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
          (cc.bandSites g n).SquaresGeom κc x (C / g) 0 0

/-- **The geometric facts of the bands, compact case** (`CompactSquaresGeomStatement`): with
`C = 4C₁` from the nonfast form bound, eventually `A > 2` and `d ≤ min(1/10, ρ/3)`, and every
band satisfies `SquaresGeom` (`CompactConfig.squaresGeom_band`). -/
theorem compact_squaresGeom : CompactSquaresGeomStatement := by
  intro β ν hβ hν hν2 κc hρ
  obtain ⟨C₁, hC₁, hNF⟩ := compact_nonfast_form
  refine ⟨4 * C₁, by positivity, ?_⟩
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ min (1 / 10) (κc.ρ / 3) := by
    have h := (Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (lt_min (by norm_num) (div_pos hρ (by norm_num))))
  filter_upwards [hNF β ν hβ hν hν2, Scales.tendsto_A.eventually_gt_atTop 2, hd,
    self_mem_nhdsWithin] with g hNFg hA hdg hg
  intro ι _ cc hh hsv n x hx
  have hdρ : 3 * Scales.d₀' g ≤ κc.ρ := by
    have := hdg.trans (min_le_right _ _)
    linarith
  exact cc.squaresGeom_band hC₁ hg hν2 hA (hdg.trans (min_le_left _ _)) hdρ hh hsv n
    (hNFg ι cc hh n) hx

end LTSmallExp.Comparison
