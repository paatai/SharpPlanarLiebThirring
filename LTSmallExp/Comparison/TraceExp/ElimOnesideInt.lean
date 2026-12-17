import LTSmallExp.Comparison.TraceExp.ElimOnesideFar

/-!
# Section 10, (oneside): the exterior integral of (col)

Paper, lines 1701–1706. In band units the integral of (col) is
`∫_{|y - κx_i| ≥ K/8} Y₀ L(ρ|y - κx_i|)²`. With `θ ≤ 1/2` and `α² ≤ 2`,
`κ² Y₀(κy') ≤ 4 Z_κ(y') + 4 1_{good}(κy') R(y')`, so after `y = κy'` it is at most four times the
physical integrals of `Z_κ` and of `R 1_{good}` against `L(λ p_i|y' - x_i|)²` (`ext_le`).

* `Zint_sum_le`: by packing, the `Z_κ` integrals of the active sites of a band sum to at most
  `e^{-3K/32} packE ∫ Z_κ`.
* `case_c_le`: on `{W > 0}`, where `V^g ≤ 2R^g` and `R > 0`,
  `t_i^r R ≤ (2e)^{3/2} e^{3·10⁵ g v/2} w_i(R) R^p` with `v = t_i|y - x_i|` (the profile lies
  below `V`).
* `good_mass_le`: the good squares within `T/3` of `κ x_i` carry residual mass
  `≤ 2π(T/3 + 2)² g^{20}`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

namespace Oneside

/-! ### Lower integrals -/

/-- Superadditivity of the lower integral over a finite sum. -/
theorem sum_lintegral_le {α : Type*} (s : Finset α) (f : α → Plane → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ y, f i y ≤ ∫⁻ y, ∑ i ∈ s, f i y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    calc (∫⁻ y, f a y) + ∑ i ∈ s, ∫⁻ y, f i y ≤ (∫⁻ y, f a y) + ∫⁻ y, ∑ i ∈ s, f i y :=
          add_le_add le_rfl ih
      _ ≤ ∫⁻ y, (f a y + ∑ i ∈ s, f i y) := le_lintegral_add _ _
      _ = ∫⁻ y, ∑ i ∈ Finset.cons a s ha, f i y := by simp_rw [Finset.sum_cons]

/-- `∫⁻ φ = κ² ∫⁻ φ(κ ·)`. -/
theorem lintegral_eq_smul {κ : ℝ} (hκ : 0 < κ) (φ : Plane → ℝ≥0∞) :
    ∫⁻ y, φ y = ENNReal.ofReal (κ ^ 2) * ∫⁻ x, φ (κ • x) := by
  rw [lintegral_comp_smul_eq hκ φ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem measurable_Lfun : Measurable Lfun := by
  unfold Lfun
  fun_prop

/-! ### The split of the exterior integral -/

/-- The smeared potential `Z_κ = Σ_{γ³ ≤ p_j/κ} Z_j` of the band `n`, in physical units. -/
def Zk {ι : Type*} [Fintype ι] (cfg : Config ι) (g CZ : ℝ) (n : ℤ) (y : Plane) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y

theorem Zk_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) {CZ : ℝ} (hCZ : 0 ≤ CZ)
    (n : ℤ) (y : Plane) : 0 ≤ Zk cfg g CZ n y :=
  Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j y

theorem measurable_Zk {ι : Type*} [Fintype ι] (cfg : Config ι) (g CZ : ℝ) (n : ℤ) :
    Measurable (Zk cfg g CZ n) := by
  unfold Zk Config.Zj
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_ball

theorem Zk_le_Z {ι : Type*} [Fintype ι] (cfg : Config ι) {g CZ : ℝ} (hCZ : 0 ≤ CZ) (n : ℤ)
    (y : Plane) : Zk cfg g CZ n y ≤ cfg.Z g CZ y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ => cfg.Zj_nonneg hCZ j y

/-- The band dilate of `Z_κ` is the `Z` of the exterior data. -/
theorem bandExt_Z_eq {ι : Type*} [Fintype ι] (cfg : Config ι) (g c₀ CZ : ℝ) (n : ℤ) :
    (cfg.bandExt g c₀ CZ n).Z = Config.bandScale (bandMom g n) (Zk cfg g CZ n) := rfl

open Classical in
/-- The pointwise bound behind `ext_le`. -/
theorem ext_pt_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ} (hCZ : 0 ≤ CZ)
    (hθ : ∀ y, cfg.θ g c₀ y ≤ 1 / 2) (hτ : Scales.τ g ≤ 1) (n : ℤ)
    (x₀ : Plane) (ρ : ℝ) (x : Plane) :
    ENNReal.ofReal (bandMom g n ^ 2) *
      (if Scales.K g / 8 ≤ dist (bandMom g n • x) (bandMom g n • x₀) then
        ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).Y₀ (bandMom g n • x) *
          Lfun (ρ * dist (bandMom g n • x) (bandMom g n • x₀)) ^ 2) else 0) ≤
      4 * (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ then
        ENNReal.ofReal (Zk cfg g CZ n x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2)
        else 0) +
      4 * (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ ∧
          bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
        ENNReal.ofReal (cfg.R g x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2) else 0) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set E := cfg.bandExt g c₀ CZ n with hE
  have hα : E.α ^ 2 ≤ 2 := by
    show Real.sqrt (αsq g) ^ 2 ≤ 2
    rw [Real.sq_sqrt (by unfold αsq; linarith [Scales.τ_pos g])]
    unfold αsq; linarith
  have hd : dist (bandMom g n • x) (bandMom g n • x₀) = bandMom g n * dist x x₀ := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hκ]
  rw [hd]
  by_cases hK : Scales.K g / 8 ≤ bandMom g n * dist x x₀
  swap
  · simp only [hK, ite_false, false_and, mul_zero, add_zero, le_refl]
  simp only [hK, ite_true, true_and]
  set Lw := Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2 with hLw
  have hL0 : 0 ≤ Lw := sq_nonneg _
  have hinv : (bandMom g n)⁻¹ • bandMom g n • x = x := inv_smul_smul₀ hκ.ne' x
  have hR : E.R (bandMom g n • x) = (bandMom g n ^ 2)⁻¹ * cfg.R g x := by
    show (bandMom g n ^ 2)⁻¹ * cfg.R g ((bandMom g n)⁻¹ • bandMom g n • x) = _
    rw [hinv]
  have hZ : E.Z (bandMom g n • x) = (bandMom g n ^ 2)⁻¹ * Zk cfg g CZ n x := by
    show (bandMom g n ^ 2)⁻¹ * Zk cfg g CZ n ((bandMom g n)⁻¹ • bandMom g n • x) = _
    rw [hinv]
  have hθx : E.θ (bandMom g n • x) = cfg.θ g c₀ x := by
    show cfg.θ g c₀ ((bandMom g n)⁻¹ • bandMom g n • x) = _
    rw [hinv]
  have hZ0 := Zk_nonneg cfg g hCZ n x
  have hR0 := cfg.R_nonneg g x
  have hθ1 := hθ x
  have hκ2 : 0 < bandMom g n ^ 2 := by positivity
  by_cases hbad : bandMom g n • x ∈ E.badSet
  · have hY : E.Y₀ (bandMom g n • x) = 0 :=
      Set.indicator_of_notMem (show bandMom g n • x ∉ E.badSetᶜ from fun h' => h' hbad) _
    rw [hY, zero_mul, ENNReal.ofReal_zero, mul_zero]
    exact zero_le
  · have hY : E.Y₀ (bandMom g n • x) = E.Xκ (bandMom g n • x) := Set.indicator_of_mem hbad _
    simp only [hbad, not_false_eq_true, ite_true]
    rw [hY, ← ENNReal.ofReal_mul hκ2.le]
    have hX : bandMom g n ^ 2 * (E.Xκ (bandMom g n • x) * Lw) ≤ 4 * (Zk cfg g CZ n x * Lw) + 4 * (cfg.R g x * Lw) := by
      have hXe : bandMom g n ^ 2 * E.Xκ (bandMom g n • x) =
          E.α ^ 2 * cfg.R g x / (1 - cfg.θ g c₀ x) + 4 * Zk cfg g CZ n x := by
        show bandMom g n ^ 2 * (E.α ^ 2 * E.R (bandMom g n • x) / (1 - E.θ (bandMom g n • x)) + 4 * E.Z (bandMom g n • x)) = _
        rw [hR, hZ, hθx]
        field_simp
      have h1 : E.α ^ 2 * cfg.R g x / (1 - cfg.θ g c₀ x) ≤ 4 * cfg.R g x := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg E.α]
      calc bandMom g n ^ 2 * (E.Xκ (bandMom g n • x) * Lw) = (bandMom g n ^ 2 * E.Xκ (bandMom g n • x)) * Lw := by ring
        _ ≤ (4 * cfg.R g x + 4 * Zk cfg g CZ n x) * Lw := by
            rw [hXe]; exact mul_le_mul_of_nonneg_right (by linarith) hL0
        _ = _ := by ring
    calc ENNReal.ofReal (bandMom g n ^ 2 * (E.Xκ (bandMom g n • x) * Lw))
        ≤ ENNReal.ofReal (4 * (Zk cfg g CZ n x * Lw) + 4 * (cfg.R g x * Lw)) :=
          ENNReal.ofReal_le_ofReal hX
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hZ0 hL0))
            (mul_nonneg (by norm_num) (mul_nonneg hR0 hL0)),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
          simp

open Classical in
/-- **The exterior integral in physical units.** With `θ ≤ 1/2`, the band-unit integral of (col)
is at most four times the physical integrals of `Z_κ` and of `R 1_{good}`. -/
theorem ext_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ} (hCZ : 0 ≤ CZ)
    (hθ : ∀ y, cfg.θ g c₀ y ≤ 1 / 2) (hτ : Scales.τ g ≤ 1) (n : ℤ)
    (x₀ : Plane) (ρ : ℝ) :
    ∫⁻ y, (if Scales.K g / 8 ≤ dist y (bandMom g n • x₀) then
      ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).Y₀ y *
        Lfun (ρ * dist y (bandMom g n • x₀)) ^ 2) else 0) ≤
    4 * (∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ then
      ENNReal.ofReal (Zk cfg g CZ n x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2)
      else 0)) +
    4 * ∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ ∧
        bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
      ENNReal.ofReal (cfg.R g x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2) else 0) := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set E := cfg.bandExt g c₀ CZ n with hE
  have hfZm : Measurable fun x => (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ then
      ENNReal.ofReal (Zk cfg g CZ n x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2) else 0) := by
    refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp ((measurable_Zk cfg g CZ n).mul
      ((measurable_Lfun.comp (by fun_prop)).pow_const 2))
  have hpt := ext_pt_le cfg hCZ hθ hτ n x₀ ρ
  calc _ = ENNReal.ofReal (bandMom g n ^ 2) * ∫⁻ x, (if Scales.K g / 8 ≤ dist (bandMom g n • x) (bandMom g n • x₀) then
        ENNReal.ofReal (E.Y₀ (bandMom g n • x) * Lfun (ρ * dist (bandMom g n • x) (bandMom g n • x₀)) ^ 2) else 0) :=
        lintegral_eq_smul hκ (fun y => if Scales.K g / 8 ≤ dist y (bandMom g n • x₀) then
          ENNReal.ofReal (E.Y₀ y * Lfun (ρ * dist y (bandMom g n • x₀)) ^ 2) else 0)
    _ = ∫⁻ x, ENNReal.ofReal (bandMom g n ^ 2) *
        (if Scales.K g / 8 ≤ dist (bandMom g n • x) (bandMom g n • x₀) then
          ENNReal.ofReal (E.Y₀ (bandMom g n • x) * Lfun (ρ * dist (bandMom g n • x) (bandMom g n • x₀)) ^ 2) else 0) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x, (4 * (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ then
          ENNReal.ofReal (Zk cfg g CZ n x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2) else 0) +
        4 * (if Scales.K g / 8 ≤ bandMom g n * dist x x₀ ∧ bandMom g n • x ∉ E.badSet then
          ENNReal.ofReal (cfg.R g x * Lfun (ρ * (bandMom g n * dist x x₀)) ^ 2) else 0)) :=
        lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left (hfZm.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]

/-! ### The `Z_κ` part -/

/-- **The `Z_κ` part of a band**, by packing: `Σ_i ∫_{κ|y-x_i| ≥ K/8} Z_κ L(λa_iκ|y-x_i|)²
≤ e^{-3K/32} packE ∫ Z_κ`. -/
theorem Zint_sum_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL CZ : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hc : 0 < c) (hs : Small c β c₀ cL g)
    (hCZ : 0 ≤ CZ) (n : ℤ) {lam : ℝ} (hl0 : 19 / 20 ≤ lam) :
    ∑ i : ↥(cfg.active g (bandMom g n)), ∫⁻ x, (if Scales.K g / 8 ≤
        bandMom g n * dist x (cfg.x i.1) then ENNReal.ofReal (Zk cfg g CZ n x *
          Lfun (lam * (cfg.pl g i.1 / bandMom g n) * (bandMom g n * dist x (cfg.x i.1))) ^ 2)
        else 0) ≤
    ENNReal.ofReal (Real.exp (-(3 * Scales.K g / 32)) * packE) *
      ∫⁻ x, ENNReal.ofReal (Zk cfg g CZ n x) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hpt : ∀ x : Plane, ∀ i : ↥(cfg.active g (bandMom g n)), (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i.1) then
      ENNReal.ofReal (Zk cfg g CZ n x *
        Lfun (lam * (cfg.pl g i.1 / bandMom g n) * (bandMom g n * dist x (cfg.x i.1))) ^ 2) else 0) ≤
      ENNReal.ofReal (Zk cfg g CZ n x * (Real.exp (-(3 * Scales.K g / 32)) *
        Real.exp (-(bandMom g n * dist x (cfg.x i.1) / 4)))) := by
    intro x i
    split_ifs with hK
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Zk_nonneg cfg g hCZ n x))
      have hi := (cfg.mem_active).1 i.2
      obtain ⟨-, hkp, -, -, -⟩ := site_bounds cfg hb h hs hκ hi
      have ha : 10 / 11 ≤ cfg.pl g i.1 / bandMom g n := by rw [le_div_iff₀ hκ]; linarith
      have hla : 1 / 2 ≤ lam * (cfg.pl g i.1 / bandMom g n) := by nlinarith
      have hd0 : 0 ≤ bandMom g n * dist x (cfg.x i.1) := mul_nonneg hκ.le dist_nonneg
      refine (Lfun_sq_le_exp (mul_nonneg (by linarith) hd0)).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hla) hd0]
    · exact zero_le
  have hsum : ∀ x : Plane, ∑ i : ↥(cfg.active g (bandMom g n)),
      Real.exp (-(bandMom g n * dist x (cfg.x i.1) / 4)) ≤ packE := fun x => by
    rw [Finset.sum_coe_sort (cfg.active g (bandMom g n)) (fun i => Real.exp (-(bandMom g n * dist x (cfg.x i) / 4)))]
    exact cfg.sum_active_exp_le hs.g_pos hs.g_lt_one hc hb h hκ x
  calc _ ≤ ∫⁻ x, ∑ i : ↥(cfg.active g (bandMom g n)), (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i.1) then
        ENNReal.ofReal (Zk cfg g CZ n x *
          Lfun (lam * (cfg.pl g i.1 / bandMom g n) * (bandMom g n * dist x (cfg.x i.1))) ^ 2) else 0) :=
        sum_lintegral_le _ _
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(3 * Scales.K g / 32)) * packE) *
        ENNReal.ofReal (Zk cfg g CZ n x) := by
        refine lintegral_mono fun x => ?_
        calc _ ≤ ∑ i : ↥(cfg.active g (bandMom g n)), ENNReal.ofReal (Zk cfg g CZ n x *
              (Real.exp (-(3 * Scales.K g / 32)) * Real.exp (-(bandMom g n * dist x (cfg.x i.1) / 4)))) :=
              Finset.sum_le_sum fun i _ => hpt x i
          _ = ENNReal.ofReal (Zk cfg g CZ n x * Real.exp (-(3 * Scales.K g / 32)) *
              ∑ i : ↥(cfg.active g (bandMom g n)), Real.exp (-(bandMom g n * dist x (cfg.x i.1) / 4))) := by
              rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => by
                have := Zk_nonneg cfg g hCZ n x; positivity)]
              congr 1; ext i; ring_nf
          _ ≤ ENNReal.ofReal (Zk cfg g CZ n x * Real.exp (-(3 * Scales.K g / 32)) * packE) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum x) (by
                have := Zk_nonneg cfg g hCZ n x; positivity))
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by have := packE_pos; positivity)]
              congr 1; ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The profile on the support of `R` -/

/-- **Case (c)** (paper, lines 1702–1703): if the profile `e^{-1/g} t² e^{-10⁵ v}` lies below `V`,
`V^g ≤ 2R^g` and `R > 0`, then `t^{2g} R ≤ (2e)^{3/2} e^{3·10⁵ g v/2} w(R) R^{1+g}`. -/
theorem case_c_le {g t R V v : ℝ} (hg : 0 < g) (ht : 0 < t) (hR : 0 < R) (hv : 0 ≤ v)
    (hV : Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * v)) < V)
    (hRV : V ^ g ≤ 2 * R ^ g) :
    t ^ (2 * g) * R ≤ (2 * Real.exp 1) ^ (3 / 2 : ℝ) * Real.exp (3 / 2 * 10 ^ 5 * g * v) *
      wgt g t R * R ^ (1 + g) := by
  have hV0 : 0 < V := lt_of_le_of_lt (by positivity) hV
  have h2e : 0 < 2 * Real.exp 1 := by positivity
  -- `log V ≤ log 2/g + log R`
  have hlogV : Real.log V ≤ Real.log 2 / g + Real.log R := by
    have h1 : g * Real.log V ≤ Real.log 2 + g * Real.log R := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hV0 g) hRV
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hR g).ne', Real.log_rpow hV0,
        Real.log_rpow hR] at this
      linarith
    rw [div_add' _ _ _ hg.ne', le_div_iff₀ hg]
    linarith
  -- `log t² - 10⁵ v - 1/g < log V`
  have hlogH : 2 * Real.log t - 10 ^ 5 * v - 1 / g < Real.log V := by
    have h1 := Real.log_lt_log (by positivity) hV
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne'
      (by positivity), Real.log_exp, Real.log_exp, Real.log_pow] at h1
    push_cast at h1
    linarith
  set ℓ := Real.log (R / t ^ 2) with hℓ
  have hℓe : ℓ = Real.log R - 2 * Real.log t := by
    rw [hℓ, Real.log_div hR.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlog2e : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the exponent inequality
  have key : -(g * ℓ) + g / 2 * |ℓ| ≤ 3 / 2 * (Real.log 2 + 1) + 3 / 2 * 10 ^ 5 * g * v := by
    rcases le_or_gt 0 ℓ with hℓ0 | hℓ0
    · rw [abs_of_nonneg hℓ0]
      nlinarith [mul_nonneg hg.le hℓ0, mul_nonneg hg.le hv]
    · rw [abs_of_neg hℓ0]
      have h1 : -ℓ < (Real.log 2 + 1) / g + 10 ^ 5 * v := by
        rw [hℓe]
        have : (Real.log 2 + 1) / g = Real.log 2 / g + 1 / g := by ring
        linarith
      have h2 : g * -ℓ < (Real.log 2 + 1) + 10 ^ 5 * g * v := by
        have := mul_lt_mul_of_pos_left h1 hg
        rw [mul_add, mul_div_cancel₀ _ hg.ne'] at this
        linarith
      nlinarith
  -- exponentiate
  have hw : wgt g t R = Real.exp (-(g / 2) * |ℓ|) := by
    unfold wgt; rw [ite_eq_left hR]
  rw [hw]
  have e1 : t ^ (2 * g) * R = Real.exp (2 * g * Real.log t + Real.log R) := by
    rw [Real.exp_add, Real.exp_log hR, Real.rpow_def_of_pos ht]; ring_nf
  have e2 : (2 * Real.exp 1) ^ (3 / 2 : ℝ) * Real.exp (3 / 2 * 10 ^ 5 * g * v) *
      Real.exp (-(g / 2) * |ℓ|) * R ^ (1 + g) =
      Real.exp (3 / 2 * (Real.log 2 + 1) + 3 / 2 * 10 ^ 5 * g * v + -(g / 2) * |ℓ| +
        (1 + g) * Real.log R) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos h2e,
      Real.rpow_def_of_pos hR, hlog2e]
    ring_nf
  rw [e1, e2]
  refine Real.exp_le_exp.2 ?_
  have hgl : g * ℓ = g * Real.log R - 2 * (g * Real.log t) := by rw [hℓe]; ring
  linarith [key, hgl]

/-! ### The good squares near a site -/

theorem setLIntegral_mono_of_forall {Q : Fin 2 → ℤ} {f f' : Plane → ℝ≥0∞}
    (h : ∀ y ∈ unitSquare Q, f y ≤ f' y) :
    ∫⁻ y in unitSquare Q, f y ≤ ∫⁻ y in unitSquare Q, f' y :=
  lintegral_mono_ae ((ae_restrict_iff' (measurableSet_unitSquare Q)).2 (Eventually.of_forall h))

theorem lintegral_bandScale_ne_top {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}
    (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ) {q : ℝ} (hq : 0 ≤ q) (Q : Fin 2 → ℤ) :
    ∫⁻ y in unitSquare Q, ENNReal.ofReal (Config.bandScale κ (cfg.R g) y ^ q) ≠ ∞ := by
  obtain ⟨M, hM⟩ := hb.V_bdd
  refine lintegral_rpow_ne_top (fun y => mul_nonneg (by positivity) (cfg.R_nonneg g _))
    (M := (κ ^ 2)⁻¹ * M) (fun y => mul_le_mul_of_nonneg_left
      ((cfg.R_le_V g hb.V_nonneg _).trans (hM ⟨_, rfl⟩)) (by positivity)) hq Q

open Classical in
/-- **The good squares near a site**: `∫_{κ|y - x_i| < T/3, κy good} R ≤ 2π(T/3 + 2)² g^{20}`. -/
theorem good_mass_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ}
    (hb : cfg.Basic g) (hg : 0 < g) (n : ℤ) (x₀ : Plane) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ x, (if bandMom g n * dist x x₀ < T / 3 ∧
        bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
      ENNReal.ofReal (cfg.R g x) else 0) ≤
    ENNReal.ofReal ((T / 3 + 2) ^ 2 * Real.pi * (2 * g ^ 20)) := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  set E := cfg.bandExt g c₀ CZ n with hE
  set ψ : Plane → ℝ≥0∞ := fun y => if dist y (bandMom g n • x₀) < T / 3 ∧ y ∉ E.badSet then
    ENNReal.ofReal (E.R y) else 0 with hψ
  have hRE : ∀ y, 0 ≤ E.R y := fun y => mul_nonneg (by positivity) (cfg.R_nonneg g _)
  have hREm : Measurable E.R :=
    measurable_const.mul ((cfg.measurable_R g hb).comp (measurable_const_smul _))
  -- back to band units
  have hcv : ∫⁻ x, (if bandMom g n * dist x x₀ < T / 3 ∧ bandMom g n • x ∉ E.badSet then
      ENNReal.ofReal (cfg.R g x) else 0) = ∫⁻ y, ψ y := by
    rw [lintegral_eq_smul hκ ψ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hd : dist (bandMom g n • x) (bandMom g n • x₀) = bandMom g n * dist x x₀ := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hκ]
    have hR : E.R (bandMom g n • x) = (bandMom g n ^ 2)⁻¹ * cfg.R g x := by
      show (bandMom g n ^ 2)⁻¹ * cfg.R g ((bandMom g n)⁻¹ • bandMom g n • x) = _
      rw [inv_smul_smul₀ hκ.ne']
    simp only [hψ, hd, hR]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    · rw [mul_zero]
  rw [hcv, lintegral_eq_tsum_unitSquare]
  have hQ : ∀ Q : Fin 2 → ℤ, ∫⁻ y in unitSquare Q, ψ y ≤
      (if (unitSquare Q ∩ ball (bandMom g n • x₀) (T / 3)).Nonempty then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (2 * g ^ 20) := by
    intro Q
    by_cases hne : (unitSquare Q ∩ ball (bandMom g n • x₀) (T / 3)).Nonempty
    swap
    · have h0 : ∀ y ∈ unitSquare Q, ψ y ≤ 0 := fun y hy => by
        have : ¬ (dist y (bandMom g n • x₀) < T / 3) := fun h' => hne ⟨y, hy, mem_ball.2 h'⟩
        simp only [hψ, this, false_and, ite_false, le_refl]
      calc ∫⁻ y in unitSquare Q, ψ y ≤ ∫⁻ y in unitSquare Q, (0 : ℝ≥0∞) :=
            setLIntegral_mono_of_forall h0
        _ = 0 := by simp
        _ ≤ _ := zero_le
    by_cases hbad : Q ∈ E.bad
    · have h0 : ∀ y ∈ unitSquare Q, ψ y ≤ 0 := fun y hy => by
        have : y ∈ E.badSet := Set.mem_iUnion₂.2 ⟨Q, hbad, hy⟩
        simp only [hψ, this, not_true_eq_false, and_false, ite_false, le_refl]
      calc ∫⁻ y in unitSquare Q, ψ y ≤ ∫⁻ y in unitSquare Q, (0 : ℝ≥0∞) :=
            setLIntegral_mono_of_forall h0
        _ = 0 := by simp
        _ ≤ _ := zero_le
    have hgood : sqLpNorm (1 + g / 2) E.R Q ≤ g ^ 20 := by
      by_contra hc
      exact hbad (Or.inl (not_le.1 hc))
    simp only [hne, ite_true, one_mul]
    calc ∫⁻ y in unitSquare Q, ψ y ≤ ∫⁻ y in unitSquare Q, ENNReal.ofReal (E.R y) :=
          lintegral_mono fun y => by
            simp only [hψ]
            split_ifs
            · exact le_rfl
            · exact zero_le
      _ ≤ ENNReal.ofReal (2 * g ^ 20) :=
          lintegral_le_two_of_sqLpNorm_le hRE hREm (by positivity) (by linarith)
            (lintegral_bandScale_ne_top cfg hb hκ (by positivity) Q) hgood
  calc ∑' Q : Fin 2 → ℤ, ∫⁻ y in unitSquare Q, ψ y
      ≤ ∑' Q : Fin 2 → ℤ, (if (unitSquare Q ∩ ball (bandMom g n • x₀) (T / 3)).Nonempty then
          (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (2 * g ^ 20) := tsum_le_tsum hQ
    _ = (∑' Q : Fin 2 → ℤ, (if (unitSquare Q ∩ ball (bandMom g n • x₀) (T / 3)).Nonempty then
          (1 : ℝ≥0∞) else 0)) * ENNReal.ofReal (2 * g ^ 20) := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal ((T / 3 + 2) ^ 2 * Real.pi) * ENNReal.ofReal (2 * g ^ 20) :=
        mul_le_mul_left (tsum_unitSquare_meet_le _ (by positivity)) _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end Oneside

end LTSmallExp.Comparison
