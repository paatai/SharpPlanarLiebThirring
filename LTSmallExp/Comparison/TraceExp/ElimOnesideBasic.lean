import LTSmallExp.Comparison.TraceExp.ElimDefs

/-!
# Section 10, (oneside): elementary facts

Elementary facts used in the proof of the one-sided bound (oneside) (paper, lines 1677–1706).

* `ofReal_integral_le`, `ofReal_tsum_le`: `ofReal ∫ f ≤ ∫⁻ ofReal f` and
  `ofReal Σ f ≤ Σ ofReal f` for `f ≥ 0`, with no integrability or summability assumption (a
  non-integrable function has integral zero, a non-summable family has sum zero).
* `Lfun_sq`, `Lfun_sq_le_exp`, `Lfun_sq_anti`: `L(v)² = e^{-2v}/(1+v) ≤ e^{-2v}` for `v ≥ 0`, and
  `L²` is antitone on `[0, ∞)`.
* Lattice unit squares: measurability, the partition of the plane, unit area, diameter at most
  `2`, and `tsum_unitSquare_meet_le`: at most `π(ρ+2)²` of them meet a ball of radius `ρ`.
* `lintegral_comp_inv_smul_eq`: the band change of variables `∫ φ(κ⁻¹ y) dy = κ² ∫ φ`, and
  `bandExt_siteMass_eq`: the mass of the band data seen from an active site is the moment
  `m_i` of (exc) (`Config.siteMoment`).
* `bandRho_ge_half`, `bandRho_ge_full`: lower bounds for `ρ(z) = √(Re e^{2z})` on the half
  rectangle `ℛ_i` and on the band rectangle.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p r)

namespace Oneside

/-! ### Conversions to `ℝ≥0∞` -/

theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) hi.aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

theorem ofReal_tsum_le {β : Type*} {f : β → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ENNReal.ofReal (∑' n, f n) ≤ ∑' n, ENNReal.ofReal (f n) := by
  by_cases hs : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact zero_le

/-! ### The function `L` -/

theorem Lfun_nonneg (v : ℝ) : 0 ≤ Lfun v :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem Lfun_sq {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 = Real.exp (-(2 * v)) / (1 + v) := by
  rw [Lfun, div_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * -v = -(2 * v) by push_cast; ring]

theorem Lfun_sq_le_exp {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 ≤ Real.exp (-(2 * v)) := by
  rw [Lfun_sq hv]
  exact div_le_self (Real.exp_pos _).le (by linarith)

theorem Lfun_sq_anti {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) : Lfun w ^ 2 ≤ Lfun v ^ 2 := by
  rw [Lfun_sq hv, Lfun_sq (hv.trans hvw)]
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by linarith)
    (by linarith)

/-! ### Lattice unit squares -/

theorem measurableSet_unitSquare (n : Fin 2 → ℤ) : MeasurableSet (unitSquare n) := by
  have e : unitSquare n = ⋂ a, (fun y : Plane => y a) ⁻¹' Ico (n a : ℝ) (n a + 1) := by
    ext y; simp [unitSquare]
  rw [e]
  exact MeasurableSet.iInter fun a =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) a).measurable measurableSet_Ico

theorem mem_unitSquare_iff {y : Plane} {n : Fin 2 → ℤ} :
    y ∈ unitSquare n ↔ n = fun a => ⌊y a⌋ := by
  refine ⟨fun h => funext fun a => (Int.floor_eq_iff.2 (h a)).symm, fun h a => ?_⟩
  rw [h]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem pairwise_disjoint_unitSquare : Pairwise (Function.onFun Disjoint unitSquare) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun _ hm hn => hmn ?_
  rw [mem_unitSquare_iff.1 hm, mem_unitSquare_iff.1 hn]

theorem iUnion_unitSquare : (⋃ n, unitSquare n) = univ :=
  eq_univ_of_forall fun _ => mem_iUnion.2 ⟨_, mem_unitSquare_iff.2 rfl⟩

/-- The lattice unit squares partition the plane: `∫ φ = Σ_n ∫_{Q_n} φ`. -/
theorem lintegral_eq_tsum_unitSquare (φ : Plane → ℝ≥0∞) :
    ∫⁻ y, φ y = ∑' n, ∫⁻ y in unitSquare n, φ y := by
  rw [← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
    iUnion_unitSquare, Measure.restrict_univ]

/-- Two points of a lattice unit square are at distance at most `2`. -/
theorem dist_le_two_of_mem_unitSquare {m : Fin 2 → ℤ} {y y' : Plane} (hy : y ∈ unitSquare m)
    (hy' : y' ∈ unitSquare m) : dist y y' ≤ 2 := by
  have h : ∀ a, dist (y a) (y' a) ^ 2 ≤ 1 := fun a => by
    obtain ⟨h1, h2⟩ := hy a
    obtain ⟨h3, h4⟩ := hy' a
    rw [Real.dist_eq, sq_abs]
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  calc _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith [h 0, h 1])
    _ = 2 := Real.sqrt_sq zero_le_two

theorem volume_unitSquare (n : Fin 2 → ℤ) : volume (unitSquare n) = 1 := by
  have e : unitSquare n = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (Set.univ.pi fun a => Ico (n a : ℝ) (n a + 1)) := by
    ext y; simp [unitSquare]
  rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun a => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The distance from a point to a lattice unit square is at least the distance to any of its
points minus `2`. -/
theorem infDist_unitSquare_ge {n : Fin 2 → ℤ} {q : Plane} (hq : q ∈ unitSquare n) (x : Plane) :
    dist x q - 2 ≤ infDist x (unitSquare n) := by
  refine (le_infDist ⟨q, hq⟩).2 fun y hy => ?_
  linarith [dist_triangle x y q, dist_le_two_of_mem_unitSquare hy hq]

open Classical in
/-- **Squares meeting a ball.** At most `π(ρ + 2)²` lattice unit squares meet `B(c, ρ)`. -/
theorem tsum_unitSquare_meet_le (c : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑' n : Fin 2 → ℤ, (if (unitSquare n ∩ ball c ρ).Nonempty then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal ((ρ + 2) ^ 2 * Real.pi) := by
  classical
  set P : (Fin 2 → ℤ) → Prop := fun n => (unitSquare n ∩ ball c ρ).Nonempty with hP
  set B : (Fin 2 → ℤ) → Set Plane := fun n => if P n then unitSquare n else ∅ with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    by_cases h : P n
    · simp only [hB, h, ite_true]; exact measurableSet_unitSquare n
    · simp only [hB, h, ite_false]; exact MeasurableSet.empty
  have hBsub : ∀ n, B n ⊆ unitSquare n := fun n => by
    by_cases h : P n
    · simp only [hB, h, ite_true]; exact le_rfl
    · simp only [hB, h, ite_false]; exact empty_subset _
  have hBd : Pairwise (Function.onFun Disjoint B) := fun m n hmn =>
    (pairwise_disjoint_unitSquare hmn).mono (hBsub m) (hBsub n)
  have hvol : ∀ n, volume (B n) = if P n then 1 else 0 := fun n => by
    by_cases h : P n
    · simp only [hB, h, ite_true, volume_unitSquare]
    · simp only [hB, h, ite_false, measure_empty]
  have hsub : (⋃ n, B n) ⊆ ball c (ρ + 2) := by
    refine iUnion_subset fun n y hy => ?_
    by_cases h : P n
    · simp only [hB, h, ite_true] at hy
      obtain ⟨z, hzQ, hzb⟩ := h
      rw [mem_ball] at hzb ⊢
      linarith [dist_triangle y z c, dist_le_two_of_mem_unitSquare hy hzQ]
    · simp only [hB, h, ite_false] at hy
      exact absurd hy (notMem_empty y)
  calc ∑' n, (if P n then (1 : ℝ≥0∞) else 0) = ∑' n, volume (B n) := by simp only [hvol]
    _ = volume (⋃ n, B n) := (measure_iUnion hBd hBm).symm
    _ ≤ volume (ball c (ρ + 2)) := measure_mono hsub
    _ = ENNReal.ofReal ((ρ + 2) ^ 2 * Real.pi) := by
        rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]

/-! ### The band change of variables -/

theorem lintegral_comp_smul_eq {s : ℝ} (hs : 0 < s) (φ : Plane → ℝ≥0∞) :
    ∫⁻ x, φ (s • x) = ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ x, φ x := by
  let e : Plane ≃ᵐ Plane := (Homeomorph.smul (Units.mk0 s hs.ne')).toMeasurableEquiv
  have h1 : ∫⁻ x, φ (s • x) = ∫⁻ y, φ y ∂(Measure.map e volume) :=
    (lintegral_map_equiv φ e).symm
  have he : (e : Plane → Plane) = fun x => s • x := rfl
  rw [h1, he, Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_nonneg (by positivity), smul_eq_mul]

/-- `∫ φ(κ⁻¹ y) dy = κ² ∫ φ`. -/
theorem lintegral_comp_inv_smul_eq {κ : ℝ} (hκ : 0 < κ) (φ : Plane → ℝ≥0∞) :
    ∫⁻ y, φ (κ⁻¹ • y) = ENNReal.ofReal (κ ^ 2) * ∫⁻ x, φ x := by
  rw [lintegral_comp_smul_eq (inv_pos.2 hκ), inv_pow, inv_inv]

theorem dist_inv_smul {κ : ℝ} (hκ : 0 < κ) (y x : Plane) :
    κ * dist (κ⁻¹ • y) x = dist y (κ • x) := by
  have h : dist y (κ • x) = dist (κ • (κ⁻¹ • y)) (κ • x) := by
    rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  rw [h, dist_smul₀, Real.norm_eq_abs, abs_of_pos hκ]

/-- The mass of the band data seen from an active site is the moment `m_i` of (exc). -/
theorem bandExt_siteMass_eq {ι : Type*} [Fintype ι] (cfg : Config ι) (g c₀ CZ : ℝ) (n : ℤ)
    (i : ↥(cfg.active g (bandMom g n))) :
    (cfg.bandExt g c₀ CZ n).siteMass i = cfg.siteMoment g CZ n i.1 := by
  classical
  have hκ : 0 < bandMom g n := Real.exp_pos _
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun x => (bandMom g n ^ 2)⁻¹ *
      ((∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j x) *
        Real.exp (-(bandMom g n * dist x (cfg.x i.1) / 4))) := ⟨_, rfl⟩
  have h1 : (cfg.bandExt g c₀ CZ n).siteMass i = ∫ y, F ((bandMom g n)⁻¹ • y) := by
    simp only [ExtData.siteMass, Config.bandExt, Config.bandScale, hF]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [dist_inv_smul hκ y (cfg.x i.1)]
    ring
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg volume F hκ.le, finrank_euclideanSpace_fin,
    smul_eq_mul, hF, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp only [Config.siteMoment]

/-! ### Lower bounds for `ρ(z) = √(Re e^{2z})` -/

theorem bandRho_eq (z : ℂ) : bandRho z = Real.exp z.re * Real.sqrt (Real.cos (2 * z.im)) := by
  have h1 : (Complex.exp (2 * z)).re = Real.exp (2 * z.re) * Real.cos (2 * z.im) := by
    rw [Complex.exp_re]; simp [Complex.mul_re, Complex.mul_im]
  rw [bandRho, h1, Real.sqrt_mul (Real.exp_pos _).le, show 2 * z.re = z.re + z.re by ring,
    Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- `√(cos 2y) ≥ √(1 - d²)` for `|y| ≤ 7d/10`. -/
theorem sqrt_cos_ge {d y : ℝ} (hy : |y| ≤ 7 / 10 * d) :
    Real.sqrt (1 - d ^ 2) ≤ Real.sqrt (Real.cos (2 * y)) := by
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * y)
  have h2 : y ^ 2 ≤ (7 / 10 * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  nlinarith

/-- The factor `λ = e^{-2/T} √(1 - d²)` of the half rectangle. -/
def lamHalf (d T : ℝ) : ℝ := Real.exp (-(2 / T)) * Real.sqrt (1 - d ^ 2)

/-- The factor `λ = e^{-27d/10} √(1 - d²)` of the band rectangle. -/
def lamFull (d : ℝ) : ℝ := Real.exp (-(27 / 10 * d)) * Real.sqrt (1 - d ^ 2)

/-- On the half rectangle `ℛ_i`: `ρ(z) ≥ e^{z_i} e^{-2/T} √(1 - d²)`. -/
theorem bandRho_ge_half {d T zi : ℝ} {z : ℂ} (hz : z ∈ halfRect d T zi) :
    Real.exp zi * lamHalf d T ≤ bandRho z := by
  obtain ⟨⟨-, him⟩, hre⟩ := hz
  rw [bandRho_eq, lamHalf, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (sqrt_cos_ge him.le) (Real.sqrt_nonneg _)
    (Real.exp_pos _).le

/-- On the band rectangle, for a mark `|z_i| ≤ 2d`: `ρ(z) ≥ e^{z_i} e^{-27d/10} √(1 - d²)`. -/
theorem bandRho_ge_full {d zi : ℝ} {z : ℂ} (hz : z ∈ bandRect d) (hzi : |zi| ≤ 2 * d) :
    Real.exp zi * lamFull d ≤ bandRho z := by
  obtain ⟨hre, him⟩ := hz
  rw [bandRho_eq, lamFull, ← mul_assoc, ← Real.exp_add]
  have h1 := (abs_lt.1 hre).1
  have h2 := (abs_le.1 hzi).2
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (sqrt_cos_ge him.le) (Real.sqrt_nonneg _)
    (Real.exp_pos _).le

theorem sqrt_one_sub_sq_ge {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1 - d ^ 2 ≤ Real.sqrt (1 - d ^ 2) := by
  have h0 : 0 ≤ 1 - d ^ 2 := by nlinarith
  have h1 : 1 - d ^ 2 ≤ 1 := by nlinarith
  calc 1 - d ^ 2 = Real.sqrt ((1 - d ^ 2) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (1 - d ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

theorem lamHalf_le_one (d T : ℝ) (hT : 0 < T) : lamHalf d T ≤ 1 := by
  rw [lamHalf]
  have h1 : Real.exp (-(2 / T)) ≤ 1 := Real.exp_le_one_iff.2 (by have := div_pos two_pos hT; linarith)
  have h2 : Real.sqrt (1 - d ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem lamFull_le_one {d : ℝ} (hd : 0 ≤ d) : lamFull d ≤ 1 := by
  rw [lamFull]
  have h1 : Real.exp (-(27 / 10 * d)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.sqrt (1 - d ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `1 - λ ≤ 2/T + d²` on the half rectangle. -/
theorem one_sub_lamHalf_le {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T) :
    1 - lamHalf d T ≤ 2 / T + d ^ 2 := by
  rw [lamHalf]
  have h1 : 1 - 2 / T ≤ Real.exp (-(2 / T)) := by
    have := Real.add_one_le_exp (-(2 / T)); linarith
  have h2 := sqrt_one_sub_sq_ge hd0 hd1
  have h3 : 0 ≤ Real.exp (-(2 / T)) := (Real.exp_pos _).le
  have h4 : Real.exp (-(2 / T)) ≤ 1 := Real.exp_le_one_iff.2 (by have := div_pos two_pos hT; linarith)
  have h5 : 0 ≤ d ^ 2 := sq_nonneg d
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- `1 - λ ≤ 3d` on the band rectangle, for `d ≤ 1/4`. -/
theorem one_sub_lamFull_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) :
    1 - lamFull d ≤ 3 * d := by
  rw [lamFull]
  have h1 : 1 - 27 / 10 * d ≤ Real.exp (-(27 / 10 * d)) := by
    have := Real.add_one_le_exp (-(27 / 10 * d)); linarith
  have h2 := sqrt_one_sub_sq_ge hd0 (by linarith)
  have h3 : 0 ≤ Real.exp (-(27 / 10 * d)) := (Real.exp_pos _).le
  have h4 : Real.exp (-(27 / 10 * d)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end Oneside

end LTSmallExp.Comparison
