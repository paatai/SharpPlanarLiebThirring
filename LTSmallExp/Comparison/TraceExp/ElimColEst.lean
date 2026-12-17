import LTSmallExp.Comparison.TraceExp.ElimColIdent
import LTSmallExp.Comparison.TraceExp.ElimColLattice
import LTSmallExp.Comparison.Fields.OneSiteSobolev

/-!
# Section 10: the column estimate (col) (lines 1658–1679)

On the band rectangle, with `s = e^{2z}`, `ρ = √(Re s) ∈ [1/8, 3]`, `U = (1 − K_{Y₀})⁻¹`:

* `G_{A₀}h = w + G√Y₀ U W₀` and `Y₀G_{A₀}h = √Y₀ U W₀`, so that
  `B/√(2π) = T₁ − Op U W₀` with the local part `T₁ = χh − 2∇χ·∇w − (Δχ)w` and
  `Op = 2Σ_k ∂_kχ ∂_kG√Y₀ + (Δχ)G√Y₀`, bounded by the form bound.
* `T₁` vanishes unless `|y − x_j| ≥ K/8` for all `j` and `y` is within two of a bad square; such
  a square is far (`ℬ₀`), so the source obeys `src_small` there, and the decay of `u_i` gives
  local `L²` bounds `CL(ρD_{in})` on the unit squares `Q_n`, `D_{in} = dist(x_i, Q_n)`.
* `|W₀_i|² ≤ C Y₀ L(ρ|y − x_i|)²` on `|y − x_i| ≥ K/8`, and `∫_{Q_n} Y₀ ≤ 24`.
* Single columns: the local bounds of `T₁` are summed over the squares near the far bad squares;
  combinations: the Schur test with `a_{in} = CL(ρD_{in})1_{D_{in} ≥ K/8 − 3/2}` gives
  `Ce^{−K/64}`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison.ElimCol

open LTFixedRank (L2 L2C)
open OneSiteSobolev (volume_unitSquare)

variable {Cu Cψ : ℝ} {N : ℕ} {D : RealFormData N} {P : ElimChoice}

/-! ### Unit squares -/

theorem squareCenter_mem (n : Fin 2 → ℤ) : squareCenter n ∈ unitSquare n := by
  intro a
  simp only [squareCenter]
  constructor <;> linarith

theorem unitSquare_nonempty (n : Fin 2 → ℤ) : (unitSquare n).Nonempty :=
  ⟨_, squareCenter_mem n⟩

theorem dist_squareCenter_le {n : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n) :
    dist y (squareCenter n) ≤ 3 / 4 := by
  rw [dist_eq_norm]
  have h : ∀ a, (y - squareCenter n) a ^ 2 ≤ 1 / 4 := fun a => by
    have := hy a
    simp only [squareCenter, PiLp.sub_apply]
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (sub_pos.2 this.2).le]
  have hsq : ‖y - squareCenter n‖ ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1]
  nlinarith [norm_nonneg (y - squareCenter n)]

theorem dist_le_of_mem_unitSquare {n : Fin 2 → ℤ} {y y' : Plane} (hy : y ∈ unitSquare n)
    (hy' : y' ∈ unitSquare n) : dist y y' ≤ 3 / 2 := by
  have h1 := dist_squareCenter_le hy
  have h2 := dist_squareCenter_le hy'
  have := dist_triangle_right y y' (squareCenter n)
  linarith

/-- `|x − y| ≤ dist(x, Q_n) + 3/2` for `y ∈ Q_n`. -/
theorem dist_le_infDist_add {n : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n) (x : Plane) :
    dist x y ≤ infDist x (unitSquare n) + 3 / 2 := by
  have : dist x y - 3 / 2 ≤ infDist x (unitSquare n) := by
    refine (le_infDist (unitSquare_nonempty n)).2 fun q hq => ?_
    have := dist_le_of_mem_unitSquare hq hy
    have := dist_triangle x q y
    linarith
  linarith

/-- The squares within two of `Q_m` have `|n − m|_∞ ≤ 3`. -/
theorem mem_box_of_infDist_le {n m : Fin 2 → ℤ} {y : Plane} (hy : y ∈ unitSquare n)
    (h : infDist y (unitSquare m) ≤ 2) : n ∈ Finset.Icc (m - 3) (m + 3) := by
  obtain ⟨q, hq, hd⟩ := (infDist_lt_iff (unitSquare_nonempty m)).1
    (h.trans_lt (by norm_num : (2 : ℝ) < 5 / 2))
  have hc : ∀ a, |y a - q a| < 5 / 2 := fun a =>
    lt_of_le_of_lt (by rw [← Real.dist_eq]; exact PiLp.dist_apply_le y q a) hd
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro a
    have h1 := hy a
    have h2 := hq a
    have h3 := (abs_lt.1 (hc a)).1
    have : ((m a - 3 : ℤ) : ℝ) < (n a : ℝ) + 1 := by push_cast; linarith
    have := Int.cast_lt.1 (by push_cast at this ⊢; linarith : ((m a - 4 : ℤ) : ℝ) < n a)
    simp only [Pi.sub_apply, Pi.ofNat_apply]
    omega
  · intro a
    have h1 := hy a
    have h2 := hq a
    have h3 := (abs_lt.1 (hc a)).2
    have := Int.cast_lt.1 (by push_cast; linarith : ((n a : ℤ) : ℝ) < ((m a + 4 : ℤ) : ℝ))
    simp only [Pi.add_apply, Pi.ofNat_apply]
    omega

theorem card_box (m : Fin 2 → ℤ) : (Finset.Icc (m - 3) (m + 3)).card = 49 := by
  have h : ∀ a : ℤ, (a + 3 + 1 - (a - 3)).toNat = 7 := fun a => by
    rw [show a + 3 + 1 - (a - 3) = 7 by ring]; rfl
  rw [Pi.card_Icc]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.ofNat_apply, Int.card_Icc, Fin.prod_univ_two, h]
  rfl

/-! ### The shift of `L` -/

/-- The constant `e^{3a}√(1 + 3a)` of a shift by `a` at `ρ ≤ 3`. -/
def shiftC (a : ℝ) : ℝ := Real.exp (3 * a) * Real.sqrt (1 + 3 * a)

theorem shiftC_nonneg (a : ℝ) : 0 ≤ shiftC a :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- `L(ρD) ≤ e^{3a}√(1 + 3a) L(ρD′)` if `D ≥ D′ − a`, `0 ≤ ρ ≤ 3`. -/
theorem Lfun_le_of_sub_le {ρ a d d' : ℝ} (hρ : 0 ≤ ρ) (hρ3 : ρ ≤ 3) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (h : d' - a ≤ d) :
    Lfun (ρ * d) ≤ shiftC a * Lfun (ρ * d') := by
  have h1 : Lfun (ρ * d) ≤ Lfun (max 0 (ρ * d' - ρ * a)) :=
    Lfun_le_Lfun (le_max_left _ _) (max_le (by positivity) (by nlinarith))
  have h2 := Lfun_max_sub_le (mul_nonneg hρ ha) (mul_nonneg hρ hd')
  have h3 : Real.exp (ρ * a) * Real.sqrt (1 + ρ * a) ≤
      Real.exp (3 * a) * Real.sqrt (1 + 3 * a) := by
    have : ρ * a ≤ 3 * a := mul_le_mul_of_nonneg_right hρ3 ha
    gcongr
  have hL : 0 ≤ Lfun (ρ * d') := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  calc Lfun (ρ * d) ≤ Real.exp (ρ * a) * Real.sqrt (1 + ρ * a) * Lfun (ρ * d') := h1.trans h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hL

theorem Lfun_nonneg' (v : ℝ) : 0 ≤ Lfun v :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-! ### The potential `Y₀` on unit squares -/

theorem integrableOn_unitSquare_of_bdd {f : Plane → ℝ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ y, |f y| ≤ M) (n : Fin 2 → ℤ) : IntegrableOn f (unitSquare n) := by
  refine Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · rw [volume_unitSquare]; exact ENNReal.one_ne_top
  · exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y

/-- On a good square, `∫_{Q_n} V ≤ 2` for `V = R, Z_κ` (`L^q` norm `≤ g^{20} ≤ 1`). -/
theorem integral_le_two_of_sqLpNorm {V : Plane → ℝ} {q : ℝ} (hq : 1 ≤ q) (hV : Measurable V)
    (h0 : ∀ y, 0 ≤ V y) (hb : BddAbove (range V)) {n : Fin 2 → ℤ}
    (h : sqLpNorm q V n ≤ 1) : ∫ y in unitSquare n, V y ≤ 2 := by
  obtain ⟨M, hM⟩ := hb
  have hM' : ∀ y, V y ≤ M := fun y => hM ⟨y, rfl⟩
  have hM0 : 0 ≤ M := (h0 0).trans (hM' 0)
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hpow_meas : Measurable fun y => |V y| ^ q :=
    (continuous_abs.measurable.comp hV).pow_const q
  have hpow_bdd : ∀ y, |(|V y| ^ q)| ≤ M ^ q := fun y => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (h0 y)]
    exact Real.rpow_le_rpow (h0 y) (hM' y) hq0.le
  have hI0 : 0 ≤ ∫ y in unitSquare n, |V y| ^ q :=
    setIntegral_nonneg (measurableSet_unitSquare n) fun y _ =>
      Real.rpow_nonneg (abs_nonneg _) _
  have hI : ∫ y in unitSquare n, |V y| ^ q ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have : 1 < (∫ y in unitSquare n, |V y| ^ q) ^ (1 / q) :=
      Real.one_lt_rpow hlt (by positivity)
    exact absurd h (not_le.2 this)
  have hle : ∀ y, V y ≤ 1 + |V y| ^ q := fun y => by
    rcases le_or_gt (V y) 1 with hy | hy
    · linarith [Real.rpow_nonneg (abs_nonneg (V y)) q]
    · rw [abs_of_nonneg (h0 y)]
      have := Real.rpow_le_rpow_of_exponent_le hy.le hq
      rw [Real.rpow_one] at this
      linarith
  calc ∫ y in unitSquare n, V y ≤ ∫ y in unitSquare n, (1 + |V y| ^ q) := by
        refine setIntegral_mono_on ?_ ?_ (measurableSet_unitSquare n) fun y _ => hle y
        · exact integrableOn_unitSquare_of_bdd hV (fun y => by
            rw [abs_of_nonneg (h0 y)]; exact hM' y) n
        · exact (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).add
            (integrableOn_unitSquare_of_bdd hpow_meas hpow_bdd n)
    _ = 1 + ∫ y in unitSquare n, |V y| ^ q := by
        rw [integral_add (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
          (integrableOn_unitSquare_of_bdd hpow_meas hpow_bdd n)]
        simp [measureReal_def, volume_unitSquare]
    _ ≤ 2 := by linarith

theorem abs_Y₀_le (hD : D.Hyp Cu) : ∃ M, ∀ y, |D.Y₀ y| ≤ M := by
  obtain ⟨M, hM⟩ := hD.bddAbove_Y₀
  exact ⟨M, fun y => by rw [abs_of_nonneg (hD.Y₀_nonneg y)]; exact hM ⟨y, rfl⟩⟩

theorem integrableOn_Y₀ (hD : D.Hyp Cu) (n : Fin 2 → ℤ) : IntegrableOn D.Y₀ (unitSquare n) := by
  obtain ⟨M, hM⟩ := abs_Y₀_le hD
  exact integrableOn_unitSquare_of_bdd hD.measurable_Y₀ hM n

/-- `∫_{Q_n} Y₀ ≤ 24`: `Y₀ = 0` on the bad squares, and `Y₀ ≤ 8R + 4Z_κ` with `∫_{Q_n} R`,
`∫_{Q_n} Z_κ ≤ 2` on the good ones. -/
theorem integral_Y₀_le (hD : D.Hyp Cu) (n : Fin 2 → ℤ) : ∫ y in unitSquare n, D.Y₀ y ≤ 24 := by
  by_cases hn : n ∈ D.bad
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_]
    · norm_num
    · have : y ∈ D.badSet := mem_biUnion hn hy
      simp [ExtData.Y₀, this]
  · simp only [ExtData.bad, mem_ofPred_eq, not_or, not_lt] at hn
    have hq : (1 : ℝ) ≤ 1 + D.g / 2 := by linarith [hD.g_pos]
    have hg : D.g ^ 20 ≤ 1 := pow_le_one₀ hD.g_pos.le hD.g_le
    have hR := integral_le_two_of_sqLpNorm hq hD.R_meas hD.R_nonneg hD.R_bdd (hn.1.trans hg)
    have hZ := integral_le_two_of_sqLpNorm hq hD.Z_meas hD.Z_nonneg hD.Z_bdd (hn.2.trans hg)
    have hRi : IntegrableOn D.R (unitSquare n) := by
      obtain ⟨M, hM⟩ := hD.R_bdd
      exact integrableOn_unitSquare_of_bdd hD.R_meas (fun y => by
        rw [abs_of_nonneg (hD.R_nonneg y)]; exact hM ⟨y, rfl⟩) n
    have hZi : IntegrableOn D.Z (unitSquare n) := by
      obtain ⟨M, hM⟩ := hD.Z_bdd
      exact integrableOn_unitSquare_of_bdd hD.Z_meas (fun y => by
        rw [abs_of_nonneg (hD.Z_nonneg y)]; exact hM ⟨y, rfl⟩) n
    calc ∫ y in unitSquare n, D.Y₀ y ≤ ∫ y in unitSquare n, (8 * D.R y + 4 * D.Z y) :=
          setIntegral_mono_on (integrableOn_Y₀ hD n) ((hRi.const_mul 8).add (hZi.const_mul 4))
            (measurableSet_unitSquare n) fun y _ => (hD.Y₀_le_Xκ y).trans (hD.Xκ_le y)
      _ = 8 * (∫ y in unitSquare n, D.R y) + 4 * ∫ y in unitSquare n, D.Z y := by
          rw [integral_add (hRi.const_mul 8) (hZi.const_mul 4), integral_const_mul,
            integral_const_mul]
      _ ≤ 24 := by linarith

/-! ### Multipliers -/

theorem measurable_ofReal_of_continuous {m : Plane → ℝ} (hm : Continuous m) :
    Measurable fun y => (m y : ℂ) :=
  Complex.measurable_ofReal.comp hm.measurable

theorem coeFn_mulL2C_ofReal {m : Plane → ℝ} (hm : Continuous m) {M : ℝ}
    (hM : ∀ y, |m y| ≤ M) (f : L2C) :
    (mulL2C (fun y => (m y : ℂ)) f : Plane → ℂ) =ᵐ[volume] fun y => (m y : ℂ) * f y :=
  coeFn_mulL2C (measurable_ofReal_of_continuous hm)
    (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hM y) f

theorem abs_psi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) : |P.ψ y| ≤ 1 := by
  rw [abs_of_nonneg (hC.ψ_mem y).1]; exact (hC.ψ_mem y).2

theorem abs_chi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) : |P.χ y| ≤ 1 := by
  rw [abs_of_nonneg (hC.χ_mem y).1]; exact (hC.χ_mem y).2

theorem abs_partialR_psi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (k : Fin 2) (y : Plane) :
    |partialR P.ψ k y| ≤ Cψ :=
  (abs_partialR_le _ k y).trans (hC.ψ_deriv y).1

theorem abs_partialR_chi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (k : Fin 2) (y : Plane) :
    |partialR P.χ k y| ≤ Cψ :=
  (abs_partialR_le _ k y).trans (hC.χ_deriv y).1

theorem abs_laplR_psi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) : |laplR P.ψ y| ≤ 2 * Cψ :=
  (abs_laplR_le hC.ψ_smooth y).trans (by linarith [(hC.ψ_deriv y).2])

theorem abs_laplR_chi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) : |laplR P.χ y| ≤ 2 * Cψ :=
  (abs_laplR_le hC.χ_smooth y).trans (by linarith [(hC.χ_deriv y).2])

theorem Cψ_nonneg (hC : D.Cutoffs Cψ P.ψ P.χ) : 0 ≤ Cψ :=
  (norm_nonneg _).trans (hC.ψ_deriv 0).1

theorem continuous_partialR' {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (k : Fin 2) :
    Continuous (partialR ψ k) :=
  continuous_partialR (hψ.of_le (by norm_num)) k

/-! ### Decay of the fields -/

/-- `|u_i(y)| ≤ C L(ρ|y − x_i|)` for a.e. `y` with `|y − x_i| ≥ K/8`, from the decay on the unit
squares at distance `≥ 5`. -/
theorem ae_norm_field_le (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) (hK : 52 ≤ D.K)
    (i : Fin N) : ∀ᵐ y, D.K / 8 ≤ dist y (D.x i) →
      ‖(D.field i z : Plane → ℂ) y‖ ≤ Cu * shiftC (3 / 2) * Lfun (bandRho z * dist y (D.x i)) := by
  have hρ1 := bandRho_ge hD.d_le hz
  have hρ3 := bandRho_le hD.d_le hz
  have h : ∀ᵐ y, ∀ n : Fin 2 → ℤ, 5 ≤ infDist (D.x i) (unitSquare n) → y ∈ unitSquare n →
      ‖(D.field i z : Plane → ℂ) y‖ ≤ Cu * Lfun (bandRho z * infDist (D.x i) (unitSquare n)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h5 : 5 ≤ infDist (D.x i) (unitSquare n)
    · filter_upwards [(hD.decay i z hz n h5).1] with y hy using fun _ => hy
    · exact Eventually.of_forall fun y h => absurd h h5
  filter_upwards [h] with y hy hfar
  have hn : y ∈ unitSquare (fun a => ⌊y a⌋) := mem_unitSquare_iff.2 rfl
  have hd := dist_le_infDist_add hn (D.x i)
  rw [dist_comm] at hd
  have h5 : 5 ≤ infDist (D.x i) (unitSquare fun a => ⌊y a⌋) := by linarith
  refine (hy _ h5 hn).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD.Cu_pos.le
  exact Lfun_le_of_sub_le (by linarith) hρ3 (by norm_num) infDist_nonneg dist_nonneg
    (by linarith)

/-- `|u_i| ≤ Cu L(ρD_{in})` a.e. on `Q_n` if `D_{in} ≥ 5`. -/
theorem ae_norm_field_le_on (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) (i : Fin N)
    {n : Fin 2 → ℤ} (h5 : 5 ≤ infDist (D.x i) (unitSquare n)) :
    ∀ᵐ y ∂volume.restrict (unitSquare n),
      ‖(D.field i z : Plane → ℂ) y‖ ≤ Cu * Lfun (bandRho z * infDist (D.x i) (unitSquare n)) :=
  (ae_restrict_iff' (measurableSet_unitSquare n)).2 (hD.decay i z hz n h5).1

/-! ### The columns `w_i` and `W₀_i` pointwise -/

theorem coeFn_col (hC : D.Cutoffs Cψ P.ψ P.χ) {i : Fin N} (hi : i ∉ D.exc P) (z : ℂ) :
    (D.col P i z : Plane → ℂ) =ᵐ[volume]
      fun y => (D.α : ℂ)⁻¹ * ((P.ψ y : ℂ) * (D.field i z : Plane → ℂ) y) := by
  unfold RealFormData.col
  simp only [hi, ↓reduceIte]
  filter_upwards [Lp.coeFn_smul ((D.α : ℂ)⁻¹) (mulL2C (fun y => (P.ψ y : ℂ)) (D.field i z)),
    coeFn_mulL2C_ofReal hC.ψ_smooth.continuous (abs_psi_le hC) (D.field i z)] with y h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

theorem coeFn_col_exc {i : Fin N} (hi : i ∈ D.exc P) (z : ℂ) :
    (D.col P i z : Plane → ℂ) =ᵐ[volume] 0 := by
  unfold RealFormData.col
  simp only [hi, ↓reduceIte]
  exact Lp.coeFn_zero _ _ _

theorem coeFn_sqrtMulC_Y₀ (hD : D.Hyp Cu) (f : L2C) :
    (sqrtMulC D.Y₀ f : Plane → ℂ) =ᵐ[volume]
      fun y => ((Real.sqrt (D.Y₀ y) : ℝ) : ℂ) * f y := by
  obtain ⟨M, hM⟩ := hD.bddAbove_Y₀
  exact coeFn_mulL2C (measurable_sqrt_coe hD.measurable_Y₀)
    (norm_sqrt_coe_le fun y => hM ⟨y, rfl⟩) f

/-- `|W₀_i|² ≤ Y₀ |ψ|² |u_i|²` pointwise. -/
theorem ae_norm_W₀_sq_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) (i : Fin N) (z : ℂ) :
    ∀ᵐ y, ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2 ≤
      D.Y₀ y * (P.ψ y ^ 2 * ‖(D.field i z : Plane → ℂ) y‖ ^ 2) := by
  have hY := hD.Y₀_nonneg
  by_cases hi : i ∈ D.exc P
  · filter_upwards [coeFn_sqrtMulC_Y₀ hD (D.col P i z), coeFn_col_exc hi z] with y h1 h2
    rw [RealFormData.W₀, h1, h2]
    simp only [Pi.zero_apply, mul_zero, norm_zero]
    norm_num
    exact mul_nonneg (hY y) (by positivity)
  · filter_upwards [coeFn_sqrtMulC_Y₀ hD (D.col P i z), coeFn_col hC hi z] with y h1 h2
    rw [RealFormData.W₀, h1, h2]
    have hα : 1 ≤ D.α := hD.α_ge
    have hαinv : ‖(D.α : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact inv_le_one_of_one_le₀ hα
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (hY y), sq_abs]
    have h0 : 0 ≤ P.ψ y ^ 2 * ‖(D.field i z : Plane → ℂ) y‖ ^ 2 := by positivity
    have h1 : ‖(D.α : ℂ)⁻¹‖ ^ 2 ≤ 1 := by
      exact pow_le_one₀ (norm_nonneg _) hαinv
    calc D.Y₀ y * (‖(D.α : ℂ)⁻¹‖ ^ 2 * (P.ψ y ^ 2 * ‖(D.field i z : Plane → ℂ) y‖ ^ 2))
        ≤ D.Y₀ y * (1 * (P.ψ y ^ 2 * ‖(D.field i z : Plane → ℂ) y‖ ^ 2)) := by
          gcongr
          · exact hY y
      _ = _ := by ring

theorem measurable_Lfun : Measurable Lfun := by
  unfold Lfun
  exact (Real.measurable_exp.comp measurable_neg).div
    (Real.continuous_sqrt.measurable.comp (measurable_const.add measurable_id))

theorem integrable_Y₀ (hD : D.Hyp Cu) : Integrable D.Y₀ := by
  obtain ⟨M, hM⟩ := abs_Y₀_le hD
  have hK : IsCompact (tsupport D.R ∪ tsupport D.Z) := hD.R_compact.union hD.Z_compact
  have hsupp : Function.support D.Y₀ ⊆ tsupport D.R ∪ tsupport D.Z := by
    intro y hy
    by_contra h
    simp only [mem_union, not_or] at h
    have hR : D.R y = 0 := image_eq_zero_of_notMem_tsupport h.1
    have hZ : D.Z y = 0 := image_eq_zero_of_notMem_tsupport h.2
    have : D.Xκ y = 0 := by simp [ExtData.Xκ, hR, hZ]
    exact hy (le_antisymm ((hD.Y₀_le_Xκ y).trans this.le) (hD.Y₀_nonneg y))
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  exact Measure.integrableOn_of_bounded (M := M) hK.measure_lt_top.ne
    hD.measurable_Y₀.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)

theorem integrable_norm_sq (f : L2C) : Integrable fun y => ‖(f : Plane → ℂ) y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

theorem psi_eq_zero_of_lt (hC : D.Cutoffs Cψ P.ψ P.χ) {y : Plane} {i : Fin N}
    (h : dist y (D.x i) < D.K / 8) : P.ψ y = 0 :=
  hC.ψ_zero i y h.le

/-- The first term of (col) for `W₀`: `‖W₀_i‖² ≤ C ∫_{|y−x_i| ≥ K/8} Y₀ L(ρ|y − x_i|)²`. -/
theorem norm_W₀_sq_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hK : 52 ≤ D.K) (i : Fin N) :
    ‖D.W₀ P i z‖ ^ 2 ≤ (Cu * shiftC (3 / 2)) ^ 2 *
      ∫ y in {y | D.K / 8 ≤ dist y (D.x i)}, D.Y₀ y * Lfun (bandRho z * dist y (D.x i)) ^ 2 := by
  set A := {y : Plane | D.K / 8 ≤ dist y (D.x i)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_id.dist measurable_const)
  set F : Plane → ℝ := fun y => D.Y₀ y * Lfun (bandRho z * dist y (D.x i)) ^ 2
  have hFm : Measurable F := hD.measurable_Y₀.mul
    ((measurable_Lfun.comp (measurable_const.mul (measurable_id.dist measurable_const))).pow_const 2)
  have hLle : ∀ y, Lfun (bandRho z * dist y (D.x i)) ^ 2 ≤ 1 := fun y => by
    have h0 : 0 ≤ bandRho z * dist y (D.x i) :=
      mul_nonneg (le_trans (by norm_num) (bandRho_ge hD.d_le hz)) dist_nonneg
    exact pow_le_one₀ (Lfun_nonneg' _) (Lfun_le_one h0)
  have hFi : Integrable F := by
    refine (integrable_Y₀ hD).mono' hFm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD.Y₀_nonneg y) (sq_nonneg _))]
    calc F y ≤ D.Y₀ y * 1 := mul_le_mul_of_nonneg_left (hLle y) (hD.Y₀_nonneg y)
      _ = D.Y₀ y := mul_one _
  rw [L2_norm_sq_eq_integral, ← integral_const_mul, ← integral_indicator hA]
  refine integral_mono_ae (integrable_norm_sq _) ((hFi.const_mul _).indicator hA) ?_
  filter_upwards [ae_norm_W₀_sq_le hD hC i z, ae_norm_field_le hD hz hK i] with y h1 h2
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    have hu := h2 hy
    have hψ : P.ψ y ^ 2 ≤ 1 := by
      have := abs_psi_le hC y
      nlinarith [abs_nonneg (P.ψ y), sq_abs (P.ψ y)]
    have hu2 : ‖(D.field i z : Plane → ℂ) y‖ ^ 2 ≤
        (Cu * shiftC (3 / 2) * Lfun (bandRho z * dist y (D.x i))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu 2
    calc ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2
        ≤ D.Y₀ y * (P.ψ y ^ 2 * ‖(D.field i z : Plane → ℂ) y‖ ^ 2) := h1
      _ ≤ D.Y₀ y * (1 * (Cu * shiftC (3 / 2) * Lfun (bandRho z * dist y (D.x i))) ^ 2) := by
          gcongr
          · exact hD.Y₀_nonneg y
      _ = (Cu * shiftC (3 / 2)) ^ 2 * F y := by simp only [F]; ring
  · rw [indicator_of_notMem hy]
    have hψ := psi_eq_zero_of_lt hC (not_le.1 hy)
    simpa [hψ] using h1

/-! ### Schur weights -/

/-- The Schur weights `a_{in} = L(ρD_{in}) 1_{D_{in} ≥ K/8 − 3/2}`, `D_{in} = dist(x_i, Q_n)`. -/
def schurW (D : RealFormData N) (z : ℂ) (i : Fin N) (n : Fin 2 → ℤ) : ℝ :=
  {n : Fin 2 → ℤ | D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)}.indicator
    (fun n => Lfun (bandRho z * infDist (D.x i) (unitSquare n))) n

theorem schurW_nonneg (D : RealFormData N) (z : ℂ) (i : Fin N) (n : Fin 2 → ℤ) :
    0 ≤ schurW D z i n :=
  indicator_nonneg (fun _ _ => Lfun_nonneg' _) n

theorem schurW_eq (D : RealFormData N) (z : ℂ) {i : Fin N} {n : Fin 2 → ℤ}
    (h : D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)) :
    schurW D z i n = Lfun (bandRho z * infDist (D.x i) (unitSquare n)) :=
  indicator_of_mem (s := {n : Fin 2 → ℤ | D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)}) h _

theorem schurW_eq_zero (D : RealFormData N) (z : ℂ) {i : Fin N} {n : Fin 2 → ℤ}
    (h : infDist (D.x i) (unitSquare n) < D.K / 8 - 3 / 2) : schurW D z i n = 0 :=
  indicator_of_notMem (s := {n : Fin 2 → ℤ | D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)})
    (not_le.2 h) _

/-- Local bound for `W₀`: `∫_{Q_n} |W₀_i|² ≤ 24 Cu² a_{in}²`. -/
theorem integral_norm_W₀_sq_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hK : 52 ≤ D.K) (i : Fin N) (n : Fin 2 → ℤ) :
    ∫ y in unitSquare n, ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2 ≤
      (Cu * Real.sqrt 24 * schurW D z i n) ^ 2 := by
  have hn := measurableSet_unitSquare n
  by_cases h : D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)
  · rw [schurW_eq D z h]
    set L := Lfun (bandRho z * infDist (D.x i) (unitSquare n))
    have h5 : 5 ≤ infDist (D.x i) (unitSquare n) := by linarith
    have hbound : ∀ᵐ y ∂volume.restrict (unitSquare n),
        ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2 ≤ (Cu * L) ^ 2 * D.Y₀ y := by
      filter_upwards [ae_restrict_of_ae (ae_norm_W₀_sq_le hD hC i z),
        ae_norm_field_le_on hD hz i h5] with y h1 h2
      have hψ : P.ψ y ^ 2 ≤ 1 := by
        have := abs_psi_le hC y
        nlinarith [abs_nonneg (P.ψ y), sq_abs (P.ψ y)]
      have hu2 : ‖(D.field i z : Plane → ℂ) y‖ ^ 2 ≤ (Cu * L) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      calc ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2
          ≤ D.Y₀ y * (P.ψ y ^ 2 * ‖(D.field i z : Plane → ℂ) y‖ ^ 2) := h1
        _ ≤ D.Y₀ y * (1 * (Cu * L) ^ 2) := by
            gcongr
            · exact hD.Y₀_nonneg y
        _ = (Cu * L) ^ 2 * D.Y₀ y := by ring
    calc ∫ y in unitSquare n, ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2
        ≤ ∫ y in unitSquare n, (Cu * L) ^ 2 * D.Y₀ y :=
          integral_mono_ae (integrable_norm_sq _).integrableOn
            ((integrableOn_Y₀ hD n).const_mul _) hbound
      _ = (Cu * L) ^ 2 * ∫ y in unitSquare n, D.Y₀ y := integral_const_mul _ _
      _ ≤ (Cu * L) ^ 2 * 24 := mul_le_mul_of_nonneg_left (integral_Y₀_le hD n) (sq_nonneg _)
      _ = (Cu * Real.sqrt 24 * L) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  · rw [schurW_eq_zero D z (not_le.1 h), mul_zero, sq, mul_zero]
    refine le_of_eq (setIntegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [ae_norm_W₀_sq_le hD hC i z] with y h1 hy
    have hd := dist_le_infDist_add hy (D.x i)
    rw [dist_comm] at hd
    have hψ := psi_eq_zero_of_lt hC (show dist y (D.x i) < D.K / 8 by linarith)
    have : ‖(D.W₀ P i z : Plane → ℂ) y‖ ^ 2 ≤ 0 := by simpa [hψ] using h1
    have h0 : ‖(D.W₀ P i z : Plane → ℂ) y‖ = 0 := by nlinarith [norm_nonneg ((D.W₀ P i z : Plane → ℂ) y)]
    simp [h0]

/-- Column sums: `a_{in} ≤ e^{9/4}√(13/4) L(ρ|c_n − x_i|) 1_{|c_n − x_i| ≥ K/8 − 3/2}` with `c_n` the
center of `Q_n`. -/
theorem schurW_le_sep (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) (i : Fin N)
    (n : Fin 2 → ℤ) :
    schurW D z i n ≤ shiftC (3 / 4) *
      {i : Fin N | D.K / 8 - 3 / 2 ≤ dist (squareCenter n) (D.x i)}.indicator
        (fun i => Lfun (bandRho z * dist (squareCenter n) (D.x i))) i := by
  have hρ1 := bandRho_ge hD.d_le hz
  have hρ3 := bandRho_le hD.d_le hz
  by_cases h : D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)
  · rw [schurW_eq D z h]
    have hle : infDist (D.x i) (unitSquare n) ≤ dist (squareCenter n) (D.x i) := by
      rw [dist_comm]; exact infDist_le_dist_of_mem (squareCenter_mem n)
    rw [indicator_of_mem (s := {i : Fin N | D.K / 8 - 3 / 2 ≤ dist (squareCenter n) (D.x i)})
      (show D.K / 8 - 3 / 2 ≤ dist (squareCenter n) (D.x i) from h.trans hle)]
    have hge : dist (squareCenter n) (D.x i) - 3 / 4 ≤ infDist (D.x i) (unitSquare n) := by
      refine (le_infDist (unitSquare_nonempty n)).2 fun q hq => ?_
      have h1 := dist_squareCenter_le hq
      have h2 := dist_triangle (D.x i) q (squareCenter n)
      rw [dist_comm (squareCenter n)]
      linarith
    exact Lfun_le_of_sub_le (by linarith) hρ3 (by norm_num) infDist_nonneg dist_nonneg hge
  · rw [schurW_eq_zero D z (not_le.1 h)]
    exact mul_nonneg (shiftC_nonneg _) (indicator_nonneg (fun _ _ => Lfun_nonneg' _) _)

/-- The Schur test with the weights `a_{in}`: local bounds `∫_{Q_n} |f_i|² ≤ (C a_{in})²` give
`‖Σ c_i f_i‖² ≤ C² C_S e^{−K/64} Σ |c_i|²`. -/
theorem schurW_bound : ∃ Csch : ℝ, 0 < Csch ∧ ∀ {Cu : ℝ} {N : ℕ} (D : RealFormData N),
    D.Hyp Cu → ∀ z ∈ bandRect D.d, 52 ≤ D.K → ∀ (f : Fin N → L2C) (C : ℝ), 0 ≤ C →
    (∀ i n, ∫ y in unitSquare n, ‖(f i : Plane → ℂ) y‖ ^ 2 ≤ (C * schurW D z i n) ^ 2) →
    ∀ c : Fin N → ℂ,
      ‖∑ i, c i • f i‖ ^ 2 ≤ C ^ 2 * Csch * Real.exp (-(D.K / 64)) * ∑ i, ‖c i‖ ^ 2 := by
  obtain ⟨Cl, hCl, hlat⟩ := lattice_Lfun_le
  obtain ⟨Cs, hCs, hsep⟩ := sep_Lfun_le
  have hsh : 0 < shiftC (3 / 4) := mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by norm_num))
  refine ⟨shiftC (3 / 4) * Cs * Cl * Real.exp (3 / 16), by positivity, ?_⟩
  intro Cu N D hD z hz hK f C hC0 hf c
  set R₀ := D.K / 8 - 3 / 2 with hR₀def
  have hR₀ : 0 ≤ R₀ := by linarith
  have hρ1 := bandRho_ge hD.d_le hz
  have hsep' : Pairwise fun i j => 1 / 2 ≤ dist (D.x i) (D.x j) := fun i j hij =>
    le_trans (by linarith [hD.K_ge]) (hD.sep hij)
  set a : Fin N → (Fin 2 → ℤ) → ℝ := fun i n => C * schurW D z i n with ha_def
  have ha : ∀ i n, 0 ≤ a i n := fun i n => mul_nonneg hC0 (schurW_nonneg D z i n)
  have hrow : ∀ i, Summable (a i) ∧ ∑' n, a i n ≤ C * (Cl * Real.exp (-(R₀ / 16))) := fun i => by
    obtain ⟨hs, ht⟩ := hlat (D.x i) (bandRho z) R₀ hρ1 hR₀
    refine ⟨hs.mul_left C, ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ht hC0
  have hcol : ∀ n, ∑ i, a i n ≤ C * (shiftC (3 / 4) * (Cs * Real.exp (-(R₀ / 16)))) :=
    fun n => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      calc ∑ i, schurW D z i n
          ≤ ∑ i, shiftC (3 / 4) *
              {i : Fin N | R₀ ≤ dist (squareCenter n) (D.x i)}.indicator
                (fun i => Lfun (bandRho z * dist (squareCenter n) (D.x i))) i :=
            Finset.sum_le_sum fun i _ => schurW_le_sep hD hz i n
        _ = shiftC (3 / 4) * ∑ i, {i : Fin N | R₀ ≤ dist (squareCenter n) (D.x i)}.indicator
                (fun i => Lfun (bandRho z * dist (squareCenter n) (D.x i))) i :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ shiftC (3 / 4) * (Cs * Real.exp (-(R₀ / 16))) :=
            mul_le_mul_of_nonneg_left (hsep N D.x hsep' (squareCenter n) (bandRho z) R₀ hρ1 hR₀)
              hsh.le
  have key := norm_sum_sq_le_of_unitSquare f a ha (fun i n => hf i n) (by positivity) hcol
    (fun i => (hrow i).1) (fun i => (hrow i).2) c
  refine key.trans (le_of_eq ?_)
  have he : Real.exp (-(R₀ / 16)) * Real.exp (-(R₀ / 16)) =
      Real.exp (3 / 16) * Real.exp (-(D.K / 64)) := by
    rw [← Real.exp_add, ← Real.exp_add, hR₀def]; ring_nf
  calc C * (shiftC (3 / 4) * (Cs * Real.exp (-(R₀ / 16)))) * (C * (Cl * Real.exp (-(R₀ / 16)))) *
        ∑ i, ‖c i‖ ^ 2
      = C ^ 2 * (shiftC (3 / 4) * Cs * Cl) *
          (Real.exp (-(R₀ / 16)) * Real.exp (-(R₀ / 16))) * ∑ i, ‖c i‖ ^ 2 := by ring
    _ = _ := by rw [he]; ring

/-! ### The decomposition `B/√(2π) = T₁ − Op U W₀` -/

/-- The local part `T₁ = χh − 2∇χ·∇w − (Δχ)w` of `B/√(2π)`, with `∇w = ∇G h`. -/
def locPart (D : RealFormData N) (P : ElimChoice) (i : Fin N) (z : ℂ) : L2C :=
  mulL2C (fun y => (P.χ y : ℂ)) (D.srcCol P i z) -
    (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.χ k y : ℂ))
      (freeGradC k (Complex.exp (2 * z)) (D.srcCol P i z)) -
    mulL2C (fun y => (laplR P.χ y : ℂ)) (D.col P i z)

/-- `Op = 2Σ_k ∂_kχ ∂_kG√Y₀ + (Δχ)G√Y₀`. -/
def opPart (D : RealFormData N) (P : ElimChoice) (z : ℂ) : L2C →L[ℂ] L2C :=
  (2 : ℂ) • ∑ k : Fin 2, mulL2C (fun y => (partialR P.χ k y : ℂ)) ∘L
      freeGradC k (Complex.exp (2 * z)) ∘L sqrtMulC D.Y₀ +
    mulL2C (fun y => (laplR P.χ y : ℂ)) ∘L freeResC (Complex.exp (2 * z)) ∘L sqrtMulC D.Y₀

/-- `G_{A₀}h = w + G√Y₀ U W₀`. -/
theorem GA₀_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (i : Fin N) :
    D.GA₀ z (D.srcCol P i z) = D.col P i z + freeResC (Complex.exp (2 * z))
      (sqrtMulC D.Y₀ (Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * z))) (D.W₀ P i z))) := by
  unfold RealFormData.GA₀ potResC
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [RealFormData.freeResC_srcCol hD hC hz i]
  rfl

/-- `Y₀G_{A₀}h = √Y₀ U W₀`. -/
theorem Y₀_GA₀_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (i : Fin N) :
    mulL2C (fun y => (D.Y₀ y : ℂ)) (D.GA₀ z (D.srcCol P i z)) =
      sqrtMulC D.Y₀ (Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * z))) (D.W₀ P i z)) := by
  rw [← sqrtMulC_comp_sqrtMulC hD.measurable_Y₀ hD.Y₀_nonneg hD.bddAbove_Y₀,
    ContinuousLinearMap.comp_apply]
  congr 1
  have h := congrArg (fun T : L2C →L[ℂ] L2C => T (D.srcCol P i z)) (sqrtMulC_comp_potResC D.Y₀ hU)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [RealFormData.GA₀, h, RealFormData.freeResC_srcCol hD hC hz i]
  rfl

theorem Bcol_eq_locPart (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (i : Fin N) :
    D.Bcol P i z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • (locPart D P i z - opPart D P z
      (Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * z))) (D.W₀ P i z))) := by
  rw [RealFormData.Bcol_eq hD hC hz hU i, Y₀_GA₀_srcCol hD hC hz hU i, GA₀_srcCol hD hC hz i]
  congr 1
  unfold locPart opPart
  simp only [map_add, add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_add_distrib, smul_add]
  abel

/-- `‖Op‖ ≤ 6Cψ M` if `‖G√Y₀‖, ‖∂_kG√Y₀‖ ≤ M`. -/
theorem norm_opPart_le (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ} {M : ℝ}
    (hG : ‖freeResC (Complex.exp (2 * z)) ∘L sqrtMulC D.Y₀‖ ≤ M)
    (hGk : ∀ k : Fin 2, ‖freeGradC k (Complex.exp (2 * z)) ∘L sqrtMulC D.Y₀‖ ≤ M) :
    ‖opPart D P z‖ ≤ 6 * Cψ * M := by
  have hCψ := Cψ_nonneg hC
  have hM : 0 ≤ M := (norm_nonneg _).trans hG
  have hd : ∀ k : Fin 2, ‖mulL2C (fun y => (partialR P.χ k y : ℂ))‖ ≤ Cψ := fun k =>
    norm_mulL2C_le (measurable_ofReal_of_continuous (continuous_partialR' hC.χ_smooth k))
      fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_partialR_chi_le hC k y
  have hl : ‖mulL2C (fun y => (laplR P.χ y : ℂ))‖ ≤ 2 * Cψ :=
    norm_mulL2C_le (measurable_ofReal_of_continuous (continuous_laplR hC.χ_smooth))
      fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_laplR_chi_le hC y
  have hk : ∀ k : Fin 2, ‖mulL2C (fun y => (partialR P.χ k y : ℂ)) ∘L
      freeGradC k (Complex.exp (2 * z)) ∘L sqrtMulC D.Y₀‖ ≤ Cψ * M := fun k =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hd k) (hGk k) (norm_nonneg _) hCψ)
  have h2 : ‖mulL2C (fun y => (laplR P.χ y : ℂ)) ∘L freeResC (Complex.exp (2 * z)) ∘L
      sqrtMulC D.Y₀‖ ≤ 2 * Cψ * M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hl hG (norm_nonneg _) (by linarith))
  unfold opPart
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Fin.sum_univ_two]
  have h01 := norm_add_le (mulL2C (fun y => (partialR P.χ 0 y : ℂ)) ∘L
      freeGradC 0 (Complex.exp (2 * z)) ∘L sqrtMulC D.Y₀)
    (mulL2C (fun y => (partialR P.χ 1 y : ℂ)) ∘L freeGradC 1 (Complex.exp (2 * z)) ∘L
      sqrtMulC D.Y₀)
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  nlinarith [hk 0, hk 1]

/-! ### The local part pointwise -/

theorem coeFn_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) {i : Fin N} (hi : i ∉ D.exc P) :
    (D.srcCol P i z : Plane → ℂ) =ᵐ[volume] fun y => (D.α : ℂ)⁻¹ *
      ((P.ψ y : ℂ) * (D.src i z : Plane → ℂ) y -
        2 * ((partialR P.ψ 0 y : ℂ) * (freeGradC 0 (Complex.exp (2 * z)) (D.src i z) :
              Plane → ℂ) y +
          (partialR P.ψ 1 y : ℂ) * (freeGradC 1 (Complex.exp (2 * z)) (D.src i z) :
              Plane → ℂ) y) -
        (laplR P.ψ y : ℂ) * (D.field i z : Plane → ℂ) y) := by
  rw [RealFormData.srcCol_eq hD hC hz i]
  simp only [hi, ↓reduceIte, Fin.sum_univ_two]
  set s := Complex.exp (2 * z)
  filter_upwards [Lp.coeFn_smul ((D.α : ℂ)⁻¹) (mulL2C (fun y => (P.ψ y : ℂ)) (D.src i z) -
      (2 : ℂ) • (mulL2C (fun y => (partialR P.ψ 0 y : ℂ)) (freeGradC 0 s (D.src i z)) +
        mulL2C (fun y => (partialR P.ψ 1 y : ℂ)) (freeGradC 1 s (D.src i z))) -
      mulL2C (fun y => (laplR P.ψ y : ℂ)) (D.field i z)),
    Lp.coeFn_sub (mulL2C (fun y => (P.ψ y : ℂ)) (D.src i z) -
      (2 : ℂ) • (mulL2C (fun y => (partialR P.ψ 0 y : ℂ)) (freeGradC 0 s (D.src i z)) +
        mulL2C (fun y => (partialR P.ψ 1 y : ℂ)) (freeGradC 1 s (D.src i z))))
      (mulL2C (fun y => (laplR P.ψ y : ℂ)) (D.field i z)),
    Lp.coeFn_sub (mulL2C (fun y => (P.ψ y : ℂ)) (D.src i z))
      ((2 : ℂ) • (mulL2C (fun y => (partialR P.ψ 0 y : ℂ)) (freeGradC 0 s (D.src i z)) +
        mulL2C (fun y => (partialR P.ψ 1 y : ℂ)) (freeGradC 1 s (D.src i z)))),
    Lp.coeFn_smul (2 : ℂ) (mulL2C (fun y => (partialR P.ψ 0 y : ℂ)) (freeGradC 0 s (D.src i z)) +
        mulL2C (fun y => (partialR P.ψ 1 y : ℂ)) (freeGradC 1 s (D.src i z))),
    Lp.coeFn_add (mulL2C (fun y => (partialR P.ψ 0 y : ℂ)) (freeGradC 0 s (D.src i z)))
      (mulL2C (fun y => (partialR P.ψ 1 y : ℂ)) (freeGradC 1 s (D.src i z))),
    coeFn_mulL2C_ofReal hC.ψ_smooth.continuous (abs_psi_le hC) (D.src i z),
    coeFn_mulL2C_ofReal (continuous_partialR' hC.ψ_smooth 0) (abs_partialR_psi_le hC 0)
      (freeGradC 0 s (D.src i z)),
    coeFn_mulL2C_ofReal (continuous_partialR' hC.ψ_smooth 1) (abs_partialR_psi_le hC 1)
      (freeGradC 1 s (D.src i z)),
    coeFn_mulL2C_ofReal (continuous_laplR hC.ψ_smooth) (abs_laplR_psi_le hC) (D.field i z)]
    with y h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, Pi.smul_apply,
    smul_eq_mul, h5, Pi.add_apply, h6, h7, h8, h9]

theorem coeFn_freeGradC_srcCol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) {i : Fin N} (hi : i ∉ D.exc P) (k : Fin 2) :
    (freeGradC k (Complex.exp (2 * z)) (D.srcCol P i z) : Plane → ℂ) =ᵐ[volume]
      fun y => (D.α : ℂ)⁻¹ *
        ((P.ψ y : ℂ) * (freeGradC k (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y +
          (partialR P.ψ k y : ℂ) * (D.field i z : Plane → ℂ) y) := by
  rw [RealFormData.freeGradC_srcCol hD hC hz k i]
  simp only [hi, ↓reduceIte]
  set s := Complex.exp (2 * z)
  filter_upwards [Lp.coeFn_smul ((D.α : ℂ)⁻¹)
      (mulL2C (fun y => (P.ψ y : ℂ)) (freeGradC k s (D.src i z)) +
        mulL2C (fun y => (partialR P.ψ k y : ℂ)) (D.field i z)),
    Lp.coeFn_add (mulL2C (fun y => (P.ψ y : ℂ)) (freeGradC k s (D.src i z)))
      (mulL2C (fun y => (partialR P.ψ k y : ℂ)) (D.field i z)),
    coeFn_mulL2C_ofReal hC.ψ_smooth.continuous (abs_psi_le hC) (freeGradC k s (D.src i z)),
    coeFn_mulL2C_ofReal (continuous_partialR' hC.ψ_smooth k) (abs_partialR_psi_le hC k)
      (D.field i z)] with y h1 h2 h3 h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4]

theorem coeFn_locPart (hC : D.Cutoffs Cψ P.ψ P.χ) (i : Fin N) (z : ℂ) :
    (locPart D P i z : Plane → ℂ) =ᵐ[volume] fun y =>
      (P.χ y : ℂ) * (D.srcCol P i z : Plane → ℂ) y -
        2 * ((partialR P.χ 0 y : ℂ) *
              (freeGradC 0 (Complex.exp (2 * z)) (D.srcCol P i z) : Plane → ℂ) y +
          (partialR P.χ 1 y : ℂ) *
              (freeGradC 1 (Complex.exp (2 * z)) (D.srcCol P i z) : Plane → ℂ) y) -
        (laplR P.χ y : ℂ) * (D.col P i z : Plane → ℂ) y := by
  unfold locPart
  simp only [Fin.sum_univ_two]
  set s := Complex.exp (2 * z)
  set h := D.srcCol P i z
  filter_upwards [Lp.coeFn_sub (mulL2C (fun y => (P.χ y : ℂ)) h -
      (2 : ℂ) • (mulL2C (fun y => (partialR P.χ 0 y : ℂ)) (freeGradC 0 s h) +
        mulL2C (fun y => (partialR P.χ 1 y : ℂ)) (freeGradC 1 s h)))
      (mulL2C (fun y => (laplR P.χ y : ℂ)) (D.col P i z)),
    Lp.coeFn_sub (mulL2C (fun y => (P.χ y : ℂ)) h)
      ((2 : ℂ) • (mulL2C (fun y => (partialR P.χ 0 y : ℂ)) (freeGradC 0 s h) +
        mulL2C (fun y => (partialR P.χ 1 y : ℂ)) (freeGradC 1 s h))),
    Lp.coeFn_smul (2 : ℂ) (mulL2C (fun y => (partialR P.χ 0 y : ℂ)) (freeGradC 0 s h) +
        mulL2C (fun y => (partialR P.χ 1 y : ℂ)) (freeGradC 1 s h)),
    Lp.coeFn_add (mulL2C (fun y => (partialR P.χ 0 y : ℂ)) (freeGradC 0 s h))
      (mulL2C (fun y => (partialR P.χ 1 y : ℂ)) (freeGradC 1 s h)),
    coeFn_mulL2C_ofReal hC.χ_smooth.continuous (abs_chi_le hC) h,
    coeFn_mulL2C_ofReal (continuous_partialR' hC.χ_smooth 0) (abs_partialR_chi_le hC 0)
      (freeGradC 0 s h),
    coeFn_mulL2C_ofReal (continuous_partialR' hC.χ_smooth 1) (abs_partialR_chi_le hC 1)
      (freeGradC 1 s h),
    coeFn_mulL2C_ofReal (continuous_laplR hC.χ_smooth) (abs_laplR_chi_le hC) (D.col P i z)]
    with y h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.add_apply, h5,
    h6, h7, h8]

theorem norm_ofReal_mul_le {a M : ℝ} (ha : |a| ≤ M) (w : ℂ) : ‖(a : ℂ) * w‖ ≤ M * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem norm_comb_le {a b₀ b₁ c Cψ : ℝ} (ha : |a| ≤ 1) (hb₀ : |b₀| ≤ Cψ) (hb₁ : |b₁| ≤ Cψ)
    (hc : |c| ≤ 2 * Cψ) (h g₀ g₁ w : ℂ) :
    ‖(a : ℂ) * h - 2 * ((b₀ : ℂ) * g₀ + (b₁ : ℂ) * g₁) - (c : ℂ) * w‖ ≤
      ‖h‖ + 2 * Cψ * (‖g₀‖ + ‖g₁‖) + 2 * Cψ * ‖w‖ := by
  have e1 := norm_ofReal_mul_le ha h
  have e2 := norm_ofReal_mul_le hb₀ g₀
  have e3 := norm_ofReal_mul_le hb₁ g₁
  have e4 := norm_ofReal_mul_le hc w
  have e5 : ‖(2 : ℂ) * ((b₀ : ℂ) * g₀ + (b₁ : ℂ) * g₁)‖ ≤ 2 * (Cψ * ‖g₀‖ + Cψ * ‖g₁‖) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e2 e3)) (by norm_num)
  calc _ ≤ ‖(a : ℂ) * h - 2 * ((b₀ : ℂ) * g₀ + (b₁ : ℂ) * g₁)‖ + ‖(c : ℂ) * w‖ := norm_sub_le _ _
    _ ≤ ‖(a : ℂ) * h‖ + ‖(2 : ℂ) * ((b₀ : ℂ) * g₀ + (b₁ : ℂ) * g₁)‖ + ‖(c : ℂ) * w‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

theorem norm_inv_ofReal_mul_le {α : ℝ} (hα : 1 ≤ α) (w : ℂ) : ‖(α : ℂ)⁻¹ * w‖ ≤ ‖w‖ := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hα)

/-- The pointwise bound `|T₁| ≤ |s| + 4Cψ|∇u| + (4Cψ + 4Cψ²)|u|`. -/
theorem norm_locPart_pt_le {α χ χ₀ χ₁ Lχ ψ ψ₀ ψ₁ Lψ Cψ : ℝ} (hα : 1 ≤ α) (hχ : |χ| ≤ 1)
    (hχ₀ : |χ₀| ≤ Cψ) (hχ₁ : |χ₁| ≤ Cψ) (hLχ : |Lχ| ≤ 2 * Cψ) (hψ : |ψ| ≤ 1) (hψ₀ : |ψ₀| ≤ Cψ)
    (hψ₁ : |ψ₁| ≤ Cψ) (hLψ : |Lψ| ≤ 2 * Cψ) (S d₀ d₁ U : ℂ) :
    ‖(χ : ℂ) * ((α : ℂ)⁻¹ * ((ψ : ℂ) * S - 2 * ((ψ₀ : ℂ) * d₀ + (ψ₁ : ℂ) * d₁) -
          (Lψ : ℂ) * U)) -
        2 * ((χ₀ : ℂ) * ((α : ℂ)⁻¹ * ((ψ : ℂ) * d₀ + (ψ₀ : ℂ) * U)) +
          (χ₁ : ℂ) * ((α : ℂ)⁻¹ * ((ψ : ℂ) * d₁ + (ψ₁ : ℂ) * U))) -
        (Lχ : ℂ) * ((α : ℂ)⁻¹ * ((ψ : ℂ) * U))‖ ≤
      ‖S‖ + 4 * Cψ * (‖d₀‖ + ‖d₁‖) + (4 * Cψ + 4 * Cψ ^ 2) * ‖U‖ := by
  have hCψ : 0 ≤ Cψ := (abs_nonneg _).trans hχ₀
  have hT := norm_comb_le hχ hχ₀ hχ₁ hLχ
    ((α : ℂ)⁻¹ * ((ψ : ℂ) * S - 2 * ((ψ₀ : ℂ) * d₀ + (ψ₁ : ℂ) * d₁) - (Lψ : ℂ) * U))
    ((α : ℂ)⁻¹ * ((ψ : ℂ) * d₀ + (ψ₀ : ℂ) * U)) ((α : ℂ)⁻¹ * ((ψ : ℂ) * d₁ + (ψ₁ : ℂ) * U))
    ((α : ℂ)⁻¹ * ((ψ : ℂ) * U))
  have hh := (norm_inv_ofReal_mul_le hα _).trans (norm_comb_le hψ hψ₀ hψ₁ hLψ S d₀ d₁ U)
  have hg : ∀ (ψk : ℝ), |ψk| ≤ Cψ → ∀ d : ℂ,
      ‖(α : ℂ)⁻¹ * ((ψ : ℂ) * d + (ψk : ℂ) * U)‖ ≤ ‖d‖ + Cψ * ‖U‖ := fun ψk hk d =>
    (norm_inv_ofReal_mul_le hα _).trans ((norm_add_le _ _).trans
      (add_le_add ((norm_ofReal_mul_le hψ d).trans (by rw [one_mul]))
        (norm_ofReal_mul_le hk U)))
  have hw : ‖(α : ℂ)⁻¹ * ((ψ : ℂ) * U)‖ ≤ ‖U‖ :=
    (norm_inv_ofReal_mul_le hα _).trans ((norm_ofReal_mul_le hψ U).trans (by rw [one_mul]))
  have h0 := hg ψ₀ hψ₀ d₀
  have h1 := hg ψ₁ hψ₁ d₁
  have := mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity : (0 : ℝ) ≤ 2 * Cψ)
  have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 * Cψ)
  nlinarith

theorem psi_eventuallyEq_zero (hC : D.Cutoffs Cψ P.ψ P.χ) {y : Plane} {j : Fin N}
    (h : dist y (D.x j) < D.K / 8) : P.ψ =ᶠ[𝓝 y] 0 :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball.2 h)) fun y' hy' =>
    hC.ψ_zero j y' (mem_ball.1 hy').le

theorem chi_eventuallyEq_zero (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {y : Plane}
    (h : ∀ m ∈ D.bad, 2 < infDist y (unitSquare m)) : P.χ =ᶠ[𝓝 y] 0 := by
  have hopen : IsOpen {y' : Plane | ∀ m ∈ D.bad, 2 < infDist y' (unitSquare m)} := by
    have e : {y' : Plane | ∀ m ∈ D.bad, 2 < infDist y' (unitSquare m)} =
        ⋂ m ∈ D.bad, {y' : Plane | 2 < infDist y' (unitSquare m)} := by
      ext; simp
    rw [e]
    exact hD.bad_finite.isOpen_biInter fun m _ =>
      isOpen_lt continuous_const (continuous_infDist_pt _)
  exact Filter.eventually_of_mem (hopen.mem_nhds h) fun y' hy' =>
    hC.χ_zero y' fun m hm => (hy' m hm).le

/-- A bad square within two of a point at distance `≥ K/8` from all centers is far. -/
theorem mem_farBad (hK : 56 ≤ D.K) {y : Plane} (hy : ∀ j, D.K / 8 ≤ dist y (D.x j))
    {m : Fin 2 → ℤ} (hm : m ∈ D.bad) (hmy : infDist y (unitSquare m) ≤ 2) : m ∈ D.farBad := by
  refine ⟨hm, fun j => (le_infDist (unitSquare_nonempty m)).2 fun q hq => ?_⟩
  have h1 := dist_le_infDist_add hq y
  have h2 := dist_triangle_right (D.x j) y q
  have h3 := hy j
  rw [dist_comm] at h3
  linarith

theorem locPart_exc (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) {i : Fin N} (hi : i ∈ D.exc P) : locPart D P i z = 0 := by
  have h1 : D.srcCol P i z = 0 := by
    rw [RealFormData.srcCol_eq hD hC hz i]; simp [hi]
  have h2 : D.col P i z = 0 := by
    unfold RealFormData.col; simp [hi]
  unfold locPart
  simp [h1, h2]

/-- The local part: the pointwise bound (with `src_small` on its support) and its support, at
distance `≥ K/8` from the centers and within two of a bad square. -/
theorem ae_locPart (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hK : 56 ≤ D.K) (i : Fin N) :
    ∀ᵐ y, ‖(locPart D P i z : Plane → ℂ) y‖ ≤
        {y : Plane | D.K / 8 ≤ dist y (D.x i)}.indicator (fun y =>
          Cu * Lfun (bandRho z * dist y (D.x i)) +
          4 * Cψ * (‖(freeGradC 0 (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y‖ +
            ‖(freeGradC 1 (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y‖) +
          (4 * Cψ + 4 * Cψ ^ 2) * ‖(D.field i z : Plane → ℂ) y‖) y ∧
      ((locPart D P i z : Plane → ℂ) y ≠ 0 →
        (∀ j, D.K / 8 ≤ dist y (D.x j)) ∧ ∃ m ∈ D.bad, infDist y (unitSquare m) ≤ 2) := by
  have hCψ := Cψ_nonneg hC
  have hnn : ∀ y, 0 ≤ {y : Plane | D.K / 8 ≤ dist y (D.x i)}.indicator (fun y =>
      Cu * Lfun (bandRho z * dist y (D.x i)) +
      4 * Cψ * (‖(freeGradC 0 (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y‖ +
        ‖(freeGradC 1 (Complex.exp (2 * z)) (D.src i z) : Plane → ℂ) y‖) +
      (4 * Cψ + 4 * Cψ ^ 2) * ‖(D.field i z : Plane → ℂ) y‖) y := fun y =>
    indicator_nonneg (fun y _ => by
      have := hD.Cu_pos
      have := Lfun_nonneg' (bandRho z * dist y (D.x i))
      positivity) y
  by_cases hi : i ∈ D.exc P
  · rw [locPart_exc hD hC hz hi]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy
    rw [hy]
    exact ⟨by simpa using hnn y, fun h => absurd rfl h⟩
  filter_upwards [coeFn_locPart hC i z, coeFn_srcCol hD hC hz hi,
    coeFn_freeGradC_srcCol hD hC hz hi 0, coeFn_freeGradC_srcCol hD hC hz hi 1,
    coeFn_col hC hi z, hD.src_small i z hz] with y hT hh hg0 hg1 hw hsrc
  rw [hT, hh, hg0, hg1, hw]
  by_cases hψ : ∃ j, dist y (D.x j) < D.K / 8
  · obtain ⟨j, hj⟩ := hψ
    have e := psi_eventuallyEq_zero hC hj
    have v0 : P.ψ y = 0 := e.eq_of_nhds
    have v1 : ∀ k, partialR P.ψ k y = 0 := partialR_eq_zero_of_eventuallyEq e
    have v2 : laplR P.ψ y = 0 := laplR_eq_zero_of_eventuallyEq e
    simp only [v0, v1, v2, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, mul_zero,
      norm_zero]
    exact ⟨hnn y, fun h => absurd rfl h⟩
  push Not at hψ
  by_cases hχ : ∀ m ∈ D.bad, 2 < infDist y (unitSquare m)
  · have e := chi_eventuallyEq_zero hD hC hχ
    have v0 : P.χ y = 0 := e.eq_of_nhds
    have v1 : ∀ k, partialR P.χ k y = 0 := partialR_eq_zero_of_eventuallyEq e
    have v2 : laplR P.χ y = 0 := laplR_eq_zero_of_eventuallyEq e
    simp only [v0, v1, v2, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, mul_zero,
      norm_zero]
    exact ⟨hnn y, fun h => absurd rfl h⟩
  push Not at hχ
  obtain ⟨m, hm, hmy⟩ := hχ
  have hS := hsrc hψ ⟨m, mem_farBad (by linarith) hψ hm hmy, by linarith⟩
  refine ⟨?_, fun _ => ⟨hψ, m, hm, hmy⟩⟩
  rw [indicator_of_mem (s := {y : Plane | D.K / 8 ≤ dist y (D.x i)}) (hψ i)]
  refine (norm_locPart_pt_le hD.α_ge (abs_chi_le hC y) (abs_partialR_chi_le hC 0 y)
    (abs_partialR_chi_le hC 1 y) (abs_laplR_chi_le hC y) (abs_psi_le hC y)
    (abs_partialR_psi_le hC 0 y) (abs_partialR_psi_le hC 1 y) (abs_laplR_psi_le hC y) _ _ _ _).trans
    ?_
  linarith

/-! ### Local bounds for the local part -/

/-- The constant of the local bounds of `T₁`. -/
def Cloc (Cu Cψ : ℝ) : ℝ := Cu * Real.sqrt (3 * (1 + 32 * Cψ ^ 2 + (4 * Cψ + 4 * Cψ ^ 2) ^ 2))

theorem Cloc_nonneg (hCu : 0 ≤ Cu) : 0 ≤ Cloc Cu Cψ := mul_nonneg hCu (Real.sqrt_nonneg _)

theorem volume_real_unitSquare (n : Fin 2 → ℤ) : volume.real (unitSquare n) = 1 := by
  simp [measureReal_def, volume_unitSquare]

theorem integral_norm_sq_le_of_ae_le {f : L2C} {n : Fin 2 → ℤ} {M : ℝ}
    (h : ∀ᵐ y ∂volume.restrict (unitSquare n), ‖(f : Plane → ℂ) y‖ ≤ M) :
    ∫ y in unitSquare n, ‖(f : Plane → ℂ) y‖ ^ 2 ≤ M ^ 2 := by
  have hfin : volume (unitSquare n) ≠ ⊤ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  calc ∫ y in unitSquare n, ‖(f : Plane → ℂ) y‖ ^ 2 ≤ ∫ _ in unitSquare n, M ^ 2 :=
        integral_mono_ae (integrable_norm_sq f).integrableOn (integrableOn_const hfin)
          (h.mono fun y hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)
    _ = M ^ 2 := by rw [setIntegral_const, volume_real_unitSquare, one_smul]

/-- Local bound for `T₁`: `∫_{Q_n} |T₁|² ≤ (C a_{in})²`. -/
theorem integral_norm_locPart_sq_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hK : 56 ≤ D.K) (i : Fin N) (n : Fin 2 → ℤ) :
    ∫ y in unitSquare n, ‖(locPart D P i z : Plane → ℂ) y‖ ^ 2 ≤
      (Cloc Cu Cψ * schurW D z i n) ^ 2 := by
  have hn := measurableSet_unitSquare n
  have hfin : volume (unitSquare n) ≠ ⊤ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  have hCψ := Cψ_nonneg hC
  have hρ1 := bandRho_ge hD.d_le hz
  set s := Complex.exp (2 * z)
  set c₂ := 4 * Cψ + 4 * Cψ ^ 2
  by_cases h : D.K / 8 - 3 / 2 ≤ infDist (D.x i) (unitSquare n)
  · rw [schurW_eq D z h]
    set L := Lfun (bandRho z * infDist (D.x i) (unitSquare n))
    have h5 : 5 ≤ infDist (D.x i) (unitSquare n) := by linarith
    obtain ⟨hdu_u, hdu⟩ := hD.decay i z hz n h5
    simp only [Fin.sum_univ_two] at hdu
    set du0 := (freeGradC 0 s (D.src i z) : Plane → ℂ)
    set du1 := (freeGradC 1 s (D.src i z) : Plane → ℂ)
    set u := (D.field i z : Plane → ℂ)
    set F : Plane → ℝ := fun y =>
      3 * (Cu * L) ^ 2 + 96 * Cψ ^ 2 * (‖du0 y‖ ^ 2 + ‖du1 y‖ ^ 2) + 3 * c₂ ^ 2 * ‖u y‖ ^ 2
    have hdu0 := (integrable_norm_sq (freeGradC 0 s (D.src i z))).integrableOn (s := unitSquare n)
    have hdu1 := (integrable_norm_sq (freeGradC 1 s (D.src i z))).integrableOn (s := unitSquare n)
    have hu := (integrable_norm_sq (D.field i z)).integrableOn (s := unitSquare n)
    have i1 : IntegrableOn (fun _ : Plane => 3 * (Cu * L) ^ 2) (unitSquare n) :=
      integrableOn_const hfin
    have i2 : IntegrableOn (fun y => 96 * Cψ ^ 2 * (‖du0 y‖ ^ 2 + ‖du1 y‖ ^ 2)) (unitSquare n) :=
      (hdu0.add hdu1).const_mul _
    have i3 : IntegrableOn (fun y => 3 * c₂ ^ 2 * ‖u y‖ ^ 2) (unitSquare n) := hu.const_mul _
    have i12 : IntegrableOn (fun y => 3 * (Cu * L) ^ 2 + 96 * Cψ ^ 2 * (‖du0 y‖ ^ 2 + ‖du1 y‖ ^ 2))
        (unitSquare n) := i1.add i2
    have hFi : IntegrableOn F (unitSquare n) := i12.add i3
    have hpt : ∀ᵐ y ∂volume.restrict (unitSquare n),
        ‖(locPart D P i z : Plane → ℂ) y‖ ^ 2 ≤ F y := by
      filter_upwards [ae_restrict_of_ae (ae_locPart hD hC hz hK i),
        ae_restrict_mem hn] with y hy hyn
      have hb := hy.1
      by_cases hyi : D.K / 8 ≤ dist y (D.x i)
      · rw [indicator_of_mem (s := {y : Plane | D.K / 8 ≤ dist y (D.x i)}) hyi] at hb
        have hL : Lfun (bandRho z * dist y (D.x i)) ≤ L := by
          refine Lfun_le_Lfun (mul_nonneg (by linarith) infDist_nonneg)
            (mul_le_mul_of_nonneg_left ?_ (by linarith))
          rw [dist_comm]; exact infDist_le_dist_of_mem hyn
        have hb' : ‖(locPart D P i z : Plane → ℂ) y‖ ≤
            Cu * L + 4 * Cψ * (‖du0 y‖ + ‖du1 y‖) + c₂ * ‖u y‖ := by
          have := mul_le_mul_of_nonneg_left hL hD.Cu_pos.le
          linarith
        have h0 := norm_nonneg ((locPart D P i z : Plane → ℂ) y)
        have hsq := pow_le_pow_left₀ h0 hb' 2
        refine hsq.trans ?_
        simp only [F]
        nlinarith [sq_nonneg (Cu * L - 4 * Cψ * (‖du0 y‖ + ‖du1 y‖)),
          sq_nonneg (Cu * L - c₂ * ‖u y‖), sq_nonneg (4 * Cψ * (‖du0 y‖ + ‖du1 y‖) - c₂ * ‖u y‖),
          sq_nonneg (‖du0 y‖ - ‖du1 y‖), sq_nonneg Cψ]
      · rw [indicator_of_notMem (s := {y : Plane | D.K / 8 ≤ dist y (D.x i)}) hyi] at hb
        have : ‖(locPart D P i z : Plane → ℂ) y‖ = 0 :=
          le_antisymm hb (norm_nonneg _)
        rw [this]
        have hF0 : 0 ≤ F y := by simp only [F]; positivity
        calc (0 : ℝ) ^ 2 = 0 := by norm_num
          _ ≤ F y := hF0
    have hu2 : ∫ y in unitSquare n, ‖u y‖ ^ 2 ≤ (Cu * L) ^ 2 :=
      integral_norm_sq_le_of_ae_le ((ae_restrict_iff' hn).2 hdu_u)
    calc ∫ y in unitSquare n, ‖(locPart D P i z : Plane → ℂ) y‖ ^ 2
        ≤ ∫ y in unitSquare n, F y :=
          integral_mono_ae (integrable_norm_sq _).integrableOn hFi hpt
      _ = 3 * (Cu * L) ^ 2 + 96 * Cψ ^ 2 * (∫ y in unitSquare n, (‖du0 y‖ ^ 2 + ‖du1 y‖ ^ 2)) +
            3 * c₂ ^ 2 * ∫ y in unitSquare n, ‖u y‖ ^ 2 := by
          simp only [F]
          rw [integral_add i12 i3, integral_add i1 i2]
          simp only [integral_const_mul, setIntegral_const, volume_real_unitSquare, one_smul]
      _ ≤ 3 * (Cu * L) ^ 2 + 96 * Cψ ^ 2 * (Cu * L) ^ 2 + 3 * c₂ ^ 2 * (Cu * L) ^ 2 :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdu (by positivity)))
            (mul_le_mul_of_nonneg_left hu2 (by positivity))
      _ = (Cloc Cu Cψ * L) ^ 2 := by
          unfold Cloc
          simp only [mul_pow]
          rw [Real.sq_sqrt (by positivity)]
          ring
  · rw [schurW_eq_zero D z (not_le.1 h), mul_zero, sq, mul_zero]
    refine le_of_eq (setIntegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [ae_locPart hD hC hz hK i] with y hy hyn
    have hd := dist_le_infDist_add hyn (D.x i)
    rw [dist_comm] at hd
    have hyi : ¬ D.K / 8 ≤ dist y (D.x i) := by linarith
    have hb := hy.1
    rw [indicator_of_notMem (s := {y : Plane | D.K / 8 ≤ dist y (D.x i)}) hyi] at hb
    have : ‖(locPart D P i z : Plane → ℂ) y‖ = 0 := le_antisymm hb (norm_nonneg _)
    simp [this]

/-! ### The local part: one column -/

theorem schurW_le (D : RealFormData N) (z : ℂ) (i : Fin N) (n : Fin 2 → ℤ) :
    schurW D z i n ≤ Lfun (bandRho z * infDist (D.x i) (unitSquare n)) :=
  indicator_le_self' (fun _ _ => Lfun_nonneg _) n

/-- The sum over the bad squares at distance `≥ K/16` from `x_i` is a finite sum. -/
theorem tsum_bad_eq_sum (hD : D.Hyp Cu) (i : Fin N) (g : (Fin 2 → ℤ) → ℝ) :
    ∑' n : {n : Fin 2 → ℤ // n ∈ D.bad ∧ D.K / 16 ≤ infDist (D.x i) (unitSquare n)}, g n.1 =
      ∑ m ∈ hD.bad_finite.toFinset.filter
        (fun m => D.K / 16 ≤ infDist (D.x i) (unitSquare m)), g m := by
  have h : ∀ n, (n ∈ D.bad ∧ D.K / 16 ≤ infDist (D.x i) (unitSquare n)) ↔
      n ∈ hD.bad_finite.toFinset.filter
        (fun m => D.K / 16 ≤ infDist (D.x i) (unitSquare m)) := by
    intro n; simp
  rw [← Finset.tsum_subtype]
  exact (Equiv.subtypeEquivRight h).tsum_eq (fun n => g n.1)

theorem tsum_box (m : Fin 2 → ℤ) (a : ℝ) :
    Summable (fun n : Fin 2 → ℤ => if n ∈ Finset.Icc (m - 3) (m + 3) then a else 0) ∧
      ∑' n : Fin 2 → ℤ, (if n ∈ Finset.Icc (m - 3) (m + 3) then a else 0) = 49 * a := by
  have h0 : ∀ n ∉ Finset.Icc (m - 3) (m + 3),
      (if n ∈ Finset.Icc (m - 3) (m + 3) then a else 0) = 0 := fun n hn => by simp [hn]
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  rw [tsum_eq_sum h0, Finset.sum_ite_of_true (fun n hn => hn), Finset.sum_const, card_box,
    nsmul_eq_mul]
  norm_num

/-- `‖T₁‖² ≤ C Σ_{Q ∈ ℬ, dist(x_i, Q) ≥ K/16} L(ρ dist(x_i, Q))²`: `T₁` lives within `2` of the far
bad squares, and `L(ρ dist(x_i, Q_n)) ≤ C L(ρ dist(x_i, Q))` there. -/
theorem norm_locPart_sq_le (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hK : 56 ≤ D.K) (i : Fin N) :
    ‖locPart D P i z‖ ^ 2 ≤ 49 * (Cloc Cu Cψ * shiftC (7 / 2)) ^ 2 *
      ∑' n : {n : Fin 2 → ℤ // n ∈ D.bad ∧ D.K / 16 ≤ infDist (D.x i) (unitSquare n)},
        Lfun (bandRho z * infDist (D.x i) (unitSquare n.1)) ^ 2 := by
  have hρ1 := bandRho_ge hD.d_le hz
  have hρ3 := bandRho_le hD.d_le hz
  set B' := hD.bad_finite.toFinset.filter (fun m => D.K / 16 ≤ infDist (D.x i) (unitSquare m))
  set a : (Fin 2 → ℤ) → ℝ := fun m =>
    (Cloc Cu Cψ * shiftC (7 / 2)) ^ 2 * Lfun (bandRho z * infDist (D.x i) (unitSquare m)) ^ 2
  set b : (Fin 2 → ℤ) → ℝ := fun n =>
    ∑ m ∈ B', if n ∈ Finset.Icc (m - 3) (m + 3) then a m else 0
  have ha : ∀ m, 0 ≤ a m := fun m => by positivity
  have hb : Summable b := summable_sum fun m _ => (tsum_box m (a m)).1
  have hloc : ∀ n, ∫ y in unitSquare n, ‖(locPart D P i z : Plane → ℂ) y‖ ^ 2 ≤ b n := by
    intro n
    have hb0 : 0 ≤ b n := Finset.sum_nonneg fun m _ => by
      by_cases h : n ∈ Finset.Icc (m - 3) (m + 3) <;> simp [h, ha m]
    by_cases hE : ∃ m ∈ B', n ∈ Finset.Icc (m - 3) (m + 3) ∧
        Lfun (bandRho z * infDist (D.x i) (unitSquare n)) ≤
          shiftC (7 / 2) * Lfun (bandRho z * infDist (D.x i) (unitSquare m))
    · obtain ⟨m, hm, hnm, hL⟩ := hE
      have h1 := integral_norm_locPart_sq_le hD hC hz hK i n
      have h2 : (Cloc Cu Cψ * schurW D z i n) ^ 2 ≤ a m := by
        have hc := Cloc_nonneg (Cψ := Cψ) hD.Cu_pos.le
        have hw := schurW_le D z i n
        have hw0 := schurW_nonneg D z i n
        have : Cloc Cu Cψ * schurW D z i n ≤
            Cloc Cu Cψ * shiftC (7 / 2) * Lfun (bandRho z * infDist (D.x i) (unitSquare m)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hw.trans hL) hc
        calc (Cloc Cu Cψ * schurW D z i n) ^ 2 ≤
            (Cloc Cu Cψ * shiftC (7 / 2) * Lfun (bandRho z * infDist (D.x i) (unitSquare m))) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hc hw0) this 2
          _ = a m := by simp only [a]; ring
      have h3 : a m ≤ b n := by
        have := Finset.single_le_sum (f := fun m' =>
          if n ∈ Finset.Icc (m' - 3) (m' + 3) then a m' else 0)
          (fun m' _ => by by_cases h : n ∈ Finset.Icc (m' - 3) (m' + 3) <;> simp [h, ha m']) hm
        simp only [hnm, ↓reduceIte] at this
        exact this
      linarith
    · refine le_of_eq_of_le ?_ hb0
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_locPart hD hC hz hK i] with y hy hyn
      by_contra hne
      have hne' : (locPart D P i z : Plane → ℂ) y ≠ 0 := by
        intro h0; exact hne (by simp [h0])
      obtain ⟨hfar, m, hm, hmy⟩ := hy.2 hne'
      have hmf := mem_farBad hK hfar hm hmy
      refine hE ⟨m, ?_, mem_box_of_infDist_le hyn hmy, ?_⟩
      · simp only [B', Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hm, hmf.2 i⟩
      · refine Lfun_le_of_sub_le (by linarith) hρ3 (by norm_num) infDist_nonneg infDist_nonneg ?_
        have e1 := infDist_le_infDist_add_dist (x := D.x i) (y := y) (s := unitSquare m)
        have e2 := dist_le_infDist_add hyn (D.x i)
        linarith
  calc ‖locPart D P i z‖ ^ 2 ≤ ∑' n, b n := norm_sq_le_of_unitSquare _ hb hloc
    _ = ∑ m ∈ B', 49 * a m := by
        simp only [b]
        rw [Summable.tsum_finsetSum fun m _ => (tsum_box m (a m)).1]
        exact Finset.sum_congr rfl fun m _ => (tsum_box m (a m)).2
    _ = 49 * (Cloc Cu Cψ * shiftC (7 / 2)) ^ 2 *
          ∑ m ∈ B', Lfun (bandRho z * infDist (D.x i) (unitSquare m)) ^ 2 := by
        simp only [a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by rw [tsum_bad_eq_sum hD i (fun m => Lfun (bandRho z * infDist (D.x i) (unitSquare m)) ^ 2)]

/-! ### The column estimate (col) -/

theorem norm_sq_smul_sub_le (T w : L2C) (A : L2C →L[ℂ] L2C) :
    ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • (T - A w)‖ ^ 2 ≤
      4 * Real.pi * (‖T‖ ^ 2 + ‖A‖ ^ 2 * ‖w‖ ^ 2) := by
  have hs : ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)‖ ^ 2 = 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have h1 : ‖T - A w‖ ≤ ‖T‖ + ‖A‖ * ‖w‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (A.le_opNorm w))
  have h2 : ‖T - A w‖ ^ 2 ≤ 2 * (‖T‖ ^ 2 + ‖A‖ ^ 2 * ‖w‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖T‖ - ‖A‖ * ‖w‖)]
  rw [norm_smul, mul_pow, hs]
  calc 2 * Real.pi * ‖T - A w‖ ^ 2 ≤ 2 * Real.pi * (2 * (‖T‖ ^ 2 + ‖A‖ ^ 2 * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem form_le_band {Cf g r : ℝ} (hCf : 0 < Cf) (hg0 : 0 < g) (hg1 : g ≤ 1) (hr : 1 / 50 ≤ r)
    (k : ℕ) : Cf * g ^ k / min 1 r ≤ 50 * Cf := by
  have hm : 1 / 50 ≤ min 1 r := le_min (by norm_num) hr
  have hgk : g ^ k ≤ 1 := pow_le_one₀ hg0.le hg1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hgk hCf.le,
    mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 50 * Cf)]

/-- The column estimate (col) (lines 1662–1679). -/
theorem elim_col' : ∀ Cu Cψ : ℝ, ∃ C c' g₀ K₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → K₀ ≤ D.K → ∀ z ∈ bandRect D.d,
        (∀ i, ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C * D.colBound i z) ∧
        ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 + ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤
          C * Real.exp (-(c' * D.K)) * ∑ i, ‖c i‖ ^ 2 := by
  intro Cu Cψ
  obtain ⟨g₁, hg₁, hband⟩ := bsOpC_Y₀_band
  obtain ⟨Cf, hCf, hform⟩ := formBound_Y₀
  obtain ⟨Csch, hCsch, hschur⟩ := schurW_bound
  set M := 6 * Cψ * (50 * Cf) * 2
  set C₁ := (1 + 4 * Real.pi * M ^ 2) * (Cu * shiftC (3 / 2)) ^ 2
  set C₂ := 4 * Real.pi * (49 * (Cloc Cu Cψ * shiftC (7 / 2)) ^ 2)
  set C₃ := ((1 + 4 * Real.pi * M ^ 2) * (Cu * Real.sqrt 24) ^ 2 +
    4 * Real.pi * Cloc Cu Cψ ^ 2) * Csch
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨1 + C₁ + C₂ + C₃, 1 / 64, g₁, 64, by positivity, by norm_num, hg₁,
    fun N D P hD hC hg hK z hz => ?_⟩
  have hCu := hD.Cu_pos.le
  have hCψ := Cψ_nonneg hC
  obtain ⟨-, hU, hUn⟩ := hband N D Cu hD hg z hz
  set s := Complex.exp (2 * z)
  have hre := re_exp_two_mul_ge hD.d_le hz
  have hf := hform N D Cu hD s (by linarith)
  have hgp := hD.g_pos
  have hgl := hD.g_le
  have hop : ‖opPart D P z‖ ≤ 6 * Cψ * (50 * Cf) :=
    norm_opPart_le hC ((hf.2.1).trans (form_le_band hCf hgp hgl hre 9))
      (fun k => ((hf.2.2.2 k).1).trans (form_le_band hCf hgp hgl hre 9))
  set A := opPart D P z ∘L Ring.inverse (1 - bsOpC D.Y₀ s)
  have hA : ‖A‖ ≤ M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hop hUn (norm_nonneg _) (by positivity))
  have hA2 : ‖A‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hB : ∀ i, D.Bcol P i z =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • (locPart D P i z - A (D.W₀ P i z)) :=
    fun i => Bcol_eq_locPart hD hC hz hU i
  have hK52 : (52 : ℝ) ≤ D.K := by linarith
  have hK56 : (56 : ℝ) ≤ D.K := by linarith
  constructor
  · intro i
    have h1 := norm_W₀_sq_le hD hC hz hK52 i
    have h2 := norm_locPart_sq_le hD hC hz hK56 i
    have h3 := norm_sq_smul_sub_le (locPart D P i z) (D.W₀ P i z) A
    rw [← hB i] at h3
    set I₁ := ∫ y in {y | D.K / 8 ≤ dist y (D.x i)}, D.Y₀ y * Lfun (bandRho z * dist y (D.x i)) ^ 2
    set I₂ := ∑' n : {n : Fin 2 → ℤ // n ∈ D.bad ∧ D.K / 16 ≤ infDist (D.x i) (unitSquare n)},
      Lfun (bandRho z * infDist (D.x i) (unitSquare n.1)) ^ 2
    have hI₁ : 0 ≤ I₁ := setIntegral_nonneg
      (measurableSet_le measurable_const (measurable_id.dist measurable_const))
      fun y _ => mul_nonneg (hD.Y₀_nonneg y) (sq_nonneg _)
    have hI₂ : 0 ≤ I₂ := tsum_nonneg fun _ => sq_nonneg _
    have hcol : D.colBound i z = I₁ + I₂ := rfl
    have hW := norm_nonneg (D.W₀ P i z)
    have hMW : ‖A‖ ^ 2 * ‖D.W₀ P i z‖ ^ 2 ≤ M ^ 2 * ‖D.W₀ P i z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
    have hπ : (0 : ℝ) ≤ 4 * Real.pi := by positivity
    have e0 := mul_le_mul_of_nonneg_left hMW hπ
    calc ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2
        ≤ (1 + 4 * Real.pi * M ^ 2) * ‖D.W₀ P i z‖ ^ 2 + 4 * Real.pi * ‖locPart D P i z‖ ^ 2 := by
          linarith
      _ ≤ C₁ * I₁ + C₂ * I₂ := by
          have hp : 0 ≤ 1 + 4 * Real.pi * M ^ 2 := by positivity
          have e1 := mul_le_mul_of_nonneg_left h1 hp
          have e2 := mul_le_mul_of_nonneg_left h2 hπ
          have q1 : C₁ * I₁ = (1 + 4 * Real.pi * M ^ 2) * ((Cu * shiftC (3 / 2)) ^ 2 * I₁) := by
            simp only [C₁]; ring
          have q2 : C₂ * I₂ = 4 * Real.pi * (49 * (Cloc Cu Cψ * shiftC (7 / 2)) ^ 2 * I₂) := by
            simp only [C₂]; ring
          rw [q1, q2]
          exact add_le_add e1 e2
      _ ≤ (1 + C₁ + C₂ + C₃) * D.colBound i z := by
          rw [hcol, show (1 + C₁ + C₂ + C₃) * (I₁ + I₂) = C₁ * I₁ + C₂ * I₂ +
            ((1 + C₂ + C₃) * I₁ + (1 + C₁ + C₃) * I₂) by ring]
          exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by positivity) hI₁)
            (mul_nonneg (by positivity) hI₂))
  · intro c
    have hW := hschur D hD z hz hK52 (fun i => D.W₀ P i z) (Cu * Real.sqrt 24) (by positivity)
      (fun i n => integral_norm_W₀_sq_le hD hC hz hK52 i n) c
    have hT := hschur D hD z hz hK52 (fun i => locPart D P i z) (Cloc Cu Cψ)
      (Cloc_nonneg hCu) (fun i n => by
        simpa using integral_norm_locPart_sq_le hD hC hz hK56 i n) c
    have hsum : ∑ i, c i • D.Bcol P i z = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
        (∑ i, c i • locPart D P i z - A (∑ i, c i • D.W₀ P i z)) := by
      rw [map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hB i, map_smul, ← smul_sub, smul_comm]
    have h3 := norm_sq_smul_sub_le (∑ i, c i • locPart D P i z) (∑ i, c i • D.W₀ P i z) A
    rw [← hsum] at h3
    set S := Csch * Real.exp (-(D.K / 64)) * ∑ i, ‖c i‖ ^ 2
    have hS : 0 ≤ S := by positivity
    have hW' : ‖∑ i, c i • D.W₀ P i z‖ ^ 2 ≤ (Cu * Real.sqrt 24) ^ 2 * S := by
      simp only [S]; linarith
    have hT' : ‖∑ i, c i • locPart D P i z‖ ^ 2 ≤ Cloc Cu Cψ ^ 2 * S := by
      simp only [S]; linarith
    have hMW : ‖A‖ ^ 2 * ‖∑ i, c i • D.W₀ P i z‖ ^ 2 ≤ M ^ 2 * ((Cu * Real.sqrt 24) ^ 2 * S) :=
      mul_le_mul hA2 hW' (sq_nonneg _) (sq_nonneg _)
    have hexp : Real.exp (-(1 / 64 * D.K)) = Real.exp (-(D.K / 64)) := by ring_nf
    rw [hexp]
    have hE : 0 ≤ Real.exp (-(D.K / 64)) * ∑ i, ‖c i‖ ^ 2 := by positivity
    have hπ : (0 : ℝ) ≤ 4 * Real.pi := by positivity
    have e3 : 4 * Real.pi * (‖∑ i, c i • locPart D P i z‖ ^ 2 +
        ‖A‖ ^ 2 * ‖∑ i, c i • D.W₀ P i z‖ ^ 2) ≤
        4 * Real.pi * (Cloc Cu Cψ ^ 2 * S + M ^ 2 * ((Cu * Real.sqrt 24) ^ 2 * S)) :=
      mul_le_mul_of_nonneg_left (add_le_add hT' hMW) hπ
    calc ‖∑ i, c i • D.W₀ P i z‖ ^ 2 + ‖∑ i, c i • D.Bcol P i z‖ ^ 2
        ≤ (Cu * Real.sqrt 24) ^ 2 * S + 4 * Real.pi * (Cloc Cu Cψ ^ 2 * S +
            M ^ 2 * ((Cu * Real.sqrt 24) ^ 2 * S)) :=
          add_le_add hW' (h3.trans e3)
      _ = C₃ * (Real.exp (-(D.K / 64)) * ∑ i, ‖c i‖ ^ 2) := by
          simp only [C₃, S]; ring
      _ ≤ (1 + C₁ + C₂ + C₃) * (Real.exp (-(D.K / 64)) * ∑ i, ‖c i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hE
      _ = _ := by ring

/-- `(B_i⁺)² ≤ C sup_{ℛ_i}` of the right side of (col) (lines 1677–1679). -/
theorem elim_colSup_sq_le' : ∀ Cu Cψ : ℝ, ∃ C g₀ K₀ : ℝ, 0 < C ∧ 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → K₀ ≤ D.K → ∀ i,
        ENNReal.ofReal (D.colSup P i ^ 2) ≤
          ENNReal.ofReal C * ⨆ z ∈ halfRect D.d D.T (D.zm i), ENNReal.ofReal (D.colBound i z) := by
  intro Cu Cψ
  obtain ⟨C, c', g₀, K₀, hC, -, hg₀, h⟩ := elim_col' Cu Cψ
  refine ⟨C, g₀, K₀, hC, hg₀, fun N D P hD hCut hg hK i => ?_⟩
  unfold RealFormData.colSup
  refine ofReal_iSup_sq_le (f := fun z => ‖D.Bcol P i z‖) hC.le (fun z _ => norm_nonneg _)
    fun z hz => ?_
  have h1 := (h N D P hD hCut hg hK z hz.1).1 i
  nlinarith [sq_nonneg ‖D.W₀ P i z‖]

end LTSmallExp.Comparison.ElimCol
