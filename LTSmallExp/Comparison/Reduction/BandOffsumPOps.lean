import LTSmallExp.Comparison.Reduction.OffsumActive
import LTSmallExp.Comparison.Reduction.BandFastF
import LTSmallExp.Comparison.TraceExp.AssemblyBandProofSchatten

/-!
# Section 10: (offsum), the slow receivers: the matrix bounds of one band (lines 1737–1775)

`PᵀP(z) = (⟪P_{·k}(z̄), P_{·l}(z)⟫)_{kl}` is the matrix of the identity between the families
`v(z̄)` and `v(z)`, where `v(z)_k = (P_{jk}(z))_{j slow}` lies in the `ℓ²` sum of copies of `L²`
over the slow sites. Hölder (`schattenPow_sesqMatrix_le`) and `‖v‖³_{𝔖₃} ≤ σ₀(v) ‖v‖²_{𝔖₂}` give
`‖PᵀP(z)‖^{3/2}_{𝔖_{3/2}} ≤ 2aH` if `Σ_j ‖Σ_k c_k P_{jk}‖² ≤ a² Σ_k |c_k|²` and
`Σ_{k,j} ‖P_{jk}‖² ≤ H` at `z` and `z̄`. The columns are `P_{jk}(z) = 2π √μ̂_j u_k(z)`, and
(F1) bounds the active fields `u_k(z)` on the supports of the slow densities.

* `norm_sqrtMulC_sq_le`, `norm_sqrtMulC_sum_sq_le`: `‖√W f‖² ≤ ∫ W |f|²`.
* `BandSites.schattenPow_PtP_le`, `BandSites.norm_PtP_diag_le`: the matrix bounds.
* `exp_neg_le_re_exp`: `Re e^z ≥ e^{−d}` for `|Re z|, |Im z| ≤ 7d/10`, `0 ≤ d ≤ 1`.
* `FarFieldBounds`, `BandSites.norm_bandVec_field_le`: (F1) for the band-unit site vectors.
* `BandSites.norm_sum_pCol_sq_le`, `BandSites.norm_pCol_sq_le`: the columns, in physical units
  of the receiving density.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-- `‖√W f‖² ≤ ∫ W |f|²` for measurable `W ≥ 0` (both sides vanish if `W` is unbounded). -/
theorem norm_sqrtMulC_sq_le {W : Plane → ℝ} (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (f : L2C) :
    ‖sqrtMulC W f‖ ^ 2 ≤ ∫ y, W y * ‖(f : Plane → ℂ) y‖ ^ 2 := by
  have hint0 : 0 ≤ ∫ y, W y * ‖(f : Plane → ℂ) y‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hW0 y) (sq_nonneg _)
  by_cases hb : ∃ b : ℝ, ∀ y, ‖((Real.sqrt (W y) : ℝ) : ℂ)‖ ≤ b
  · obtain ⟨b, hb⟩ := hb
    have hsm : Measurable fun y => ((Real.sqrt (W y) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp hW.sqrt
    have hss : ∀ y, ‖((Real.sqrt (W y) : ℝ) : ℂ)‖ ^ 2 = W y := fun y => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hW0 y)]
    rw [L2_norm_sq_eq_integral]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [coeFn_mulL2C hsm hb f] with y hy
    change ‖(mulL2C _ f : Plane → ℂ) y‖ ^ 2 = _
    rw [hy, norm_mul, mul_pow, hss]
  · rw [sqrtMulC, ElimCol.mulL2C_of_not (fun h => hb h.2), zero_apply, norm_zero]
    simpa using hint0

/-- `‖√W (Σ_k c_k f_k)‖² ≤ ∫ W |Σ_k c_k f_k|²` for square integrable `f_k`. -/
theorem norm_sqrtMulC_sum_sq_le {W : Plane → ℝ} (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    {N : ℕ} (c : Fin N → ℂ) {f : Fin N → Plane → ℂ} (hf : ∀ k, MemLp (f k) 2) :
    ‖sqrtMulC W (∑ k, c k • toL2CFun (f k))‖ ^ 2 ≤
      ∫ y, W y * ‖∑ k, c k * f k y‖ ^ 2 := by
  refine (norm_sqrtMulC_sq_le hW hW0 _).trans (le_of_eq (integral_congr_ae ?_))
  have hall : ∀ᵐ y ∂(volume : Measure Plane), ∀ k,
      ((c k • toL2CFun (f k) : L2C) : Plane → ℂ) y = c k * f k y := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_smul (c k) (toL2CFun (f k)), coeFn_toL2CFun (hf k)] with y h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k => c k • toL2CFun (f k), hall]
    with y h1 h2
  rw [h1]
  simp only [h2]

namespace BandSites

variable {ι : Type*} (S : BandSites ι) (κc : BandConsts)

/-- The family `v(z)_k = (P_{jk}(z))_{j slow}` in the `ℓ²` sum of copies of `L²`. -/
def pFam (z : ℂ) (k : Fin S.nAct) : PiLp 2 (fun _ : ↥S.slow => L2C) :=
  WithLp.toLp 2 fun j => S.pCol κc j (S.site k) z

theorem PtP_eq_sesqMatrix (z : ℂ) :
    S.PtP κc z = sesqMatrix (S.pFam κc (conj z)) (ContinuousLinearMap.id ℂ _) (S.pFam κc z) := by
  ext k l
  rw [PtP, sesqMatrix, Matrix.of_apply, Matrix.of_apply, ContinuousLinearMap.id_apply,
    PiLp.inner_apply, ← Finset.sum_coe_sort S.slow]
  rfl

theorem norm_sum_pFam_sq (z : ℂ) (c : Fin S.nAct → ℂ) :
    ‖∑ k, c k • S.pFam κc z k‖ ^ 2 = ∑ j ∈ S.slow, ‖∑ k, c k • S.pCol κc j (S.site k) z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort S.slow]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  simp [pFam]

theorem norm_pFam_sq (z : ℂ) (k : Fin S.nAct) :
    ‖S.pFam κc z k‖ ^ 2 = ∑ j ∈ S.slow, ‖S.pCol κc j (S.site k) z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort S.slow]
  rfl

/-- **The `𝔖_{3/2}` size of `PᵀP`** (lines 1737–1741): if `Σ_j ‖Σ_k c_k P_{jk}‖² ≤ a² Σ_k |c_k|²`
and `Σ_{k,j} ‖P_{jk}‖² ≤ H` at `z` and at `z̄`, then `‖PᵀP(z)‖^{3/2}_{𝔖_{3/2}} ≤ 2aH`. -/
theorem schattenPow_PtP_le (z : ℂ) {a H : ℝ} (ha : 0 ≤ a)
    (hop : ∀ z' ∈ ({z, conj z} : Set ℂ), ∀ c : Fin S.nAct → ℂ,
      ∑ j ∈ S.slow, ‖∑ k, c k • S.pCol κc j (S.site k) z'‖ ^ 2 ≤ a ^ 2 * ∑ k, ‖c k‖ ^ 2)
    (henv : ∀ z' ∈ ({z, conj z} : Set ℂ),
      ∑ k, ∑ j ∈ S.slow, ‖S.pCol κc j (S.site k) z'‖ ^ 2 ≤ H) :
    schattenPow (3 / 2) (S.PtP κc z) ≤ 2 * (a * H) := by
  have hfam : ∀ z' ∈ ({z, conj z} : Set ℂ), famSchattenPow ℂ 3 (S.pFam κc z') ≤ a * H := by
    intro z' hz'
    have hσ : famSingularValue ℂ (S.pFam κc z') 0 ≤ a :=
      BandSchatten.famSingularValue_le_of_norm_sq_le ha _
        (fun c => by rw [S.norm_sum_pFam_sq]; exact hop z' hz' c) 0
    calc famSchattenPow ℂ 3 (S.pFam κc z')
        ≤ famSingularValue ℂ (S.pFam κc z') 0 * ∑ k, ‖S.pFam κc z' k‖ ^ 2 :=
          BandSchatten.famSchattenPow_three_le _
      _ ≤ a * H := by
          refine mul_le_mul hσ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha
          simp only [S.norm_pFam_sq]
          exact henv z' hz'
  have hz1 : z ∈ ({z, conj z} : Set ℂ) := Or.inl rfl
  have hz2 : conj z ∈ ({z, conj z} : Set ℂ) := Or.inr rfl
  have haH : 0 ≤ a * H := (famSchattenPow_nonneg 3 _).trans (hfam z hz1)
  rw [S.PtP_eq_sesqMatrix κc z]
  refine (schattenPow_sesqMatrix_le (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) _ _ _).trans ?_
  rw [famSchattenNorm_three_rpow, famSchattenNorm_three_rpow]
  have hid : ‖ContinuousLinearMap.id ℂ (PiLp 2 fun _ : ↥S.slow => L2C)‖ ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) ContinuousLinearMap.norm_id_le (by norm_num)
  have h1 := Real.sqrt_le_sqrt (hfam (conj z) hz2)
  have h2 := Real.sqrt_le_sqrt (hfam z hz1)
  calc 2 * ‖ContinuousLinearMap.id ℂ (PiLp 2 fun _ : ↥S.slow => L2C)‖ ^ (3 / 2 : ℝ) *
        Real.sqrt (famSchattenPow ℂ 3 (S.pFam κc (conj z))) *
        Real.sqrt (famSchattenPow ℂ 3 (S.pFam κc z))
      ≤ 2 * 1 * Real.sqrt (a * H) * Real.sqrt (a * H) := by gcongr
    _ = 2 * (a * H) := by rw [mul_one, mul_assoc, Real.mul_self_sqrt haH]

/-- **The diagonal of `PᵀP` at a real point**: `|(PᵀP)_kk(x)| ≤ Σ_j ‖P_{jk}(x)‖²`. -/
theorem norm_PtP_diag_le (x : ℝ) (k : Fin S.nAct) :
    ‖S.PtP κc x k k‖ ≤ ∑ j ∈ S.slow, ‖S.pCol κc j (S.site k) x‖ ^ 2 := by
  rw [PtP, Matrix.of_apply, Complex.conj_ofReal]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_inner_le_norm _ _).trans (le_of_eq (sq _).symm)

end BandSites

/-- `Re e^z ≥ e^{−d}` for `|Re z|, |Im z| ≤ 7d/10` and `0 ≤ d ≤ 1/2`. -/
theorem exp_neg_le_re_exp {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) {z : ℂ}
    (hre : |z.re| ≤ 7 / 10 * d) (him : |z.im| ≤ 7 / 10 * d) :
    Real.exp (-d) ≤ (Complex.exp z).re := by
  rw [Complex.exp_re]
  have hcos : 1 - (7 / 10 * d) ^ 2 / 2 ≤ Real.cos z.im := by
    have h := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have hsq : z.im ^ 2 ≤ (7 / 10 * d) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) him 2
    linarith
  have hexp1 : Real.exp (-(7 / 10 * d)) ≤ Real.exp z.re :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le z.re])
  -- `e^{−3d/10} ≤ 1/(1 + 3d/10) ≤ 1 − (7d/10)²/2`
  have hexp2 : Real.exp (-(3 / 10 * d)) ≤ 1 - (7 / 10 * d) ^ 2 / 2 := by
    have h1 := Real.add_one_le_exp (3 / 10 * d)
    have h2 : Real.exp (-(3 / 10 * d)) * Real.exp (3 / 10 * d) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : 0 < Real.exp (-(3 / 10 * d)) := Real.exp_pos _
    have h4 : 1 ≤ (1 - (7 / 10 * d) ^ 2 / 2) * (3 / 10 * d + 1) := by
      nlinarith [mul_nonneg hd0 (sub_nonneg.2 hd1),
        mul_nonneg (mul_nonneg hd0 hd0) (sub_nonneg.2 hd1)]
    have h5 : Real.exp (-(3 / 10 * d)) * (3 / 10 * d + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 h3.le).trans h2.le
    exact le_of_mul_le_mul_right (h5.trans h4) (by linarith)
  calc Real.exp (-d) = Real.exp (-(7 / 10 * d)) * Real.exp (-(3 / 10 * d)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp z.re * (1 - (7 / 10 * d) ^ 2 / 2) :=
        mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ Real.exp z.re * Real.cos z.im := mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

/-- The conclusion of (F1) (`field_le_far`) at the coupling `g` with constant `C'`. -/
def FarFieldBounds (g ν β ρ c C C' : ℝ) : Prop :=
  ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
    ∀ sv : SiteVector g (Cc + σ) ρ c C, ∀ z ∈ siteDisk (Cc + σ) (ρ / 2), ∀ y : Plane,
      5 ≤ dist y x → ‖sv.field z y‖ ≤ C' * Lfun ((Complex.exp z).re * dist y x)

theorem eventually_farFieldBounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {β c C : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
      ∀ᶠ g in 𝓝[>] 0, FarFieldBounds g ν β ρ c C C' := by
  obtain ⟨C', hC', h⟩ := field_le_far ρ hρ hρ1 β c C hβ hc hC
  refine ⟨C', hC', fun ν hν hν2 => ?_⟩
  filter_upwards [h ν hν hν2] with g hg t x Cc σ H ht sv z hz y hy
  exact (hg t x Cc σ H ht sv z hz y hy).1

namespace BandSites

variable {ι : Type*} (S : BandSites ι) {κc : BandConsts}

/-- **(F1) in band units** (lines 1243–1244): `|u_i(z)(y)| ≤ C' L(Re(e^z) |y − κx_i|)` at band
distance at least `5` from the center, for `|log(t_i/κ)| ≤ 1` and `z` in the half disk. -/
theorem norm_bandVec_field_le {ν β C' : ℝ} (hF : FarFieldBounds S.g ν β κc.ρ κc.cξ κc.Cξ C')
    (h : S.VecHyp κc) {i : ι} (hH : SiteHyp S.g ν β (S.t i) (S.x i) (S.C i) (S.σ i))
    (hti : |Real.log (S.t i / S.κ)| ≤ 1) {z : ℂ} (hz : z ∈ siteDisk (S.bs (S.Y i)) (κc.ρ / 2))
    {y : Plane} (hy : 5 ≤ dist y (S.κ • S.x i)) :
    ‖(S.bandVec h i).field z y‖ ≤ C' * Lfun ((Complex.exp z).re * dist y (S.κ • S.x i)) := by
  have key := hF (S.t i / S.κ) (S.κ • S.x i) _ _ (hH.rescale_origin h.κ_pos) hti
    ((S.bandVec h i).ofEq (S.bs_Y_eq i)) z (by rw [← S.bs_Y_eq i]; exact hz) y hy
  rwa [SiteVector.field_ofEq] at key

/-- The receiving densities in physical units: `∫ μ̂_j F = ∫ μ_j F(κ ·)`. -/
theorem integral_dens_bs_mul (hκ : 0 < S.κ) (W : Plane → ℝ) (F : Plane → ℝ) :
    ∫ y, dens (S.bs W) y * F y = ∫ y, dens W y * F (S.κ • y) := by
  have h := SiteMove.integral_units hκ 0 (fun y => dens (S.bs W) y * F y)
  simp only [sub_zero] at h
  have e : ∀ y, dens (S.bs W) (S.κ • y) = (S.κ ^ 2)⁻¹ * dens W y := fun y => by
    have := SiteMove.dens_units hκ 0 W y
    rwa [sub_zero, ← S.bs_eq_rescale] at this
  simp only [e] at h
  have hκ2 : (S.κ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hκ.ne')
  rw [smul_eq_mul] at h
  have h' : ∫ y, (S.κ ^ 2)⁻¹ * dens W y * F (S.κ • y) =
      (S.κ ^ 2)⁻¹ * ∫ y, dens W y * F (S.κ • y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [mul_assoc])
  rw [h'] at h
  exact (mul_left_cancel₀ hκ2 h).symm

theorem memLp_bandVec_field (h : S.VecHyp κc) {i : ι} {z : ℂ} (hz : |z.im| < Real.pi / 4)
    (hi : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ) (hd : MemLp (dens (S.bs (S.Y i))) 2) :
    MemLp ((S.bandVec h i).field z) 2 :=
  FreeResPot.memLp_potC (FreeResPot.re_pos_of_mem_sector (abs_im_exp_lt_re hz))
    ((S.bandVec h i).memLp_src hi hd)

/-- **The slow columns of a combination of active fields** (lines 1737–1741):
`‖Σ_k c_k P_{jk}(z)‖² ≤ 4π² ∫ μ_j(y) |Σ_k c_k u_k(z)(κy)|² dy`, `μ_j` the density of `Y_j` in
physical units and `u_k` the band-unit fields. -/
theorem norm_sum_pCol_sq_le (h : S.VecHyp κc) (j : ι) {z : ℂ} (c : Fin S.nAct → ℂ)
    (hz : |z.im| < Real.pi / 4) (hk : ∀ k, z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hd : ∀ k, MemLp (dens (S.bs (S.Y (S.site k)))) 2)
    (hWm : Measurable (dens (S.bs (S.Y j)))) (hW0 : ∀ y, 0 ≤ dens (S.bs (S.Y j)) y) :
    ‖∑ k, c k • S.pCol κc j (S.site k) z‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ∫ y, dens (S.Y j) y *
        ‖∑ k, c k * (S.bandVec h (S.site k)).field z (S.κ • y)‖ ^ 2 := by
  have e : ∑ k, c k • S.pCol κc j (S.site k) z = ((2 * Real.pi : ℝ) : ℂ) •
      sqrtMulC (dens (S.bs (S.Y j)))
        (∑ k, c k • toL2CFun ((S.bandVec h (S.site k)).field z)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pCol, S.actField_eq h (hk k) hz (hd k), map_smul, smul_comm]
  have key := norm_sqrtMulC_sum_sq_le hWm hW0 c
    (fun k => S.memLp_bandVec_field h hz (hk k) (hd k))
  have e2 : ∫ y, dens (S.bs (S.Y j)) y *
        ‖∑ k, c k * (S.bandVec h (S.site k)).field z y‖ ^ 2 =
      ∫ y, dens (S.Y j) y * ‖∑ k, c k * (S.bandVec h (S.site k)).field z (S.κ • y)‖ ^ 2 :=
    S.integral_dens_bs_mul h.κ_pos (S.Y j)
      (fun y => ‖∑ k, c k * (S.bandVec h (S.site k)).field z y‖ ^ 2)
  rw [e2] at key
  rw [e, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **One slow column** (lines 1737–1741): `‖P_{ji}(z)‖² ≤ 4π² ∫ μ_j(y) |u_i(z)(κy)|² dy`. -/
theorem norm_pCol_sq_le (h : S.VecHyp κc) (j i : ι) {z : ℂ} (hz : |z.im| < Real.pi / 4)
    (hi : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ) (hd : MemLp (dens (S.bs (S.Y i))) 2)
    (hWm : Measurable (dens (S.bs (S.Y j)))) (hW0 : ∀ y, 0 ≤ dens (S.bs (S.Y j)) y) :
    ‖S.pCol κc j i z‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ∫ y, dens (S.Y j) y * ‖(S.bandVec h i).field z (S.κ • y)‖ ^ 2 := by
  have hv := S.memLp_bandVec_field h hz hi hd
  have key : ‖sqrtMulC (dens (S.bs (S.Y j))) (toL2CFun ((S.bandVec h i).field z))‖ ^ 2 ≤
      ∫ y, dens (S.bs (S.Y j)) y * ‖(S.bandVec h i).field z y‖ ^ 2 := by
    refine (norm_sqrtMulC_sq_le hWm hW0 _).trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [coeFn_toL2CFun hv] with y hy
    rw [hy]
  have e2 : ∫ y, dens (S.bs (S.Y j)) y * ‖(S.bandVec h i).field z y‖ ^ 2 =
      ∫ y, dens (S.Y j) y * ‖(S.bandVec h i).field z (S.κ • y)‖ ^ 2 :=
    S.integral_dens_bs_mul h.κ_pos (S.Y j) (fun y => ‖(S.bandVec h i).field z y‖ ^ 2)
  rw [e2] at key
  rw [pCol, S.actField_eq h hi hz hd, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end BandSites

end LTSmallExp.Comparison
