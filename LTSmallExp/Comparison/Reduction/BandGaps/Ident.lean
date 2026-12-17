import LTSmallExp.Comparison.Reduction.BandGaps.BandSite
import LTSmallExp.Comparison.Reduction.BandGaps.FastRes
import LTSmallExp.Comparison.Reduction.BandCoupling
import LTSmallExp.Comparison.Reduction.BandFormsDefs

/-!
# The gaps of the band form: the band data on the real axis

For a band `S` with site vectors (`BandSites.VecHyp`) and a real band momentum `k = e^x`, the
objects of the band data are real:
* the active input `a_i = Re ξ̂_i √Ŷ_i/∫Ŷ_i` (`BandSites.actIn`) has source `φ_i = √Ŷ_i a_i`, the
  active source is `f_i = φ_i` (`actSrc_eq`), the active field is `u_i = G φ_i` (`actField_eq`),
  and the self and neutral pairings and the mean of `ξ̂_i` are those of one site
  (`actIn_self`, `actIn_neutral`, `xiMean_ge`);
* the entries of `D`, `Q`, `F` are `(z_i − x)δ_ij`, `2π⟪φ_i, G φ_j⟫` (`i ≠ j`) and
  `λ(⟪φ_i, G φ_j⟫ − ⟪φ_i, G_q φ_j⟫)`, and the field of the band data is
  `u_i^λ = G φ_i − λ(G φ_i − G_q φ_i)`;
* the columns `N_ji`, `P_ji` are complexified real columns, so that `NᵀN` and `PᵀP` are Gram
  matrices, and `𝒰ᵀ𝒰` is positive semidefinite on real vectors.
-/

open MeasureTheory Filter Topology Metric Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 L2C H1 toL2 toL2Fun complexL2)

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts}

/-! ### One active site on the real axis -/

section Site

variable {ν β : ℝ} (h : S.VecHyp κc) {i : ι}
  (W : BandWell S.g ν β (S.t i) S.κ (S.x i) (S.C i) (S.σ i))
include h W

omit [Fintype ι] h W in
theorem bsY_eq (i : ι) : S.bs (S.Y i) = Config.bandScale S.κ (S.C i + S.σ i) := rfl

omit [Fintype ι] W in
/-- The band coordinate through the chosen site vector of the native well. -/
theorem xi_eq_native (z : ℂ) (y : Plane) :
    S.xi κc i z y = (h.vecs i).some.ξ (z + (Real.log (S.κ / S.t i) : ℂ))
      ((S.t i / S.κ) • y - S.t i • S.x i) := by
  rw [BandSites.xi, nativeXi, dite_eq_left (h.vecs i)]

omit [Fintype ι] in
theorem memLp_actIn_fun {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    MemLp (fun y => (S.xi κc i x y).re * Real.sqrt (S.bs (S.Y i) y) / mass (S.bs (S.Y i)))
      2 volume := by
  simp_rw [xi_eq_native S h]
  exact W.memLp_input _ x ((W.mem_siteDisk_iff x κc.ρ).2 hx)

omit [Fintype ι] in
theorem coeFn_actIn {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    (S.actIn κc x i : Plane → ℝ) =ᵐ[volume] fun y =>
      ((h.vecs i).some.ξ ((x : ℂ) + (Real.log (S.κ / S.t i) : ℂ))
          ((S.t i / S.κ) • y - S.t i • S.x i)).re *
        Real.sqrt (Config.bandScale S.κ (S.C i + S.σ i) y) /
          mass (Config.bandScale S.κ (S.C i + S.σ i)) := by
  have h1 := coeFn_toL2Fun_of (memLp_actIn_fun S h W hx)
  rw [BandSites.actIn]
  filter_upwards [h1] with y hy
  rw [hy, xi_eq_native S h]
  rfl

omit [Fintype ι] in
/-- The self pairing of the active input: `⟪φ_i, G φ_i⟫ − ‖a_i‖² = (z_i − x)/2π`. -/
theorem actIn_self {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    ⟪bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i),
        LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i))⟫_ℝ -
      ⟪S.actIn κc x i, S.actIn κc x i⟫_ℝ =
      (Real.log (pole (S.C i + S.σ i) / S.κ) - x) / (2 * Real.pi) :=
  W.band_self _ x hx (coeFn_actIn S h W hx)

omit [Fintype ι] in
/-- The neutral pairing: `⟪√Ŷ_i e, G φ_i⟫ = ⟪e, a_i⟫` for `e ⊥ √Ŷ_i`. -/
theorem actIn_neutral {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ)
    (e : L2) (he : ⟪e, S.wellDir i⟫_ℝ = 0) :
    ⟪bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) e,
        LTFixedRank.resolvent 0 (Real.exp x)
          (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i))⟫_ℝ =
      ⟪e, S.actIn κc x i⟫_ℝ :=
  W.band_neutral _ x hx (coeFn_actIn S h W hx) e he

omit [Fintype ι] in
theorem inner_actIn_wellDir {x : ℝ}
    (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    ⟪S.actIn κc x i, S.wellDir i⟫_ℝ = S.xiMean κc x i := by
  rw [BandSites.wellDir, bsY_eq, W.band_inner_wellDir _ x (coeFn_actIn S h W hx),
    BandSites.xiMean]
  simp_rw [xi_eq_native S h]
  rfl

omit [Fintype ι] in
/-- The mean of the band coordinate is close to one. -/
theorem abs_xiMean_sub_le {x : ℝ}
    (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ / 2) :
    |S.xiMean κc x i - 1| ≤ Real.exp (-(κc.cξ / S.g)) := by
  have := W.band_mean (h.vecs i).some x hx
  rw [BandSites.xiMean]
  simp_rw [xi_eq_native S h]
  exact this

omit [Fintype ι] in
/-- The active source is the complexified real source `φ_i = √Ŷ_i a_i`. -/
theorem actSrc_eq {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    S.actSrc κc i x =
      complexL2 (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i)) := by
  rw [BandSites.actSrc]
  simp_rw [xi_eq_native S h]
  exact W.band_src _ x hx (coeFn_actIn S h W hx)

omit [Fintype ι] in
/-- The active field is the complexified real field `u_i = G φ_i`. -/
theorem actField_eq {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    S.actField κc i x = complexL2 (LTFixedRank.resolvent 0 (Real.exp x)
      (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i))) := by
  rw [BandSites.actField, actSrc_eq S h W hx, freeResC_exp_complexL2]

omit [Fintype ι] in
theorem reL2_actField {x : ℝ} (hx : |x - Real.log (pole (S.C i + S.σ i) / S.κ)| < κc.ρ) :
    reL2 (S.actField κc i x) = LTFixedRank.resolvent 0 (Real.exp x)
      (bddMulL2 (fun y => Real.sqrt (S.bs (S.Y i) y)) (S.actIn κc x i)) := by
  rw [actField_eq S h W hx, ElimReal.reL2_complexL2]

end Site

/-! ### Complexified real vectors -/

section Complexified

theorem smul_complexL2 (r : ℝ) (v : L2) : (r : ℂ) • complexL2 v = complexL2 (r • v) := by
  rw [Complex.coe_smul, map_smul]
  rfl

theorem siteMeanC_complexL2 (W : Plane → ℝ) (v : L2) :
    siteMeanC W (complexL2 v) = ((∫ y, v y ∂siteMeasure W : ℝ) : ℂ) := by
  rw [siteMeanC, ← integral_complex_ofReal]
  exact integral_congr_ae
    ((withDensity_absolutelyContinuous _ _).ae_le (LTFixedRank.coeFn_complexL2 v))

theorem memLp_sqrt_dens {W : Plane → ℝ} (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hWi : Integrable W) (hm : 0 < mass W) :
    MemLp (fun y => Real.sqrt (dens W y)) 2 volume :=
  OneSiteGaps.memLp_sqrt (OneSiteGaps.measurable_dens hW) (dens_nonneg hW0 hm)
    (hWi.div_const _)

theorem sqrtDensC_eq {W : Plane → ℝ} (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hWi : Integrable W) (hm : 0 < mass W) :
    sqrtDensC W = complexL2 (toL2Fun fun y => Real.sqrt (dens W y)) := by
  have h := memLp_sqrt_dens hW hW0 hWi hm
  rw [sqrtDensC, toL2CFun_ofReal h, LTFixedRank.toL2Fun, dite_eq_left_of_eq_true (eq_true h)]

theorem dens_le {W : Plane → ℝ} {B : ℝ} (hWB : ∀ y, W y ≤ B) (hm : 0 < mass W) (y : Plane) :
    dens W y ≤ B / mass W :=
  div_le_div_of_nonneg_right (hWB y) hm.le

end Complexified

/-! ### The columns `N` and `P` -/

section Columns

open Classical in
/-- The real column `N_ji` of a field `u`: `2π(√μ_j u − (∫ u dμ_j)√μ_j)`, zero for `j = i`. -/
def nColR (j i : ι) (u : L2) : L2 :=
  if j = i then 0 else (2 * Real.pi) •
    (bddMulL2 (fun y => Real.sqrt (dens (S.bs (S.Y j)) y)) u -
      (∫ y, u y ∂siteMeasure (S.bs (S.Y j))) • toL2Fun fun y => Real.sqrt (dens (S.bs (S.Y j)) y))

/-- The real column `P_ji` of a field `u`: `2π √μ_j u`. -/
def pColR (j : ι) (u : L2) : L2 :=
  (2 * Real.pi) • bddMulL2 (fun y => Real.sqrt (dens (S.bs (S.Y j)) y)) u

/-- The properties of a band well used for its columns. -/
structure WellOK (W : Plane → ℝ) : Prop where
  meas : Measurable W
  nonneg : ∀ y, 0 ≤ W y
  bdd : ∃ B, ∀ y, W y ≤ B
  integrable : Integrable W
  mass_pos : 0 < mass W

theorem WellOK.dens_bdd {W : Plane → ℝ} (hW : WellOK W) : ∃ B, ∀ y, dens W y ≤ B := by
  obtain ⟨B, hB⟩ := hW.bdd
  exact ⟨B / mass W, dens_le hB hW.mass_pos⟩

omit [Fintype ι] in
theorem nCol_eq {j i : ι} (hj : WellOK (S.bs (S.Y j))) {z : ℂ} {u : L2}
    (hu : S.actField κc i z = complexL2 u) :
    S.nCol κc j i z = complexL2 (nColR S j i u) := by
  rw [BandSites.nCol, nColR]
  split_ifs with hji
  · rw [map_zero]
  · rw [hu, FastRes.sqrtMulC_complexL2 (OneSiteGaps.measurable_dens hj.meas) hj.dens_bdd,
      siteMeanC_complexL2, sqrtDensC_eq hj.meas hj.nonneg hj.integrable hj.mass_pos,
      smul_complexL2, ← map_sub, smul_complexL2]

omit [Fintype ι] in
theorem pCol_eq {j i : ι} (hj : WellOK (S.bs (S.Y j))) {z : ℂ} {u : L2}
    (hu : S.actField κc i z = complexL2 u) :
    S.pCol κc j i z = complexL2 (pColR S j u) := by
  rw [BandSites.pCol, pColR, hu,
    FastRes.sqrtMulC_complexL2 (OneSiteGaps.measurable_dens hj.meas) hj.dens_bdd, smul_complexL2]

omit [Fintype ι] in
theorem NtN_re (hA : ∀ j ∈ S.active, WellOK (S.bs (S.Y j))) {x : ℝ} {u : Fin S.nAct → L2}
    (hu : ∀ k, S.actField κc (S.site k) x = complexL2 (u k)) (k l : Fin S.nAct) :
    (S.NtN κc x k l).re =
      ∑ j ∈ S.active, ⟪nColR S j (S.site k) (u k), nColR S j (S.site l) (u l)⟫_ℝ := by
  rw [BandSites.NtN, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Complex.conj_ofReal, nCol_eq S (hA j hj) (hu k), nCol_eq S (hA j hj) (hu l),
    ElimReal.inner_complexL2_complexL2, Complex.ofReal_re]

omit [Fintype ι] in
theorem PtP_re (hS : ∀ j ∈ S.slow, WellOK (S.bs (S.Y j))) {x : ℝ} {u : Fin S.nAct → L2}
    (hu : ∀ k, S.actField κc (S.site k) x = complexL2 (u k)) (k l : Fin S.nAct) :
    (S.PtP κc x k l).re = ∑ j ∈ S.slow, ⟪pColR S j (u k), pColR S j (u l)⟫_ℝ := by
  rw [BandSites.PtP, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Complex.conj_ofReal, pCol_eq S (hS j hj) (hu k), pCol_eq S (hS j hj) (hu l),
    ElimReal.inner_complexL2_complexL2, Complex.ofReal_re]

omit [Fintype ι] in
/-- A sum of Gram matrices is the sum of the squared norms of the combinations. -/
theorem quad_sum_inner {N : ℕ} (s : Finset ι) (c : Fin N → ℝ) (v : ι → Fin N → L2) :
    ∑ k, ∑ l, c k * (∑ j ∈ s, ⟪v j k, v j l⟫_ℝ) * c l = ∑ j ∈ s, ‖∑ k, c k • v j k‖ ^ 2 := by
  have hn : ∀ j, ‖∑ k, c k • v j k‖ ^ 2 = ∑ k, ∑ l, c k * c l * ⟪v j k, v j l⟫_ℝ := by
    intro j
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hn]
  symm
  refine (Finset.sum_comm (s := s) (t := Finset.univ)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine (Finset.sum_comm (s := s) (t := Finset.univ)).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Columns

/-! ### The matrix entries and the fields on the real axis -/

section Matrix

/-- The properties of the weight `q` used for `G_{k,q}`. -/
structure WeightOK (q : Plane → ℝ) : Prop where
  meas : Measurable q
  nonneg : ∀ y, 0 ≤ q y
  bdd : ∃ B, ∀ y, q y ≤ B

theorem WeightOK.abs_bdd {q : Plane → ℝ} (hq : WeightOK q) : ∃ B, ∀ y, |q y| ≤ B := by
  obtain ⟨B, hB⟩ := hq.bdd
  exact ⟨B, fun y => by rw [abs_of_nonneg (hq.nonneg y)]; exact hB y⟩

variable {x : ℝ} {φ : Fin S.nAct → L2}

omit [Fintype ι] in
theorem Qm_re (hφ : ∀ k, S.actSrc κc (S.site k) x = complexL2 (φ k)) (k l : Fin S.nAct) :
    (S.Qm κc x k l).re = if k = l then 0 else
      2 * Real.pi * ⟪φ k, LTFixedRank.resolvent 0 (Real.exp x) (φ l)⟫_ℝ := by
  rw [BandSites.Qm, Matrix.of_apply]
  split_ifs with hkl
  · exact Complex.zero_re
  · rw [Complex.conj_ofReal, hφ k, hφ l, freeResC_exp_complexL2,
      ElimReal.inner_complexL2_complexL2, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [Fintype ι] in
theorem Fm_re (hq : WeightOK S.qb) (lam : ℝ)
    (hφ : ∀ k, S.actSrc κc (S.site k) x = complexL2 (φ k)) (k l : Fin S.nAct) :
    (S.Fm lam κc x k l).re = lam * (⟪φ k, LTFixedRank.resolvent 0 (Real.exp x) (φ l)⟫_ℝ -
      ⟪φ k, FastRes.fastResR (Real.exp x) S.qb (φ l)⟫_ℝ) := by
  rw [BandSites.Fm, Matrix.of_apply, Complex.conj_ofReal, hφ k, hφ l,
    sub_apply, freeResC_exp_complexL2,
    FastRes.fastResC_complexL2 hq.meas hq.nonneg hq.bdd, ← map_sub,
    ElimReal.inner_complexL2_complexL2, ← Complex.ofReal_mul, Complex.ofReal_re, inner_sub_right]

theorem reL2_field (hq : WeightOK S.qb) (lam : ℝ)
    (hφ : ∀ k, S.actSrc κc (S.site k) x = complexL2 (φ k)) (k : Fin S.nAct) :
    reL2 ((S.bandData lam κc).field k x) =
      LTFixedRank.resolvent 0 (Real.exp x) (φ k) -
        lam • (LTFixedRank.resolvent 0 (Real.exp x) (φ k) -
          FastRes.fastResR (Real.exp x) S.qb (φ k)) := by
  change reL2 (freeResC _ (S.lamSrc lam κc (S.site k) x)) = _
  rw [BandSites.lamSrc, hφ k, FastRes.fastResC_complexL2 hq.meas hq.nonneg hq.bdd,
    FastRes.mulL2C_complexL2 hq.meas hq.abs_bdd, smul_complexL2, ← map_sub,
    freeResC_exp_complexL2, ElimReal.reL2_complexL2, map_sub, map_smul,
    FastRes.resolvent_mul_fastResR hq.meas hq.nonneg hq.bdd (Real.exp_pos x)]

theorem M₀_re (lam : ℝ) (κc : BandConsts) (x : ℝ) (k l : Fin S.nAct) :
    ((S.bandData lam κc).M₀ x).map Complex.re k l =
      (if k = l then Real.log (S.pl (S.site k) / S.κ) - x else 0) + (S.Qm κc x k l).re -
        2 * Real.pi * (S.Fm lam κc x k l).re +
        κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) * (S.UtU κc x k l).re +
        κc.CJ * (S.NtN κc x k l).re + κc.CJ / Scales.d₀' S.g * (S.PtP κc x k l).re +
        κc.CI * (if k = l then S.innerW (S.site k) else 0) := by
  have hJ : (S.bandData lam κc).J₀ = S.J₀m lam κc := rfl
  have hQ : (S.bandData lam κc).Q = S.Qm κc := rfl
  have hz : (S.bandData lam κc).zm = fun k => Real.log (S.pl (S.site k) / S.κ) := rfl
  rw [RealFormData.M₀, hJ, hQ, hz]
  simp only [Matrix.map_apply, Matrix.add_apply, markDiag, Matrix.diagonal_apply,
    BandSites.J₀m, Matrix.smul_apply, smul_eq_mul, Complex.add_re]
  rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  split_ifs with hkl
  · simp only [Complex.sub_re, Complex.ofReal_re]
    ring
  · simp only [Complex.zero_re]
    ring

end Matrix

end LTSmallExp.Comparison.BandGaps
