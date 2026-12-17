import LTSmallExp.Comparison.Reduction.BandSmallSites
import LTSmallExp.Comparison.Reduction.ResDomination
import LTSmallExp.Comparison.Reduction.BandKernel

/-!
# Section 9: the norms of `Q`, `NᵀN` and `PᵀP` on a band

On the band rectangle `s = e^{2z}` lies in the sector `|Im s| < Re s`, where
`|G(s)H| ≤ G_u|H|` pointwise with the real momentum `u = √(Re s − |Im s|)`
(`ofReal_norm_freeResC_le`). With `|f_i(z)| ≤ C_ξ μ̂_i` on the site disks this bounds

* `|Q_kl| ≤ 2πC_ξ² ∫ μ̂_k G_u μ̂_l` (`k ≠ l`),
* `|N_ji| ≤ 2π(‖√μ̂_j u_i‖ + |∫u_i dμ̂_j|) ≤ 2πC_ξ(√B₄ + B₃)` when `∫ μ̂_j (G_uμ̂_i)² ≤ B₄` and
  `∫ μ̂_j G_uμ̂_i ≤ B₃`,
* `|(PᵀP)_kl| ≤ 4π²C_ξ² ∫ (Σ_{j slow} μ̂_j) G_uμ̂_k G_uμ̂_l`.

The Schur test then bounds the spectral norms by the row sums: for `Q` and `NᵀN` the entries
decay exponentially in the distances of `R`-separated centers (packing sums); for `PᵀP` the row
sum is `4π²C_ξ² ∫ (Σ_j μ̂_j) G_uμ̂_k Σ_l G_uμ̂_l`, which is small when the slow densities split
into cores far from the active centers and a small total tail (`lintegral_slow_pot_le`).
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C freeKernel)
open BandKernel (Conc pot)

namespace BandSmall

/-- The real momentum `u(z) = √(Re s − |Im s|)`, `s = e^{2z}`, whose resolvent dominates
`G(e^{2z})`. -/
def uMom (z : ℂ) : ℝ := Real.sqrt ((Complex.exp (2 * z)).re - |(Complex.exp (2 * z)).im|)

theorem exp_two_mul_conj (z : ℂ) : Complex.exp (2 * conj z) = conj (Complex.exp (2 * z)) := by
  rw [← Complex.exp_conj, map_mul, map_ofNat]

theorem uMom_conj (z : ℂ) : uMom (conj z) = uMom z := by
  unfold uMom
  rw [exp_two_mul_conj, Complex.conj_re, Complex.conj_im, abs_neg]

/-! ### Packing sums -/

theorem sum_exp_le_of_sep {α : Type*} (T : Finset α) (x : α → Plane) (c : Plane) {ρ R b : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ρ ≤ dist (x i) (x j))
    (hfar : ∀ j ∈ T, R ≤ dist (x j) c) :
    ∑ j ∈ T, Real.exp (-(dist (x j) c / b)) ≤
      Real.exp (-(R / (2 * b))) * (18 * (1 + 2 * b / ρ) ^ 3) := by
  have h1 := Local.Schur.CoresAux.sum_exp_neg_dist_le T x c hρ
    (by positivity : (0 : ℝ) < 1 / (2 * b)) hsep
  have e : 1 / (1 / (2 * b) * ρ) = 2 * b / ρ := by field_simp
  rw [e] at h1
  calc ∑ j ∈ T, Real.exp (-(dist (x j) c / b))
      ≤ ∑ j ∈ T, Real.exp (-(R / (2 * b))) * Real.exp (-(1 / (2 * b) * dist (x j) c)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 : R / (2 * b) ≤ dist (x j) c / (2 * b) :=
          div_le_div_of_nonneg_right (hfar j hj) (by positivity)
        have e2 : dist (x j) c / b = dist (x j) c / (2 * b) + dist (x j) c / (2 * b) := by
          field_simp; ring
        have e3 : 1 / (2 * b) * dist (x j) c = dist (x j) c / (2 * b) := by ring
        rw [e2, e3]
        linarith
    _ = Real.exp (-(R / (2 * b))) * ∑ j ∈ T, Real.exp (-(1 / (2 * b) * dist (x j) c)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- A point of a nonempty set within distance `1` of its infimal distance to `c`. -/
theorem exists_near_point {P : Plane → Prop} (hP : ∃ y, P y) (c : Plane) :
    ∃ y₀, P y₀ ∧ ∀ y, P y → dist y₀ c - 1 ≤ dist y c := by
  classical
  have hex : ∃ n : ℕ, ∃ y, P y ∧ dist y c < n := by
    obtain ⟨y, hy⟩ := hP
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y c)
    exact ⟨n, y, hy, hn⟩
  obtain ⟨y₀, hy₀, hlt⟩ := Nat.find_spec hex
  refine ⟨y₀, hy₀, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hn0 : 1 ≤ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, Nat.cast_zero] at hlt
      exact absurd hlt (not_lt.2 dist_nonneg)
    · exact h0
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  refine hmin ⟨y, hy, ?_⟩
  rw [Nat.cast_sub hn0, Nat.cast_one]
  linarith

/-! ### Entries in the units of the band -/

section Entries

variable {ι : Type*} (S : BandSites ι) {κc : BandConsts}

theorem ae_norm_actSrc_le (h : S.VecHyp κc) {i : ι} (hY : ∀ y, 0 ≤ dens (S.bs (S.Y i)) y)
    {z : ℂ} (hz : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ) :
    ∀ᵐ y, ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤ κc.Cξ * dens (S.bs (S.Y i)) y := by
  rw [S.actSrc_eq h]
  exact ae_norm_toL2CFun_src_le (S.bandVec h i) hz hY

theorem pot_const_mul (u c : ℝ) (hc : 0 ≤ c) (μ : Plane → ℝ) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * (c * μ y)) =
      ENNReal.ofReal c * pot u μ x := by
  rw [pot, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  ring

theorem ae_actField_le (h : S.VecHyp κc) {i : ι} (hY : ∀ y, 0 ≤ dens (S.bs (S.Y i)) y)
    (hm : Measurable (dens (S.bs (S.Y i)))) (hC : 0 ≤ κc.Cξ) {z : ℂ}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ)
    (hs : |(Complex.exp (2 * z)).im| < (Complex.exp (2 * z)).re) :
    ∀ᵐ x, ENNReal.ofReal ‖(S.actField κc i z : Plane → ℂ) x‖ ≤
      ENNReal.ofReal κc.Cξ * pot (uMom z) (dens (S.bs (S.Y i))) x := by
  have hd := ofReal_norm_freeResC_le hs (S.actSrc κc i z)
    (h := fun y => κc.Cξ * dens (S.bs (S.Y i)) y) (hm.const_mul _)
    (fun y => mul_nonneg hC (hY y)) (ae_norm_actSrc_le S h hY hz)
  filter_upwards [hd] with x hx
  exact hx.trans (le_of_eq (pot_const_mul _ _ hC _ x))

/-- `|Q_kl| ≤ 2πC_ξ² ∫ μ̂_k G_u μ̂_l` for `k ≠ l`. -/
theorem ofReal_norm_Qm_le (h : S.VecHyp κc) (hY : ∀ i y, 0 ≤ dens (S.bs (S.Y i)) y)
    (hm : ∀ i, Measurable (dens (S.bs (S.Y i)))) (hC : 0 ≤ κc.Cξ) {z : ℂ}
    (hs : |(Complex.exp (2 * z)).im| < (Complex.exp (2 * z)).re) {k l : Fin S.nAct}
    (hkl : k ≠ l) (hk : conj z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hl : z ∈ siteDisk (S.bs (S.Y (S.site l))) κc.ρ) :
    ENNReal.ofReal ‖S.Qm κc z k l‖ ≤ ENNReal.ofReal (2 * Real.pi * κc.Cξ ^ 2) *
      ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y (S.site k))) x) *
        pot (uMom z) (dens (S.bs (S.Y (S.site l)))) x := by
  rw [BandSites.Qm, Matrix.of_apply, ite_eq_right hkl, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hA := ofReal_norm_inner_freeResC_le hs (S.actSrc κc (S.site k) (conj z))
    (S.actSrc κc (S.site l) z) (f := fun y => κc.Cξ * dens (S.bs (S.Y (S.site k))) y)
    (h := fun y => κc.Cξ * dens (S.bs (S.Y (S.site l))) y) ((hm _).const_mul _)
    (fun y => mul_nonneg hC (hY _ y)) (ae_norm_actSrc_le S h (hY _) hk) ((hm _).const_mul _)
    (fun y => mul_nonneg hC (hY _ y)) (ae_norm_actSrc_le S h (hY _) hl)
  have e : ∫⁻ x, ENNReal.ofReal (κc.Cξ * dens (S.bs (S.Y (S.site k))) x) *
        ∫⁻ y, ENNReal.ofReal (freeKernel (uMom z) (x - y) *
          (κc.Cξ * dens (S.bs (S.Y (S.site l))) y)) =
      ENNReal.ofReal (κc.Cξ ^ 2) * ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y (S.site k))) x) *
        pot (uMom z) (dens (S.bs (S.Y (S.site l)))) x := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [pot_const_mul _ _ hC, ENNReal.ofReal_mul hC, sq, ENNReal.ofReal_mul hC]
    ring
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA.trans (le_of_eq e)) zero_le

/-- `|N_ji| ≤ 2πC_ξ(√B₄ + B₃)` from `∫ μ̂_j (G_uμ̂_i)² ≤ B₄` and `∫ μ̂_j G_uμ̂_i ≤ B₃`. -/
theorem norm_nCol_le (h : S.VecHyp κc) (hY : ∀ i y, 0 ≤ dens (S.bs (S.Y i)) y)
    (hm : ∀ i, Measurable (dens (S.bs (S.Y i)))) (hW : ∀ i y, 0 ≤ S.bs (S.Y i) y)
    (hWm : ∀ i, Measurable (S.bs (S.Y i))) (hC : 0 ≤ κc.Cξ) {z : ℂ}
    (hs : |(Complex.exp (2 * z)).im| < (Complex.exp (2 * z)).re) {j i : ι}
    (hz : z ∈ siteDisk (S.bs (S.Y i)) κc.ρ) {B₃ B₄ : ℝ} (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄)
    (h3 : ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y j)) x) * pot (uMom z) (dens (S.bs (S.Y i))) x ≤
      ENNReal.ofReal B₃)
    (h4 : ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y j)) x) *
      pot (uMom z) (dens (S.bs (S.Y i))) x ^ 2 ≤ ENNReal.ofReal B₄) :
    ‖S.nCol κc j i z‖ ≤ 2 * Real.pi * κc.Cξ * (Real.sqrt B₄ + B₃) := by
  classical
  unfold BandSites.nCol
  split_ifs with hji
  · rw [norm_zero]; positivity
  set u := S.actField κc i z with hu
  set W := S.bs (S.Y j) with hW_def
  have hae := ae_actField_le S h (hY i) (hm i) hC hz hs
  -- the multiplication part
  have ha : ‖sqrtMulC (dens W) u‖ ≤ κc.Cξ * Real.sqrt B₄ := by
    have h1 := ofReal_norm_sqrtMulC_sq_le (hY j) u
    have h2 : ∫⁻ y, ENNReal.ofReal (dens W y) * ENNReal.ofReal (‖(u : Plane → ℂ) y‖ ^ 2) ≤
        ENNReal.ofReal (κc.Cξ ^ 2 * B₄) := by
      calc ∫⁻ y, ENNReal.ofReal (dens W y) * ENNReal.ofReal (‖(u : Plane → ℂ) y‖ ^ 2)
          ≤ ∫⁻ y, ENNReal.ofReal (κc.Cξ ^ 2) * (ENNReal.ofReal (dens W y) *
              pot (uMom z) (dens (S.bs (S.Y i))) y ^ 2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with y hy
            rw [ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow hC]
            calc ENNReal.ofReal (dens W y) * ENNReal.ofReal ‖(u : Plane → ℂ) y‖ ^ 2
                ≤ ENNReal.ofReal (dens W y) *
                    (ENNReal.ofReal κc.Cξ * pot (uMom z) (dens (S.bs (S.Y i))) y) ^ 2 := by
                  gcongr
              _ = _ := by ring
        _ = ENNReal.ofReal (κc.Cξ ^ 2) * ∫⁻ y, ENNReal.ofReal (dens W y) *
              pot (uMom z) (dens (S.bs (S.Y i))) y ^ 2 :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (κc.Cξ ^ 2) * ENNReal.ofReal B₄ := by gcongr
        _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
    have h3' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h2)
    calc ‖sqrtMulC (dens W) u‖ = Real.sqrt (‖sqrtMulC (dens W) u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (κc.Cξ ^ 2 * B₄) := Real.sqrt_le_sqrt h3'
      _ = κc.Cξ * Real.sqrt B₄ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  -- the mean part
  have hmn : ‖siteMeanC W u‖ ≤ κc.Cξ * B₃ := by
    have h1 := ofReal_norm_siteMeanC_le (hWm j) u
    have h2 : ∫⁻ y, ENNReal.ofReal (dens W y) * ENNReal.ofReal ‖(u : Plane → ℂ) y‖ ≤
        ENNReal.ofReal (κc.Cξ * B₃) := by
      calc ∫⁻ y, ENNReal.ofReal (dens W y) * ENNReal.ofReal ‖(u : Plane → ℂ) y‖
          ≤ ∫⁻ y, ENNReal.ofReal κc.Cξ * (ENNReal.ofReal (dens W y) *
              pot (uMom z) (dens (S.bs (S.Y i))) y) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with y hy
            calc ENNReal.ofReal (dens W y) * ENNReal.ofReal ‖(u : Plane → ℂ) y‖
                ≤ ENNReal.ofReal (dens W y) *
                    (ENNReal.ofReal κc.Cξ * pot (uMom z) (dens (S.bs (S.Y i))) y) := by
                  gcongr
              _ = _ := by ring
        _ = ENNReal.ofReal κc.Cξ * ∫⁻ y, ENNReal.ofReal (dens W y) *
              pot (uMom z) (dens (S.bs (S.Y i))) y :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal κc.Cξ * ENNReal.ofReal B₃ := by gcongr
        _ = _ := (ENNReal.ofReal_mul hC).symm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h2)
  have hb := norm_sqrtDensC_le (hW j)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 2 * Real.pi * ‖sqrtMulC (dens W) u - siteMeanC W u • sqrtDensC W‖
      ≤ 2 * Real.pi * (‖sqrtMulC (dens W) u‖ + ‖siteMeanC W u‖ * ‖sqrtDensC W‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (by rw [norm_smul])
    _ ≤ 2 * Real.pi * (κc.Cξ * Real.sqrt B₄ + κc.Cξ * B₃ * 1) := by
        gcongr
    _ = 2 * Real.pi * κc.Cξ * (Real.sqrt B₄ + B₃) := by ring

/-- `|(PᵀP)_kl| ≤ 4π²C_ξ² ∫ (Σ_{j slow} μ̂_j) G_uμ̂_k G_uμ̂_l`. -/
theorem ofReal_norm_PtP_le (h : S.VecHyp κc) (hY : ∀ i y, 0 ≤ dens (S.bs (S.Y i)) y)
    (hm : ∀ i, Measurable (dens (S.bs (S.Y i)))) (hC : 0 ≤ κc.Cξ) {z : ℂ}
    (hs : |(Complex.exp (2 * z)).im| < (Complex.exp (2 * z)).re) {k l : Fin S.nAct}
    (hk : conj z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ)
    (hl : z ∈ siteDisk (S.bs (S.Y (S.site l))) κc.ρ) :
    ENNReal.ofReal ‖S.PtP κc z k l‖ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * κc.Cξ ^ 2) *
      ∫⁻ x, (∑ j ∈ S.slow, ENNReal.ofReal (dens (S.bs (S.Y j)) x)) *
        (pot (uMom z) (dens (S.bs (S.Y (S.site k)))) x *
          pot (uMom z) (dens (S.bs (S.Y (S.site l)))) x) := by
  have hs' : |(Complex.exp (2 * conj z)).im| < (Complex.exp (2 * conj z)).re := by
    rw [exp_two_mul_conj, Complex.conj_re, Complex.conj_im, abs_neg]; exact hs
  have haek := ae_actField_le S h (hY _) (hm _) hC hk hs'
  have hael := ae_actField_le S h (hY _) (hm _) hC hl hs
  rw [uMom_conj] at haek
  set Pk := pot (uMom z) (dens (S.bs (S.Y (S.site k)))) with hPk
  set Pl := pot (uMom z) (dens (S.bs (S.Y (S.site l)))) with hPl
  have hPm : Measurable fun x => Pk x * Pl x :=
    (BandKernel.measurable_pot _ (hm _)).mul (BandKernel.measurable_pot _ (hm _))
  have hterm : ∀ j ∈ S.slow, ENNReal.ofReal ‖⟪S.pCol κc j (S.site k) (conj z),
      S.pCol κc j (S.site l) z⟫_ℂ‖ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * κc.Cξ ^ 2) *
        ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y j)) x) * (Pk x * Pl x) := by
    intro j _
    rw [BandSites.pCol, BandSites.pCol, inner_smul_left, inner_smul_right, ← mul_assoc,
      norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h1 := ofReal_norm_inner_sqrtMulC_le (hY j) (S.actField κc (S.site k) (conj z))
      (S.actField κc (S.site l) z)
    have h2 : ∫⁻ y, ENNReal.ofReal (dens (S.bs (S.Y j)) y) *
        (ENNReal.ofReal ‖(S.actField κc (S.site k) (conj z) : Plane → ℂ) y‖ *
          ENNReal.ofReal ‖(S.actField κc (S.site l) z : Plane → ℂ) y‖) ≤
        ENNReal.ofReal (κc.Cξ ^ 2) * ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y j)) x) *
          (Pk x * Pl x) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [haek, hael] with y hyk hyl
      calc ENNReal.ofReal (dens (S.bs (S.Y j)) y) *
            (ENNReal.ofReal ‖(S.actField κc (S.site k) (conj z) : Plane → ℂ) y‖ *
              ENNReal.ofReal ‖(S.actField κc (S.site l) z : Plane → ℂ) y‖)
          ≤ ENNReal.ofReal (dens (S.bs (S.Y j)) y) *
            ((ENNReal.ofReal κc.Cξ * Pk y) * (ENNReal.ofReal κc.Cξ * Pl y)) := by
            gcongr
        _ = _ := by rw [sq, ENNReal.ofReal_mul hC]; ring
    have e : ENNReal.ofReal (2 * Real.pi * (2 * Real.pi) * ‖⟪sqrtMulC (dens (S.bs (S.Y j)))
        (S.actField κc (S.site k) (conj z)), sqrtMulC (dens (S.bs (S.Y j)))
          (S.actField κc (S.site l) z)⟫_ℂ‖) = ENNReal.ofReal (4 * Real.pi ^ 2) *
        ENNReal.ofReal ‖⟪sqrtMulC (dens (S.bs (S.Y j)))
        (S.actField κc (S.site k) (conj z)), sqrtMulC (dens (S.bs (S.Y j)))
          (S.actField κc (S.site l) z)⟫_ℂ‖ := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [e, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) zero_le
  rw [BandSites.PtP, Matrix.of_apply]
  calc ENNReal.ofReal ‖∑ j ∈ S.slow, ⟪S.pCol κc j (S.site k) (conj z),
        S.pCol κc j (S.site l) z⟫_ℂ‖
      ≤ ∑ j ∈ S.slow, ENNReal.ofReal ‖⟪S.pCol κc j (S.site k) (conj z),
          S.pCol κc j (S.site l) z⟫_ℂ‖ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ j ∈ S.slow, ENNReal.ofReal (4 * Real.pi ^ 2 * κc.Cξ ^ 2) *
          ∫⁻ x, ENNReal.ofReal (dens (S.bs (S.Y j)) x) * (Pk x * Pl x) :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← lintegral_finsetSum (f := fun j x => ENNReal.ofReal (dens (S.bs (S.Y j)) x) *
          (Pk x * Pl x)) _ fun j _ => (hm j).ennreal_ofReal.mul hPm]
        refine lintegral_congr fun x => ?_
        rw [Finset.sum_mul]

end Entries

end BandSmall

end LTSmallExp.Comparison
