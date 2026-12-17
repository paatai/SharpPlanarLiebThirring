import LTSmallExp.Comparison.Reduction.BandOffsumPOps

/-!
# Section 10: (offsum), the slow receivers: the band term of one band (lines 1737–1775)

Let `ℓ_k ≥ 0` bound the active field `|u_k(z)(κy)|` on the supports of the slow densities `μ_j`
(physical `y`) for `z` in the closed rectangle `|Re z|, |Im z| ≤ 7d/10`, which contains the
band rectangle and the marks `|z_k| ≤ 11d/20`. If `Σ_k ℓ_k ≤ E₁` on the slow supports,
`Σ_{j slow} ∫ μ_j ℓ_k ≤ E₂` for every active `k` and `4π² E₁E₂ ≤ 1`, then (Cauchy–Schwarz with the
weights `ℓ_k`) the synthesis maps of the slow columns have norm at most one, and the band term
of `PᵀP` is at most `3H`, `H = Σ_k Σ_{j slow} 4π² ∫ μ_j ℓ_k²` (`BandSites.SlowEnvHyp.offP_le`).

For sites whose slow supports are far from the active centers, (F1) gives the envelope
`ℓ_k(y) = C' L(e^{−d} κ|y − x_k|)` (`Re e^z ≥ e^{−d}`): `BandSites.SlowBandHyp.offP_le`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

/-- The closed rectangle `|Re z|, |Im z| ≤ 7d/10`. -/
def closedRect (d : ℝ) : Set ℂ := {z | |z.re| ≤ 7 / 10 * d ∧ |z.im| ≤ 7 / 10 * d}

theorem bandRect_subset_closedRect (d : ℝ) : bandRect d ⊆ closedRect d :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem conj_mem_closedRect {d : ℝ} {z : ℂ} (hz : z ∈ closedRect d) : conj z ∈ closedRect d := by
  refine ⟨?_, ?_⟩
  · rw [Complex.conj_re]; exact hz.1
  · rw [Complex.conj_im, abs_neg]; exact hz.2

theorem ofReal_mem_closedRect {d x : ℝ} (hd : 0 ≤ d) (hx : |x| ≤ 11 / 20 * d) :
    (x : ℂ) ∈ closedRect d := by
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_re]; linarith
  · rw [Complex.ofReal_im, abs_zero]; positivity

namespace BandSites

variable {ι : Type*} (S : BandSites ι) {κc : BandConsts}

/-- **The band term of `PᵀP` from column bounds** (lines 1737–1775): if the synthesis maps of the
slow columns have norm at most `a` and `Σ_{j slow} ‖P_{jk}(z)‖² ≤ h_k` on the closed rectangle,
then `sup_z ‖PᵀP(z)‖^{3/2}_{𝔖_{3/2}} + Σ_{|z_k| ≤ 11d/20} |(PᵀP)_kk(z_k)| ≤ (2a + 1) Σ_k h_k`. -/
theorem offP_le_of_colBounds {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (h : Fin S.nAct → ℝ)
    (hop : ∀ z ∈ closedRect d, ∀ c : Fin S.nAct → ℂ,
      ∑ j ∈ S.slow, ‖∑ k, c k • S.pCol κc j (S.site k) z‖ ^ 2 ≤ a ^ 2 * ∑ k, ‖c k‖ ^ 2)
    (hcol : ∀ z ∈ closedRect d, ∀ k, ∑ j ∈ S.slow, ‖S.pCol κc j (S.site k) z‖ ^ 2 ≤ h k) :
    (⨆ z ∈ bandRect d, ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z))) +
      ∑ k ∈ Finset.univ.filter (fun k => |S.zmk k| ≤ 11 / 20 * d),
        ENNReal.ofReal ‖S.PtP κc (S.zmk k) k k‖ ≤ ENNReal.ofReal ((2 * a + 1) * ∑ k, h k) := by
  have h0 : (0 : ℂ) ∈ closedRect d := ⟨by simp; positivity, by simp; positivity⟩
  have hh : ∀ k, 0 ≤ h k := fun k =>
    (Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hcol 0 h0 k)
  have hH : 0 ≤ ∑ k, h k := Finset.sum_nonneg fun k _ => hh k
  have h1 : (⨆ z ∈ bandRect d, ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z))) ≤
      ENNReal.ofReal (2 * (a * ∑ k, h k)) := by
    refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal ?_
    have hz' := bandRect_subset_closedRect d hz
    have hset : ∀ z' ∈ ({z, conj z} : Set ℂ), z' ∈ closedRect d := by
      rintro z' (rfl | rfl)
      · exact hz'
      · exact conj_mem_closedRect hz'
    exact S.schattenPow_PtP_le κc z ha (fun z' hz'' c => hop z' (hset z' hz'') c)
      (fun z' hz'' => Finset.sum_le_sum fun k _ => hcol z' (hset z' hz'') k)
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => |S.zmk k| ≤ 11 / 20 * d),
      ENNReal.ofReal ‖S.PtP κc (S.zmk k) k k‖ ≤ ENNReal.ofReal (∑ k, h k) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ k ∈ Finset.univ.filter (fun k => |S.zmk k| ≤ 11 / 20 * d), ‖S.PtP κc (S.zmk k) k k‖
        ≤ ∑ k ∈ Finset.univ.filter (fun k => |S.zmk k| ≤ 11 / 20 * d), h k := by
          refine Finset.sum_le_sum fun k hk => (S.norm_PtP_diag_le κc (S.zmk k) k).trans ?_
          exact hcol _ (ofReal_mem_closedRect hd (Finset.mem_filter.1 hk).2) k
      _ ≤ ∑ k, h k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hh k
  calc _ ≤ ENNReal.ofReal (2 * (a * ∑ k, h k)) + ENNReal.ofReal (∑ k, h k) := add_le_add h1 h2
    _ = ENNReal.ofReal ((2 * a + 1) * ∑ k, h k) := by
        rw [← ENNReal.ofReal_add (by positivity) hH]
        ring_nf

/-! ### An envelope of the active fields on the slow supports -/

/-- The envelope `H = Σ_k Σ_{j slow} 4π² ∫ μ_j ℓ_k²` of the slow columns. -/
def envH (ℓ : Fin S.nAct → Plane → ℝ) : ℝ :=
  ∑ k, ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 * ∫ y, dens (S.Y j) y * ℓ k y ^ 2

/-- The hypotheses of one band for the bound of its `PᵀP` term by an envelope `ℓ_k` of the
active fields `|u_k(z)(κy)|` on the supports of the slow densities `μ_j` (physical `y`). -/
structure SlowEnvHyp (κc : BandConsts) (d : ℝ) (ℓ : Fin S.nAct → Plane → ℝ) (E₁ E₂ : ℝ) :
    Prop where
  vec : S.VecHyp κc
  d_nonneg : 0 ≤ d
  im_lt : 7 / 10 * d < Real.pi / 4
  disk : ∀ k, ∀ z ∈ closedRect d, z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ
  dens_act : ∀ k, MemLp (dens (S.bs (S.Y (S.site k)))) 2
  dens_bs_meas : ∀ j ∈ S.slow, Measurable (dens (S.bs (S.Y j)))
  dens_bs_nonneg : ∀ j ∈ S.slow, ∀ y, 0 ≤ dens (S.bs (S.Y j)) y
  dens_nonneg : ∀ j ∈ S.slow, ∀ y, 0 ≤ dens (S.Y j) y
  dens_int : ∀ j ∈ S.slow, Integrable (dens (S.Y j))
  env_meas : ∀ k, Measurable (ℓ k)
  env_nonneg : ∀ k y, 0 ≤ ℓ k y
  env_bdd : ∀ k, ∃ b, ∀ y, ℓ k y ≤ b
  field_le : ∀ z ∈ closedRect d, ∀ k, ∀ j ∈ S.slow, ∀ y, dens (S.Y j) y ≠ 0 →
    ‖(S.bandVec vec (S.site k)).field z (S.κ • y)‖ ≤ ℓ k y
  E₁_nonneg : 0 ≤ E₁
  sum_env : ∀ j ∈ S.slow, ∀ y, dens (S.Y j) y ≠ 0 → ∑ k, ℓ k y ≤ E₁
  sum_recv : ∀ k, ∑ j ∈ S.slow, ∫ y, dens (S.Y j) y * ℓ k y ≤ E₂
  E_le : (2 * Real.pi) ^ 2 * (E₁ * E₂) ≤ 1

namespace SlowEnvHyp

variable {S} {d E₁ E₂ : ℝ} {ℓ : Fin S.nAct → Plane → ℝ} (hS : S.SlowEnvHyp κc d ℓ E₁ E₂)
include hS

theorem im_lt' {z : ℂ} (hz : z ∈ closedRect d) : |z.im| < Real.pi / 4 :=
  lt_of_le_of_lt hz.2 hS.im_lt

theorem norm_env_le (k : Fin S.nAct) : ∃ b, ∀ y, ‖ℓ k y‖ ≤ b := by
  obtain ⟨b, hb⟩ := hS.env_bdd k
  exact ⟨b, fun y => by rw [Real.norm_of_nonneg (hS.env_nonneg k y)]; exact hb y⟩

/-- `|Σ_k c_k u_k(z)(κy)|² ≤ E₁ Σ_k |c_k|² ℓ_k(y)` on the slow supports. -/
theorem integrand_le {z : ℂ} (hz : z ∈ closedRect d) (c : Fin S.nAct → ℂ) {j : ι}
    (hj : j ∈ S.slow) {y : Plane} (hy : dens (S.Y j) y ≠ 0) :
    ‖∑ k, c k * (S.bandVec hS.vec (S.site k)).field z (S.κ • y)‖ ^ 2 ≤
      E₁ * ∑ k, ‖c k‖ ^ 2 * ℓ k y := by
  have hℓ := hS.env_nonneg
  have h1 : ‖∑ k, c k * (S.bandVec hS.vec (S.site k)).field z (S.κ • y)‖ ≤
      ∑ k, ‖c k‖ * ℓ k y := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hS.field_le z hz k j hj y hy) (norm_nonneg _)
  have h2 : (∑ k, ‖c k‖ * ℓ k y) ^ 2 ≤ (∑ k, ‖c k‖ ^ 2 * ℓ k y) * ∑ k, ℓ k y :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => mul_nonneg (sq_nonneg _) (hℓ k y))
      (fun k _ => hℓ k y) (fun k _ => le_of_eq (by ring))
  have h3 := hS.sum_env j hj y hy
  calc ‖∑ k, c k * (S.bandVec hS.vec (S.site k)).field z (S.κ • y)‖ ^ 2
      ≤ (∑ k, ‖c k‖ * ℓ k y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ k, ‖c k‖ ^ 2 * ℓ k y) * ∑ k, ℓ k y := h2
    _ ≤ (∑ k, ‖c k‖ ^ 2 * ℓ k y) * E₁ :=
        mul_le_mul_of_nonneg_left h3
          (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hℓ k y))
    _ = E₁ * ∑ k, ‖c k‖ ^ 2 * ℓ k y := mul_comm _ _

theorem integrable_dens_mul {j : ι} (hj : j ∈ S.slow) {F : Plane → ℝ} (hF : Measurable F)
    {b : ℝ} (hb : ∀ y, ‖F y‖ ≤ b) : Integrable (fun y => dens (S.Y j) y * F y) :=
  (hS.dens_int j hj).mul_bdd hF.aestronglyMeasurable (Eventually.of_forall hb)

/-- `∫ μ_j F ≤ ∫ μ_j G` if `0 ≤ F ≤ G` on the support of `μ_j` and `G` is bounded. -/
theorem integral_dens_mul_le {j : ι} (hj : j ∈ S.slow) {F G : Plane → ℝ} (hF0 : ∀ y, 0 ≤ F y)
    (hGm : Measurable G) {b : ℝ} (hGb : ∀ y, ‖G y‖ ≤ b)
    (hFG : ∀ y, dens (S.Y j) y ≠ 0 → F y ≤ G y) :
    ∫ y, dens (S.Y j) y * F y ≤ ∫ y, dens (S.Y j) y * G y := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
    mul_nonneg (hS.dens_nonneg j hj y) (hF0 y)) (hS.integrable_dens_mul hj hGm hGb)
    (Eventually.of_forall fun y => ?_)
  by_cases hy : dens (S.Y j) y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (hFG y hy) (hS.dens_nonneg j hj y)

/-- **The synthesis maps of the slow columns have norm at most one**:
`Σ_j ‖Σ_k c_k P_{jk}(z)‖² ≤ Σ_k |c_k|²` on the closed rectangle. -/
theorem sum_norm_sum_pCol_sq_le {z : ℂ} (hz : z ∈ closedRect d) (c : Fin S.nAct → ℂ) :
    ∑ j ∈ S.slow, ‖∑ k, c k • S.pCol κc j (S.site k) z‖ ^ 2 ≤ 1 ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
  have hℓ := hS.env_nonneg
  choose b hb using hS.norm_env_le
  have hstep : ∀ j ∈ S.slow, ‖∑ k, c k • S.pCol κc j (S.site k) z‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * (E₁ * ∑ k, ‖c k‖ ^ 2 * ∫ y, dens (S.Y j) y * ℓ k y) := by
    intro j hj
    refine (S.norm_sum_pCol_sq_le hS.vec j c (hS.im_lt' hz) (fun k => hS.disk k z hz)
      hS.dens_act (hS.dens_bs_meas j hj) (hS.dens_bs_nonneg j hj)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hGm : Measurable fun y => E₁ * ∑ k, ‖c k‖ ^ 2 * ℓ k y := by
      have := Finset.measurable_sum (f := fun k y => ‖c k‖ ^ 2 * ℓ k y) Finset.univ
        fun k _ => measurable_const.mul (hS.env_meas k)
      exact this.const_mul E₁
    have hGb : ∀ y, ‖E₁ * ∑ k, ‖c k‖ ^ 2 * ℓ k y‖ ≤ E₁ * ∑ k, ‖c k‖ ^ 2 * b k := fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg hS.E₁_nonneg (Finset.sum_nonneg fun k _ =>
        mul_nonneg (sq_nonneg _) (hℓ k y)))]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ((Real.norm_of_nonneg (hℓ k y)).symm.le.trans (hb k y))
          (sq_nonneg _)) hS.E₁_nonneg
    refine (hS.integral_dens_mul_le hj (fun y => sq_nonneg _) hGm hGb
      (fun y hy => hS.integrand_le hz c hj hy)).trans (le_of_eq ?_)
    have hint : ∀ k, Integrable fun y => dens (S.Y j) y * ℓ k y := fun k =>
      hS.integrable_dens_mul hj (hS.env_meas k) (hb k)
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul (E₁ * ‖c k‖ ^ 2) |>.congr
      (Eventually.of_forall fun y => by simp only; ring)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  calc ∑ j ∈ S.slow, ‖∑ k, c k • S.pCol κc j (S.site k) z‖ ^ 2
      ≤ ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
          (E₁ * ∑ k, ‖c k‖ ^ 2 * ∫ y, dens (S.Y j) y * ℓ k y) :=
        Finset.sum_le_sum hstep
    _ = (2 * Real.pi) ^ 2 * E₁ *
          ∑ k, ‖c k‖ ^ 2 * ∑ j ∈ S.slow, ∫ y, dens (S.Y j) y * ℓ k y := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (2 * Real.pi) ^ 2 * E₁ * ∑ k, ‖c k‖ ^ 2 * E₂ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hS.sum_recv k) (sq_nonneg _))
          (mul_nonneg (by positivity) hS.E₁_nonneg)
    _ = (2 * Real.pi) ^ 2 * (E₁ * E₂) * ∑ k, ‖c k‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ 1 ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
        rw [one_pow]
        exact mul_le_mul_of_nonneg_right hS.E_le (Finset.sum_nonneg fun k _ => sq_nonneg _)

/-- The envelope of one slow column on the closed rectangle. -/
theorem norm_pCol_sq_le' {z : ℂ} (hz : z ∈ closedRect d) (k : Fin S.nAct) {j : ι}
    (hj : j ∈ S.slow) :
    ‖S.pCol κc j (S.site k) z‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ∫ y, dens (S.Y j) y * ℓ k y ^ 2 := by
  have hℓ := hS.env_nonneg
  obtain ⟨b, hb⟩ := hS.norm_env_le k
  refine (S.norm_pCol_sq_le hS.vec j (S.site k) (hS.im_lt' hz) (hS.disk k z hz) (hS.dens_act k)
    (hS.dens_bs_meas j hj) (hS.dens_bs_nonneg j hj)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine hS.integral_dens_mul_le hj (fun y => sq_nonneg _) ((hS.env_meas k).pow_const 2)
    (b := b ^ 2) (fun y => ?_) (fun y hy => ?_)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb y) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hS.field_le z hz k j hj y hy) 2

theorem sum_norm_pCol_sq_le {z : ℂ} (hz : z ∈ closedRect d) :
    ∑ k, ∑ j ∈ S.slow, ‖S.pCol κc j (S.site k) z‖ ^ 2 ≤ S.envH ℓ :=
  Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun _ hj => hS.norm_pCol_sq_le' hz k hj

theorem envH_nonneg : 0 ≤ S.envH ℓ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j hj => mul_nonneg (by positivity)
    (integral_nonneg fun y => mul_nonneg (hS.dens_nonneg j hj y) (sq_nonneg _))

/-- **The band term of `PᵀP`** (lines 1737–1775):
`sup_z ‖PᵀP(z)‖^{3/2}_{𝔖_{3/2}} + Σ_{|z_k| ≤ 11d/20} |(PᵀP)_kk(z_k)| ≤ 3H`. -/
theorem offP_le :
    (⨆ z ∈ bandRect d, ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z))) +
      ∑ k ∈ Finset.univ.filter (fun k => |S.zmk k| ≤ 11 / 20 * d),
        ENNReal.ofReal ‖S.PtP κc (S.zmk k) k k‖ ≤ ENNReal.ofReal (3 * S.envH ℓ) := by
  have h := S.offP_le_of_colBounds hS.d_nonneg zero_le_one
    (fun k => ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 * ∫ y, dens (S.Y j) y * ℓ k y ^ 2)
    (fun z hz c => hS.sum_norm_sum_pCol_sq_le hz c)
    (fun z hz k => Finset.sum_le_sum fun _ hj => hS.norm_pCol_sq_le' hz k hj)
  have e : (2 * (1 : ℝ) + 1) * ∑ k, ∑ j ∈ S.slow, (2 * Real.pi) ^ 2 *
      ∫ y, dens (S.Y j) y * ℓ k y ^ 2 = 3 * S.envH ℓ := by
    rw [envH]; ring
  rwa [e] at h

end SlowEnvHyp

/-! ### The envelope from (F1) -/

/-- The weight `ℓ_k(y) = C' L(e^{−d} κ|y − x_k|)` of the active site `k` at the physical point
`y`. -/
def slowEnv (C' d : ℝ) (k : Fin S.nAct) (y : Plane) : ℝ :=
  C' * Lfun (Real.exp (-d) * (S.κ * dist y (S.x (S.site k))))

/-- The hypotheses of one band for the bound of its `PᵀP` term when the slow supports are far
from the active centers, with the envelope `S.slowEnv C' d` from (F1). -/
structure SlowBandHyp (κc : BandConsts) (ν β C' d E₁ E₂ : ℝ) : Prop where
  vec : S.VecHyp κc
  far : FarFieldBounds S.g ν β κc.ρ κc.cξ κc.Cξ C'
  C'_nonneg : 0 ≤ C'
  d_nonneg : 0 ≤ d
  d_le : d ≤ 1 / 2
  im_lt : 7 / 10 * d < Real.pi / 4
  site : ∀ k, SiteHyp S.g ν β (S.t (S.site k)) (S.x (S.site k)) (S.C (S.site k))
    (S.σ (S.site k))
  log_t : ∀ k, |Real.log (S.t (S.site k) / S.κ)| ≤ 1
  disk : ∀ k, ∀ z ∈ closedRect d, z ∈ siteDisk (S.bs (S.Y (S.site k))) (κc.ρ / 2)
  dens_act : ∀ k, MemLp (dens (S.bs (S.Y (S.site k)))) 2
  dens_bs_meas : ∀ j ∈ S.slow, Measurable (dens (S.bs (S.Y j)))
  dens_bs_nonneg : ∀ j ∈ S.slow, ∀ y, 0 ≤ dens (S.bs (S.Y j)) y
  dens_nonneg : ∀ j ∈ S.slow, ∀ y, 0 ≤ dens (S.Y j) y
  dens_int : ∀ j ∈ S.slow, Integrable (dens (S.Y j))
  far_supp : ∀ k, ∀ j ∈ S.slow, ∀ y, dens (S.Y j) y ≠ 0 → 5 ≤ S.κ * dist y (S.x (S.site k))
  E₁_nonneg : 0 ≤ E₁
  sum_env : ∀ j ∈ S.slow, ∀ y, dens (S.Y j) y ≠ 0 → ∑ k, S.slowEnv C' d k y ≤ E₁
  sum_recv : ∀ k, ∑ j ∈ S.slow, ∫ y, dens (S.Y j) y * S.slowEnv C' d k y ≤ E₂
  E_le : (2 * Real.pi) ^ 2 * (E₁ * E₂) ≤ 1

theorem slowEnv_nonneg {C' : ℝ} (hC' : 0 ≤ C') (d : ℝ) (k : Fin S.nAct) (y : Plane) :
    0 ≤ S.slowEnv C' d k y :=
  mul_nonneg hC' (Lfun_nonneg _)

theorem measurable_slowEnv (C' d : ℝ) (k : Fin S.nAct) : Measurable (S.slowEnv C' d k) := by
  unfold slowEnv Lfun
  fun_prop

theorem slowEnv_le {C' : ℝ} (hC' : 0 ≤ C') (d : ℝ) (hκ : 0 ≤ S.κ) (k : Fin S.nAct) (y : Plane) :
    S.slowEnv C' d k y ≤ C' :=
  mul_le_of_le_one_right hC' (div_le_one_of_le₀ ((Real.exp_le_one_iff.2 (by
    have : 0 ≤ Real.exp (-d) * (S.κ * dist y (S.x (S.site k))) := by positivity
    linarith)).trans (Real.one_le_sqrt.2 (by
    have : 0 ≤ Real.exp (-d) * (S.κ * dist y (S.x (S.site k))) := by positivity
    linarith))) (Real.sqrt_nonneg _))

namespace SlowBandHyp

variable {S} {ν β C' d E₁ E₂ : ℝ} (hS : S.SlowBandHyp κc ν β C' d E₁ E₂)
include hS

theorem mem_disk {k : Fin S.nAct} {z : ℂ} (hz : z ∈ closedRect d) :
    z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ := by
  have h := hS.disk k z hz
  have hρ : 0 ≤ κc.ρ := by
    by_contra hneg
    rw [siteDisk, mem_ball] at h
    linarith [dist_nonneg (x := z) (y := ((Real.log (pole (S.bs (S.Y (S.site k)))) : ℝ) : ℂ))]
  exact ball_subset_ball (half_le_self hρ) h

/-- (F1) on the slow supports: `|u_k(z)(κy)| ≤ ℓ_k(y)`. -/
theorem norm_field_le {z : ℂ} (hz : z ∈ closedRect d) (k : Fin S.nAct) {j : ι} (hj : j ∈ S.slow)
    {y : Plane} (hy : dens (S.Y j) y ≠ 0) :
    ‖(S.bandVec hS.vec (S.site k)).field z (S.κ • y)‖ ≤ S.slowEnv C' d k y := by
  have hκ := hS.vec.κ_pos
  have hdist : dist (S.κ • y) (S.κ • S.x (S.site k)) = S.κ * dist y (S.x (S.site k)) := by
    rw [dist_smul₀, Real.norm_of_nonneg hκ.le]
  have h5 := hS.far_supp k j hj y hy
  have key := S.norm_bandVec_field_le hS.far hS.vec (hS.site k) (hS.log_t k) (hS.disk k z hz)
    (y := S.κ • y) (by rw [hdist]; exact h5)
  rw [hdist] at key
  refine key.trans (mul_le_mul_of_nonneg_left (Lfun_le_of_le (by positivity) ?_) hS.C'_nonneg)
  exact mul_le_mul_of_nonneg_right (exp_neg_le_re_exp hS.d_nonneg hS.d_le hz.1 hz.2)
    (by positivity)

/-- The far-field hypotheses give the envelope hypotheses with `ℓ = S.slowEnv C' d`. -/
theorem toEnvHyp : S.SlowEnvHyp κc d (S.slowEnv C' d) E₁ E₂ where
  vec := hS.vec
  d_nonneg := hS.d_nonneg
  im_lt := hS.im_lt
  disk := fun _ _ hz => hS.mem_disk hz
  dens_act := hS.dens_act
  dens_bs_meas := hS.dens_bs_meas
  dens_bs_nonneg := hS.dens_bs_nonneg
  dens_nonneg := hS.dens_nonneg
  dens_int := hS.dens_int
  env_meas := S.measurable_slowEnv C' d
  env_nonneg := S.slowEnv_nonneg hS.C'_nonneg d
  env_bdd := fun k => ⟨C', S.slowEnv_le hS.C'_nonneg d hS.vec.κ_pos.le k⟩
  field_le := fun _ hz k _ hj _ hy => hS.norm_field_le hz k hj hy
  E₁_nonneg := hS.E₁_nonneg
  sum_env := hS.sum_env
  sum_recv := hS.sum_recv
  E_le := hS.E_le

/-- **The band term of `PᵀP`, far slow supports** (lines 1737–1775). -/
theorem offP_le :
    (⨆ z ∈ bandRect d, ENNReal.ofReal (schattenPow (3 / 2) (S.PtP κc z))) +
      ∑ k ∈ Finset.univ.filter (fun k => |S.zmk k| ≤ 11 / 20 * d),
        ENNReal.ofReal ‖S.PtP κc (S.zmk k) k k‖ ≤
      ENNReal.ofReal (3 * S.envH (S.slowEnv C' d)) :=
  hS.toEnvHyp.offP_le

end SlowBandHyp

end BandSites

end LTSmallExp.Comparison
