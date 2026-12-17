import LTSmallExp.Local.Separation.Cluster.Spectral
import LTSmallExp.Local.Separation.Cluster.Euler

/-!
# Time integrals of the heat form (paper, lines 860–872)

The function `φ(s) = log(c_B/s) - K₀(s)` enters the cluster matrices through
`I(t) = ∫_0^∞ u⁻¹ (1 - e^{-t²u}) (G_u - Q) du` (`heatInt`), where `G_u ≥ 0` is the heat form,
`Q = q²` and `N = ∫_0^∞ e^{-u} G_u du` (`HeatData`). Under `|G_u - Q| ≤ K N/u` for `u ≥ 1`:
* `I(1) ≥ N/2 - (U + 1) Q` with `U = max(1, 4K)` (`HeatData.heatInt_one_ge`);
* `|I(ε)| ≤ ε² (e N + Q) + K N ε² (log ε⁻² + 1)` for `0 < ε ≤ 1` (`HeatData.abs_heatInt_le`);
* `I(t) - I(1) ≥ -2 Q log t` for `t ≥ 1` (`HeatData.heatInt_sub_ge`, by Frullani's integral).
For the heat form of points in the closed unit disk these hypotheses hold with an absolute `K`
(`exists_heatData`).
-/

open MeasureTheory Set Filter Real

noncomputable section

namespace LTSmallExp.Local.Cluster

/-- The integrand `u⁻¹ (1 - e^{-t²u}) (G_u - Q)`. -/
def heatKer (G : ℝ → ℝ) (Q t u : ℝ) : ℝ :=
  u⁻¹ * ((1 - Real.exp (-(t ^ 2 * u))) * (G u - Q))

/-- `I(t) = ∫_0^∞ u⁻¹ (1 - e^{-t²u}) (G_u - Q) du`. -/
def heatInt (G : ℝ → ℝ) (Q t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), heatKer G Q t u

/-- The hypotheses on `u ↦ G_u` used for the time integrals. -/
structure HeatData (G : ℝ → ℝ) (Q N K M : ℝ) : Prop where
  nonneg : ∀ u, 0 < u → 0 ≤ G u
  le : ∀ u, 0 < u → G u ≤ M
  cont : ContinuousOn G (Ioi 0)
  tail : ∀ u, 1 ≤ u → |G u - Q| ≤ K * N / u
  integrable : IntegrableOn (fun u => Real.exp (-u) * G u) (Ioi 0)
  integral : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * G u = N
  Q_nonneg : 0 ≤ Q
  K_nonneg : 0 ≤ K

theorem inv_mul_one_sub_exp_le {t u : ℝ} (hu : 0 < u) :
    0 ≤ u⁻¹ * (1 - Real.exp (-(t ^ 2 * u))) ∧ u⁻¹ * (1 - Real.exp (-(t ^ 2 * u))) ≤ t ^ 2 ∧
      u⁻¹ * (1 - Real.exp (-(t ^ 2 * u))) ≤ u⁻¹ := by
  have hy : 0 ≤ t ^ 2 * u := by positivity
  have h1 : Real.exp (-(t ^ 2 * u)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - Real.exp (-(t ^ 2 * u)) ≤ t ^ 2 * u := by
    have := abs_exp_neg_sub_one_le hy
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have hu' : 0 < u⁻¹ := inv_pos.2 hu
  refine ⟨mul_nonneg hu'.le (by linarith), ?_, ?_⟩
  · calc u⁻¹ * (1 - Real.exp (-(t ^ 2 * u))) ≤ u⁻¹ * (t ^ 2 * u) :=
          mul_le_mul_of_nonneg_left h2 hu'.le
      _ = t ^ 2 := by field_simp
  · calc u⁻¹ * (1 - Real.exp (-(t ^ 2 * u))) ≤ u⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(t ^ 2 * u))]) hu'.le
      _ = u⁻¹ := mul_one _

namespace HeatData

variable {G : ℝ → ℝ} {Q N K M : ℝ}

theorem N_nonneg (h : HeatData G Q N K M) : 0 ≤ N := by
  rw [← h.integral]
  exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (Real.exp_pos _).le (h.nonneg u hu)

theorem continuousOn_heatKer (h : HeatData G Q N K M) (t : ℝ) :
    ContinuousOn (heatKer G Q t) (Ioi 0) := by
  unfold heatKer
  refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ (h.cont.sub continuousOn_const))
  · exact continuousOn_inv₀.mono fun u (hu : 0 < u) => hu.ne'
  · exact (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn

theorem abs_sub_le (h : HeatData G Q N K M) {u : ℝ} (hu : 0 < u) : |G u - Q| ≤ M + Q := by
  have h0 := h.nonneg u hu
  have h1 := h.le u hu
  have hQ := h.Q_nonneg
  rw [abs_le]; constructor <;> linarith

theorem abs_heatKer_le (h : HeatData G Q N K M) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    |heatKer G Q t u| ≤ t ^ 2 * (M + Q) := by
  obtain ⟨a0, a1, -⟩ := inv_mul_one_sub_exp_le (t := t) hu
  rw [heatKer, ← mul_assoc, abs_mul, abs_of_nonneg a0]
  exact mul_le_mul a1 (h.abs_sub_le hu) (abs_nonneg _) (sq_nonneg t)

theorem abs_heatKer_le_of_one_le (h : HeatData G Q N K M) (t : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    |heatKer G Q t u| ≤ K * N * u ^ (-2 : ℝ) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨a0, -, a2⟩ := inv_mul_one_sub_exp_le (t := t) hu0
  have hKN : 0 ≤ K * N := mul_nonneg h.K_nonneg h.N_nonneg
  rw [heatKer, ← mul_assoc, abs_mul, abs_of_nonneg a0]
  calc u⁻¹ * (1 - Real.exp (-(t ^ 2 * u))) * |G u - Q| ≤ u⁻¹ * (K * N / u) :=
        mul_le_mul a2 (h.tail u hu) (abs_nonneg _) (inv_nonneg.2 hu0.le)
    _ = K * N * u ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hu0.le, Real.rpow_two]; field_simp

theorem abs_heatKer_le_of_le (h : HeatData G Q N K M) (t : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    |heatKer G Q t u| ≤ t ^ 2 * (K * N / u) := by
  have hu0 : 0 < u := by linarith
  obtain ⟨a0, a1, -⟩ := inv_mul_one_sub_exp_le (t := t) hu0
  rw [heatKer, ← mul_assoc, abs_mul, abs_of_nonneg a0]
  exact mul_le_mul a1 (h.tail u hu) (abs_nonneg _) (sq_nonneg t)

theorem integrableOn_heatKer (h : HeatData G Q N K M) (t : ℝ) :
    IntegrableOn (heatKer G Q t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (integrableOn_const (C := t ^ 2 * (M + Q)) measure_Ioc_lt_top.ne) ?_ ?_
    · exact ((h.continuousOn_heatKer t).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs]
      exact h.abs_heatKer_le t hu.1
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      one_pos).const_mul (K * N)) ?_ ?_
    · exact ((h.continuousOn_heatKer t).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs]
      exact h.abs_heatKer_le_of_one_le t (le_of_lt hu)

theorem integral_Ioi_rpow_neg_two {U : ℝ} (hU : 0 < U) :
    ∫ u in Ioi U, u ^ (-2 : ℝ) = U⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hU]
  norm_num [Real.rpow_neg_one]

/-- `I(1) ≥ N/2 - (U + 1) Q` with `U = max(1, 4K)`. -/
theorem heatInt_one_ge (h : HeatData G Q N K M) :
    N / 2 - (max 1 (4 * K) + 1) * Q ≤ heatInt G Q 1 := by
  set U := max 1 (4 * K) with hUdef
  have hU1 : 1 ≤ U := le_max_left _ _
  have hUK : 4 * K ≤ U := le_max_right _ _
  have hU0 : 0 < U := by linarith
  have hint := h.integrableOn_heatKer 1
  have hN := h.N_nonneg
  have hQ := h.Q_nonneg
  have hK := h.K_nonneg
  have hsplit : heatInt G Q 1 =
      (∫ u in Ioc 0 U, heatKer G Q 1 u) + ∫ u in Ioi U, heatKer G Q 1 u := by
    rw [heatInt, ← Ioc_union_Ioi_eq_Ioi hU0.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hU0.le))]
  have hNsplit : N =
      (∫ u in Ioc 0 U, Real.exp (-u) * G u) + ∫ u in Ioi U, Real.exp (-u) * G u := by
    rw [← h.integral, ← Ioc_union_Ioi_eq_Ioi hU0.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (h.integrable.mono_set Ioc_subset_Ioi_self)
      (h.integrable.mono_set (Ioi_subset_Ioi hU0.le))]
  -- on `(0, U]`: `u⁻¹ (1 - e^{-u}) ∈ [e^{-u}, 1]`
  have h1 : (∫ u in Ioc 0 U, Real.exp (-u) * G u) - U * Q ≤ ∫ u in Ioc 0 U, heatKer G Q 1 u := by
    have hi1 : IntegrableOn (fun u => Real.exp (-u) * G u) (Ioc 0 U) :=
      h.integrable.mono_set Ioc_subset_Ioi_self
    have hc : ∫ u in Ioc 0 U, (Real.exp (-u) * G u - Q) =
        (∫ u in Ioc 0 U, Real.exp (-u) * G u) - U * Q := by
      rw [integral_sub hi1 (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const,
        Real.volume_real_Ioc_of_le hU0.le, smul_eq_mul, sub_zero]
    rw [← hc]
    refine setIntegral_mono_on (hi1.sub (integrableOn_const measure_Ioc_lt_top.ne))
      (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 < u := hu.1
    obtain ⟨-, a1, -⟩ := inv_mul_one_sub_exp_le (t := 1) hu0
    have a3 : Real.exp (-u) ≤ u⁻¹ * (1 - Real.exp (-(1 ^ 2 * u))) := by
      rw [one_pow, one_mul, le_inv_mul_iff₀ hu0]
      have := Real.add_one_le_exp u
      have e : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
      nlinarith [Real.exp_pos (-u)]
    have hG := h.nonneg u hu0
    rw [heatKer, ← mul_assoc]
    rw [one_pow] at a1
    nlinarith
  -- on `(U, ∞)`: `|heatKer| ≤ K N u⁻²`
  have h2 : -(K * N / U) ≤ ∫ u in Ioi U, heatKer G Q 1 u := by
    have hc : ∫ u in Ioi U, -(K * N) * u ^ (-2 : ℝ) = -(K * N / U) := by
      rw [integral_const_mul, integral_Ioi_rpow_neg_two hU0]; ring
    rw [← hc]
    refine setIntegral_mono_on ((integrableOn_Ioi_rpow_of_lt (by norm_num) hU0).const_mul _)
      (hint.mono_set (Ioi_subset_Ioi hU0.le)) measurableSet_Ioi fun u hu => ?_
    have := h.abs_heatKer_le_of_one_le 1 (hU1.trans (le_of_lt hu))
    linarith [neg_abs_le (heatKer G Q 1 u)]
  have h3 : ∫ u in Ioi U, Real.exp (-u) * G u ≤ Q + K * N / U := by
    have hb : ∀ u ∈ Ioi U, Real.exp (-u) * G u ≤ (Q + K * N) * Real.exp (-u) := by
      intro u hu
      have hu1 : 1 ≤ u := hU1.trans (le_of_lt hu)
      have htail := h.tail u hu1
      have hGu : G u ≤ Q + K * N := by
        have : K * N / u ≤ K * N := div_le_self (mul_nonneg hK hN) hu1
        linarith [le_abs_self (G u - Q)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hGu (Real.exp_pos _).le
    calc ∫ u in Ioi U, Real.exp (-u) * G u ≤ ∫ u in Ioi U, (Q + K * N) * Real.exp (-u) :=
          setIntegral_mono_on (h.integrable.mono_set (Ioi_subset_Ioi hU0.le))
            ((integrableOn_exp_neg_Ioi U).const_mul _) measurableSet_Ioi hb
      _ = (Q + K * N) * Real.exp (-U) := by rw [integral_const_mul, integral_exp_neg_Ioi]
      _ ≤ Q + K * N / U := by
          have e1 : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have e2 : Real.exp (-U) ≤ U⁻¹ := exp_neg_le_inv hU0
          have e3 : K * N * Real.exp (-U) ≤ K * N * U⁻¹ :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg hK hN)
          have e4 : Q * Real.exp (-U) ≤ Q := mul_le_of_le_one_right hQ e1
          rw [div_eq_mul_inv]
          nlinarith
  have hKN : K * N / U ≤ N / 4 := by
    rw [div_le_iff₀ hU0]; nlinarith
  rw [hsplit]
  linarith

/-- `|I(ε)| ≤ ε² (e N + Q) + K N ε² (log ε⁻² + 1)` for `0 < ε ≤ 1`. -/
theorem abs_heatInt_le (h : HeatData G Q N K M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |heatInt G Q ε| ≤
      ε ^ 2 * (Real.exp 1 * N + Q) + K * N * ε ^ 2 * (Real.log (ε ^ 2)⁻¹ + 1) := by
  set R := (ε ^ 2)⁻¹ with hRdef
  have hε2 : 0 < ε ^ 2 := by positivity
  have hR1 : 1 ≤ R := by
    rw [hRdef]; exact one_le_inv_iff₀.2 ⟨hε2, by nlinarith⟩
  have hR0 : 0 < R := by linarith
  have hint := h.integrableOn_heatKer ε
  have habs : IntegrableOn (fun u => |heatKer G Q ε u|) (Ioi 0) := hint.abs
  have hN := h.N_nonneg
  have hQ := h.Q_nonneg
  have hK := h.K_nonneg
  have h0 : |heatInt G Q ε| ≤ ∫ u in Ioi 0, |heatKer G Q ε u| := by
    have := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (heatKer G Q ε)
    unfold heatInt
    simpa only [Real.norm_eq_abs] using this
  have hsplit : ∫ u in Ioi 0, |heatKer G Q ε u| = (∫ u in Ioc 0 1, |heatKer G Q ε u|) +
      ((∫ u in Ioc 1 R, |heatKer G Q ε u|) + ∫ u in Ioi R, |heatKer G Q ε u|) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (habs.mono_set Ioc_subset_Ioi_self)
      (habs.mono_set (Ioi_subset_Ioi zero_le_one)), ← Ioc_union_Ioi_eq_Ioi hR1,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (habs.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
        (habs.mono_set (Ioi_subset_Ioi (zero_le_one.trans hR1)))]
  -- on `(0, 1]`
  have i1 : ∫ u in Ioc 0 1, |heatKer G Q ε u| ≤ ε ^ 2 * (Real.exp 1 * N + Q) := by
    have hi1 : IntegrableOn (fun u => Real.exp (-u) * G u) (Ioc 0 1) :=
      h.integrable.mono_set Ioc_subset_Ioi_self
    have hle : ∫ u in Ioc 0 1, Real.exp (-u) * G u ≤ N := by
      rw [← h.integral]
      refine setIntegral_mono_set h.integrable ?_ (Eventually.of_forall
        fun x (hx : x ∈ Ioc (0 : ℝ) 1) => (Ioc_subset_Ioi_self hx : x ∈ Ioi (0 : ℝ)))
      exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu =>
        mul_nonneg (Real.exp_pos _).le (h.nonneg u hu))
    have hc : ∫ u in Ioc 0 1, ε ^ 2 * (Real.exp 1 * (Real.exp (-u) * G u) + Q) =
        ε ^ 2 * (Real.exp 1 * (∫ u in Ioc 0 1, Real.exp (-u) * G u) + Q) := by
      rw [integral_const_mul,
        integral_add (hi1.const_mul _) (integrableOn_const measure_Ioc_lt_top.ne),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one,
        smul_eq_mul]
      ring
    calc ∫ u in Ioc 0 1, |heatKer G Q ε u|
        ≤ ∫ u in Ioc 0 1, ε ^ 2 * (Real.exp 1 * (Real.exp (-u) * G u) + Q) := by
          refine setIntegral_mono_on (habs.mono_set Ioc_subset_Ioi_self)
            (((hi1.const_mul _).add (integrableOn_const measure_Ioc_lt_top.ne)).const_mul _)
            measurableSet_Ioc fun u hu => ?_
          have hu0 : 0 < u := hu.1
          obtain ⟨a0, a1, -⟩ := inv_mul_one_sub_exp_le (t := ε) hu0
          have hG := h.nonneg u hu0
          have hGQ : |G u - Q| ≤ G u + Q := by
            rw [abs_le]; constructor <;> linarith
          have he : G u ≤ Real.exp 1 * (Real.exp (-u) * G u) := by
            rw [← mul_assoc, ← Real.exp_add]
            have : 1 ≤ Real.exp (1 + -u) := Real.one_le_exp (by linarith [hu.2])
            nlinarith
          rw [heatKer, ← mul_assoc, abs_mul, abs_of_nonneg a0]
          calc u⁻¹ * (1 - Real.exp (-(ε ^ 2 * u))) * |G u - Q| ≤ ε ^ 2 * (G u + Q) :=
                mul_le_mul a1 hGQ (abs_nonneg _) hε2.le
            _ ≤ ε ^ 2 * (Real.exp 1 * (Real.exp (-u) * G u) + Q) :=
                mul_le_mul_of_nonneg_left (by linarith) hε2.le
      _ = ε ^ 2 * (Real.exp 1 * (∫ u in Ioc 0 1, Real.exp (-u) * G u) + Q) := hc
      _ ≤ ε ^ 2 * (Real.exp 1 * N + Q) := by
          gcongr
  -- on `(1, ε⁻²]`
  have i2 : ∫ u in Ioc 1 R, |heatKer G Q ε u| ≤ K * N * ε ^ 2 * Real.log R := by
    have hinv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc 1 R) :=
      ((continuousOn_inv₀.mono fun u (hu : u ∈ Icc 1 R) =>
        (show u ≠ 0 by linarith [hu.1])).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hc : ∫ u in Ioc 1 R, K * N * ε ^ 2 * u⁻¹ = K * N * ε ^ 2 * Real.log R := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hR1,
        integral_inv_of_pos one_pos hR0, div_one]
    rw [← hc]
    refine setIntegral_mono_on (habs.mono_set (Ioc_subset_Ioi_self.trans
      (Ioi_subset_Ioi zero_le_one))) (hinv.const_mul _) measurableSet_Ioc fun u hu => ?_
    have := h.abs_heatKer_le_of_le ε (le_of_lt hu.1)
    calc |heatKer G Q ε u| ≤ ε ^ 2 * (K * N / u) := this
      _ = K * N * ε ^ 2 * u⁻¹ := by rw [div_eq_mul_inv]; ring
  -- on `(ε⁻², ∞)`
  have i3 : ∫ u in Ioi R, |heatKer G Q ε u| ≤ K * N * ε ^ 2 := by
    have hc : ∫ u in Ioi R, K * N * u ^ (-2 : ℝ) = K * N * ε ^ 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_neg_two hR0, hRdef, inv_inv]
    rw [← hc]
    refine setIntegral_mono_on (habs.mono_set (Ioi_subset_Ioi (zero_le_one.trans hR1)))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hR0).const_mul _) measurableSet_Ioi
      fun u hu => h.abs_heatKer_le_of_one_le ε (hR1.trans (le_of_lt hu))
  rw [hsplit] at h0
  have : K * N * ε ^ 2 * (Real.log R + 1) = K * N * ε ^ 2 * Real.log R + K * N * ε ^ 2 := by
    ring
  linarith

/-- `I(t) - I(1) ≥ -2 Q log t` for `t ≥ 1`. -/
theorem heatInt_sub_ge (h : HeatData G Q N K M) {t : ℝ} (ht : 1 ≤ t) :
    -(2 * Q * Real.log t) ≤ heatInt G Q t - heatInt G Q 1 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hfi, hfv⟩ := integral_frullani ht0
  rw [heatInt, heatInt, ← integral_sub (h.integrableOn_heatKer t) (h.integrableOn_heatKer 1)]
  have e : -(2 * Q * Real.log t) =
      ∫ u in Ioi 0, -Q * (u⁻¹ * (Real.exp (-u) - Real.exp (-(t ^ 2 * u)))) := by
    rw [integral_const_mul, hfv]; ring
  rw [e]
  refine setIntegral_mono_on (hfi.const_mul _)
    ((h.integrableOn_heatKer t).sub (h.integrableOn_heatKer 1)) measurableSet_Ioi
    fun u hu => ?_
  have hu0 : 0 < u := hu
  have hd : 0 ≤ u⁻¹ * (Real.exp (-u) - Real.exp (-(t ^ 2 * u))) := by
    refine mul_nonneg (inv_nonneg.2 hu0.le) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
    have : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  have e2 : heatKer G Q t u - heatKer G Q 1 u =
      u⁻¹ * (Real.exp (-u) - Real.exp (-(t ^ 2 * u))) * (G u - Q) := by
    simp only [heatKer, one_pow, one_mul]; ring
  rw [e2]
  have := h.nonneg u hu0
  nlinarith [mul_nonneg hd this]

end HeatData

/-! ### The heat form -/

section Form

variable {ι : Type*} [Fintype ι]

theorem heatForm_le (y : ι → Plane) (v : ι → ℝ) {u : ℝ} (hu : 0 < u) :
    heatForm y v u ≤ (∑ l, |v l|) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, heatForm]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
  have h1 : Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h0 := (Real.exp_pos (-(‖y l - y m‖ ^ 2 / (4 * u)))).le
  calc v l * v m * Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u)))
      ≤ |v l * v m * Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u)))| := le_abs_self _
    _ = |v l| * |v m| * Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u))) := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0]
    _ ≤ |v l| * |v m| * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |v l| * |v m| := mul_one _

theorem continuousOn_heatForm (y : ι → Plane) (v : ι → ℝ) :
    ContinuousOn (heatForm y v) (Ioi 0) := by
  unfold heatForm
  refine continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun m _ => ?_
  refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
  refine (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_).neg
  intro u (hu : 0 < u)
  exact (mul_pos four_pos hu).ne'

theorem integrableOn_exp_mul_gaussian (ρ : ℝ) :
    IntegrableOn (fun u => Real.exp (-u) * Real.exp (-(ρ ^ 2 / (4 * u)))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn ?_)
    refine (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_).neg
    intro u (hu : 0 < u)
    exact (mul_pos four_pos hu).ne'
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.exp (-(ρ ^ 2 / (4 * u))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1

theorem besselForm_eq_integral (y : ι → Plane) (v : ι → ℝ) :
    IntegrableOn (fun u => Real.exp (-u) * heatForm y v u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * heatForm y v u = besselForm y v := by
  have e : ∀ u, Real.exp (-u) * heatForm y v u = ∑ l, ∑ m,
      v l * v m * (Real.exp (-u) * Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u)))) := by
    intro u
    rw [heatForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hi : ∀ l m, IntegrableOn (fun u => v l * v m *
      (Real.exp (-u) * Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u))))) (Ioi 0) :=
    fun l m => (integrableOn_exp_mul_gaussian _).const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hi l m, ?_⟩
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hi l m, besselForm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => hi l m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, Trace.besselPInt_eq_integral (norm_nonneg _)]

end Form

/-- The heat form of points in the closed unit disk satisfies `HeatData` with an absolute `K`. -/
theorem exists_heatData : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (y : ι → Plane), (∀ l, ‖y l‖ ≤ 1) → ∀ v : ι → ℝ,
      HeatData (heatForm y v) ((∑ l, v l) ^ 2) (besselForm y v) K ((∑ l, |v l|) ^ 2) := by
  obtain ⟨K, hK, hKb⟩ := exists_abs_heatForm_sub_le
  refine ⟨K, hK, fun y hy v => ?_⟩
  obtain ⟨hi, hv⟩ := besselForm_eq_integral y v
  exact
    { nonneg := fun u hu => heatForm_nonneg y v hu
      le := fun u hu => heatForm_le y v hu
      cont := continuousOn_heatForm y v
      tail := fun u hu => hKb y hy v u hu
      integrable := hi
      integral := hv
      Q_nonneg := sq_nonneg _
      K_nonneg := hK.le }

end LTSmallExp.Local.Cluster
