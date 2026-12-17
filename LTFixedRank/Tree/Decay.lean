import LTFixedRank.Tree.Termination.Match

/-!
# From the decay of the shallow fields to `(fieldtail)`

Paper, Section 6.6, last paragraph. Off the tiny cores the residual bound gives
`U ≤ e^{-b/γ}`; far from the cores the density inequality `U^γ ≤ 2 Σ_{i ≥ m} F_i²` and the
decay `Σ_{i ≥ m} F_i² ≤ K e^{-η z}`, `z = min_i v_i |x - x_i|`, give a second bound. An
interpolation of the two (`le_exp_tailRate`) gives `U ≤ e^{-a(1 + z)/γ}`; on the annuli
`2s < |x - x_i| ≤ 4s` the metric minimum is at most `4s ≤ 1` and the residual bound suffices.
-/

open MeasureTheory Filter Topology Metric Real

noncomputable section

namespace LTFixedRank

/-- The decay rate obtained by interpolating `u ≤ e^{-b/γ}` and `u^γ ≤ K e^{-η z}`. -/
def tailRate (b K η : ℝ) : ℝ := min (b / 2) (b / (2 * (b + max 0 (log K))) * η)

theorem tailRate_pos {b K η : ℝ} (hb : 0 < b) (hη : 0 < η) : 0 < tailRate b K η := by
  unfold tailRate
  have : 0 < b + max 0 (log K) := by positivity
  positivity

theorem tailRate_le {b K η : ℝ} : tailRate b K η ≤ b / 2 := min_le_left _ _

/-- Interpolation: `u ≤ e^{-b/γ}` and `u^γ ≤ K e^{-η z}` give `u ≤ e^{-a(1+z)/γ}` with
`a = tailRate b K η`. -/
theorem le_exp_tailRate {γ b K η u z : ℝ} (hγ : 0 < γ) (hb : 0 < b) (hK : 0 < K)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (h1 : u ≤ exp (-(b / γ)))
    (h2 : u ^ γ ≤ K * exp (-(η * z))) :
    u ≤ exp (-(tailRate b K η * (1 + z) / γ)) := by
  rcases hu.eq_or_lt with rfl | hu
  · positivity
  set L := max 0 (log K) with hL
  have hL0 : 0 ≤ L := le_max_left _ _
  set s := b / (2 * (b + L)) with hs
  have hs0 : 0 < s := by positivity
  have hsL : s * (b + L) = b / 2 := by rw [hs]; field_simp
  have hs1 : s ≤ 1 / 2 := by
    rw [hs, div_le_iff₀ (by positivity)]; nlinarith
  -- `γ log u ≤ -b` and `γ log u ≤ L - η z`
  have e1 : γ * log u ≤ -b := by
    have := (log_le_log hu h1); rw [log_exp] at this
    have hb' : γ * (b / γ) = b := by field_simp
    nlinarith
  have e2 : γ * log u ≤ L - η * z := by
    have := log_le_log (rpow_pos_of_pos hu γ) h2
    rw [log_rpow hu, log_mul hK.ne' (exp_pos _).ne', log_exp] at this
    have : log K ≤ L := le_max_right _ _
    linarith
  have e3 : γ * log u ≤ -(b / 2) - s * η * z := by
    have : γ * log u = (1 - s) * (γ * log u) + s * (γ * log u) := by ring
    rw [this]
    have hA := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 - s)
    have hB := mul_le_mul_of_nonneg_left e2 hs0.le
    nlinarith
  have ha1 : tailRate b K η ≤ b / 2 := tailRate_le
  have ha2 : tailRate b K η ≤ s * η := min_le_right _ _
  have e4 : γ * log u ≤ -(tailRate b K η * (1 + z)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha2 hz]
  rw [← exp_log hu, exp_le_exp, le_neg, div_le_iff₀ hγ]
  linarith

variable {j : ℕ} {T : OptSeq j}

namespace FinalStage

variable (F : FinalStage T)

/-- The shallow density `Σ_{i ≥ m} F'_i²` (fields in final units). -/
def shallowDensity (n : ℕ) (x : Plane) : ℝ :=
  ∑ i : Fin (T.el n).M, if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0

end FinalStage

variable {F : FinalStage T}

theorem ShallowCells.Y_eq_zero (C : ShallowCells F) {n : ℕ} {x : Plane} {i : Fin F.q}
    (hx : 2 * C.rad n < ‖x - C.x n i‖) : C.Y n i x = 0 := by
  rw [C.Y_eq]
  refine Set.indicator_of_notMem (fun hm => ?_) _
  have := hm.1
  rw [mem_closedBall, dist_eq_norm] at this
  linarith

theorem ShallowCells.eventually_four_rad_le (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 4 * C.rad n ≤ 1 := by
  obtain ⟨ε, hε, hrad⟩ := C.rad_eq
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < ε / 2 := T.γ_lim (Iio_mem_nhds (half_pos hε))
  filter_upwards [hev] with n hn
  rw [hrad n]
  have hγ := T.γ_pos n
  have h2 : 2 ≤ ε / T.γ n := by rw [le_div_iff₀ hγ]; linarith
  have : exp (-(ε / T.γ n)) ≤ exp (-2) := exp_le_exp.2 (by linarith)
  have h3 : exp (-2 : ℝ) < 1 / 4 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have := add_one_le_exp (2 : ℝ)
    have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
    rw [h4]
    nlinarith [exp_one_gt_d9, show exp (2 : ℝ) = exp 1 * exp 1 by rw [← exp_add]; norm_num]
  linarith

/-- `(fieldtail)` from the decay of the shallow density away from the cores. -/
theorem fieldtail_of_decay (C : ShallowCells F) (v : ℕ → Fin F.q → ℝ)
    (hv : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ v n i ∧ v n i ≤ 1)
    (hdec : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume,
      x ∈ F.Ω n → (∀ i, 4 * C.rad n < ‖x - C.x n i‖) →
        F.shallowDensity n x ≤ K * exp (-(η * ⨅ i, v n i * ‖x - C.x n i‖))) :
    ∃ a > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume, (∀ i, 2 * C.rad n < ‖x - C.x n i‖) →
      F.U n x ≤ exp (-(a * (1 + ⨅ i, v n i * ‖x - C.x n i‖) / T.γ n)) := by
  have : Nonempty (Fin F.q) := ⟨⟨0, F.one_le_q⟩⟩
  obtain ⟨b, b', hb, -, hres⟩ := C.residual
  obtain ⟨K, η, hK, hη, hdec⟩ := hdec
  refine ⟨tailRate b (2 * K) η, tailRate_pos hb hη, ?_⟩
  filter_upwards [hres, hdec, absorbed_density F, hv, C.eventually_four_rad_le]
    with n hres hdec hdens hv h4
  have hres1 : ∀ᵐ x ∂volume, F.U n x - ∑ i, C.Y n i x ≤ exp (-(b / T.γ n)) := by
    first | exact hres.1 | exact Filter.Eventually.of_forall hres.1
  filter_upwards [hdec, hdens, hres1] with x hdec hdens hres1 hx
  have hγ := T.γ_pos n
  set z := ⨅ i, v n i * ‖x - C.x n i‖ with hzdef
  have hz0 : 0 ≤ z := le_ciInf fun i => mul_nonneg (hv i).1 (norm_nonneg _)
  have hU0 := F.U_nonneg n x
  have hUb : F.U n x ≤ exp (-(b / T.γ n)) := by
    have := hres1
    simp only [C.Y_eq_zero (hx _), Finset.sum_const_zero, sub_zero] at this
    exact this
  by_cases hfar : ∀ i, 4 * C.rad n < ‖x - C.x n i‖
  · refine le_exp_tailRate hγ hb (by positivity) hU0 hz0 hUb ?_
    rcases hU0.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow hγ.ne']; positivity
    · have := hdens h0
      have hΩ : x ∈ F.Ω n := by
        by_contra hx'
        have : F.U n x = 0 := by
          simp [FinalStage.U, FinalStage.U₀, FinalStage.Z, Set.indicator_of_notMem hx']
        linarith
      have hd := hdec hΩ hfar
      calc F.U n x ^ T.γ n ≤ 2 * F.shallowDensity n x := this
        _ ≤ 2 * (K * exp (-(η * z))) := by linarith
        _ = 2 * K * exp (-(η * z)) := by ring
  · push Not at hfar
    obtain ⟨i, hi⟩ := hfar
    have hzi : z ≤ 1 := by
      have := ciInf_le (Finite.bddBelow_range fun i => v n i * ‖x - C.x n i‖) i
      have h' : v n i * ‖x - C.x n i‖ ≤ 1 * (4 * C.rad n) :=
        mul_le_mul (hv i).2 hi (norm_nonneg _) zero_le_one
      linarith
    refine hUb.trans (exp_le_exp.2 (neg_le_neg ?_))
    have ha := tailRate_le (b := b) (K := 2 * K) (η := η)
    have ha0 := (tailRate_pos (K := 2 * K) hb hη).le
    apply div_le_div_of_nonneg_right _ hγ.le
    nlinarith

end LTFixedRank
