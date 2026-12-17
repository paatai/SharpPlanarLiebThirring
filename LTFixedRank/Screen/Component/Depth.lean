import LTFixedRank.Screen.Component.Exterior
import LTFixedRank.Screen.Component.CrossCell
import LTFixedRank.Screen.Component.DepthLower

/-!
# The response depth of one component (interface)

Paper, Section 3.1, equation `(depth)`: `(1 - o(1)) ℓ' ≤ τ ≤ C T`, `ℓ' = T - log S'`.
The lower bound combines `StarNorm.Setup.neg_inner_S_le_of_split`, `capenergy` with a smooth
logarithmic cutoff, the exterior bound and the far part; the upper bound is
`StarNorm.Setup.inner_sq_le_neg_inner_S_mul` with the charge of a slowest cell.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTFixedRank

/-- Hölder on a disc: `∫ V ≤ ‖V‖_p |B(0,R)|^{1/Q}` for `V ≥ 0` supported in `B(0, R)`. -/
theorem integral_le_lpNorm_mul {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVp : MemLp V (ENNReal.ofReal (1 + γ))) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, V x ≠ 0 → ‖x‖ ≤ R) :
    ∫ x, V x ≤ lpNorm γ V * (Real.pi * R ^ 2) ^ (1 / Exps.Q γ) := by
  set g : Plane → ℝ := (Metric.closedBall (0 : Plane) R).indicator fun _ => 1
  have hvol : volume (Metric.closedBall (0 : Plane) R) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hVg : (fun x => V x * g x) = V := by
    funext x
    by_cases hx : V x = 0
    · simp [hx]
    · have : x ∈ Metric.closedBall (0 : Plane) R := by simpa using hsupp x hx
      simp [g, this]
  have hg : MemLp g (ENNReal.ofReal (Exps.Q γ)) volume :=
    memLp_indicator_const _ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet _
      (Or.inr hvol)
  have hp : ENNReal.ofReal (Exps.p γ) = ENNReal.ofReal (1 + γ) := rfl
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (Exps.holderConjugate hγ)
    (Filter.Eventually.of_forall hV0)
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : Plane) R <;> simp [g, hx])
    (hp ▸ hVp) hg
  rw [hVg] at h
  have hgQ : ∫ x, g x ^ Exps.Q γ = Real.pi * R ^ 2 := by
    have : (fun x => g x ^ Exps.Q γ) = g := by
      funext x
      by_cases hx : x ∈ Metric.closedBall (0 : Plane) R
      · simp [g, hx]
      · simp [g, hx, Real.zero_rpow (Exps.Q_pos hγ).ne']
    rw [this, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hgQ] at h
  convert h using 2
  simp [lpNorm, potInt]

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

/-- The far part has `T ∫ W_f = o(1)` (from `(farinputs)` by Hölder on `B(0, S)`). -/
theorem ComponentHyp.far_mass (H : ComponentHyp γ W k S S' h₀) :
    IsO1 fun n => Real.log (1 / k n) * ∫ x, {x | S' n / 16 ≤ ‖x‖}.indicator (W n) x := by
  obtain ⟨c, hc, hT⟩ := H.depth_large
  set Wf : ℕ → Plane → ℝ := fun n => {x | S' n / 16 ≤ ‖x‖}.indicator (W n)
  have hmeas : ∀ n, MeasurableSet {x : Plane | S' n / 16 ≤ ‖x‖} := fun n =>
    measurableSet_le measurable_const measurable_norm
  have hT0 : ∀ n, 0 ≤ Real.log (1 / k n) := fun n => by
    have := hT n; have := H.γ_pos n
    by_contra h; push Not at h; nlinarith
  have hbound : ∀ n, Real.log (1 / k n) * ∫ x, Wf n x ≤ Real.pi *
      (Real.log (1 / k n) * S n ^ (2 / Exps.Q (γ n)) * lpNorm (γ n) (Wf n)) := by
    intro n
    have hγ := H.γ_pos n
    have hS : 0 ≤ S n := le_trans zero_le_one ((H.radii n).1.trans (H.radii n).2.le)
    have hW0 : ∀ x, 0 ≤ Wf n x := fun x => Set.indicator_nonneg (fun y _ => (H.admissible n).2.1 y) x
    have hWp : MemLp (Wf n) (ENNReal.ofReal (1 + γ n)) :=
      (H.admissible n).2.2.1.indicator (hmeas n).nullMeasurableSet
    have h := integral_le_lpNorm_mul hγ hW0 hWp hS fun x hx => by
      have : W n x ≠ 0 := by
        intro h0; apply hx; simp [Wf, Set.indicator, h0]
      exact H.support n x this
    have hQ := Exps.Q_pos hγ
    have hQ1 : 1 / Exps.Q (γ n) ≤ 1 := by
      rw [div_le_one hQ]; exact (Exps.one_lt_Q hγ).le
    have hpow : (Real.pi * S n ^ 2) ^ (1 / Exps.Q (γ n)) ≤
        Real.pi * S n ^ (2 / Exps.Q (γ n)) := by
      rw [Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hS]
      have : Real.pi ^ (1 / Exps.Q (γ n)) ≤ Real.pi := by
        calc Real.pi ^ (1 / Exps.Q (γ n)) ≤ Real.pi ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hQ1
          _ = Real.pi := Real.rpow_one _
      have e : ((2 : ℕ) : ℝ) * (1 / Exps.Q (γ n)) = 2 / Exps.Q (γ n) := by push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hl : 0 ≤ lpNorm (γ n) (Wf n) := by
      unfold lpNorm potInt
      exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hW0 x) _) _
    calc Real.log (1 / k n) * ∫ x, Wf n x
        ≤ Real.log (1 / k n) * (lpNorm (γ n) (Wf n) * (Real.pi * S n ^ (2 / Exps.Q (γ n)))) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hpow hl)) (hT0 n)
      _ = _ := by ring
  have hlow : ∀ n, 0 ≤ Real.log (1 / k n) * ∫ x, Wf n x := fun n =>
    mul_nonneg (hT0 n) (integral_nonneg fun x =>
      Set.indicator_nonneg (fun y _ => (H.admissible n).2.1 y) x)
  have hfar : IsO1 fun n => Real.pi *
      (Real.log (1 / k n) * S n ^ (2 / Exps.Q (γ n)) * lpNorm (γ n) (Wf n)) := by
    have := H.far.const_mul Real.pi
    rw [mul_zero] at this
    exact this
  exact squeeze_zero' (Filter.Eventually.of_forall hlow) (Filter.Eventually.of_forall hbound) hfar

theorem ofReal_integral_le_lintegral {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  by_cases hi : Integrable f
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- The diagonal double integral of a cell against `G_u`, split at a constant `a` with an
AM–GM weight `t`: `∬ c c G ≤ (a + t/2) m² + (2t)⁻¹ ∬ c c (G - a)²`. -/
theorem ofReal_diag_le {c : Plane → ℝ} (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    {u a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    ENNReal.ofReal (∫ x, c x * ∫ y, freeKernel u (x - y) * c y) ≤
      ENNReal.ofReal (a + t / 2) * (∫⁻ x, ENNReal.ofReal (c x)) ^ 2 +
        ENNReal.ofReal (1 / (2 * t)) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal
          (c x * c y * (freeKernel u (x - y) - a) ^ 2) := by
  have hG0 : ∀ x y, 0 ≤ freeKernel u (x - y) := fun x y => freeKernel_nonneg u _
  have hI0 : ∀ x, 0 ≤ ∫ y, freeKernel u (x - y) * c y := fun x =>
    integral_nonneg fun y => mul_nonneg (hG0 x y) (hc0 y)
  have hpt : ∀ x y, c x * (freeKernel u (x - y) * c y) ≤
      (a + t / 2) * c x * c y + 1 / (2 * t) * (c x * c y * (freeKernel u (x - y) - a) ^ 2) := by
    intro x y
    have hcc : 0 ≤ c x * c y := mul_nonneg (hc0 x) (hc0 y)
    have hG : freeKernel u (x - y) ≤ a + t / 2 + 1 / (2 * t) * (freeKernel u (x - y) - a) ^ 2 := by
      have h2t : 0 < 2 * t := by positivity
      have : freeKernel u (x - y) - a ≤ t / 2 + (freeKernel u (x - y) - a) ^ 2 / (2 * t) := by
        rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) h2t.ne', le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (freeKernel u (x - y) - a - t)]
      rw [one_div_mul_eq_div]; linarith
    calc c x * (freeKernel u (x - y) * c y) = c x * c y * freeKernel u (x - y) := by ring
      _ ≤ c x * c y * (a + t / 2 + 1 / (2 * t) * (freeKernel u (x - y) - a) ^ 2) :=
          mul_le_mul_of_nonneg_left hG hcc
      _ = _ := by ring
  have hmF1 : ∀ x, Measurable fun y => ENNReal.ofReal ((a + t / 2) * c x * c y) := fun x =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul hc)
  calc ENNReal.ofReal (∫ x, c x * ∫ y, freeKernel u (x - y) * c y)
      ≤ ∫⁻ x, ENNReal.ofReal (c x * ∫ y, freeKernel u (x - y) * c y) :=
        ofReal_integral_le_lintegral fun x => mul_nonneg (hc0 x) (hI0 x)
    _ ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal ((a + t / 2) * c x * c y) + ENNReal.ofReal (1 / (2 * t)) *
          ENNReal.ofReal (c x * c y * (freeKernel u (x - y) - a) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [ENNReal.ofReal_mul (hc0 x)]
        calc ENNReal.ofReal (c x) * ENNReal.ofReal (∫ y, freeKernel u (x - y) * c y)
            ≤ ENNReal.ofReal (c x) * ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * c y) :=
              mul_le_mul_right (ofReal_integral_le_lintegral fun y =>
                mul_nonneg (hG0 x y) (hc0 y)) _
          _ = ∫⁻ y, ENNReal.ofReal (c x * (freeKernel u (x - y) * c y)) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun y => ?_
              rw [ENNReal.ofReal_mul (hc0 x)]
          _ ≤ _ := lintegral_mono fun y => by
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine (ENNReal.ofReal_le_ofReal (hpt x y)).trans (ENNReal.ofReal_add_le)
    _ = ENNReal.ofReal (a + t / 2) * (∫⁻ x, ENNReal.ofReal (c x)) ^ 2 +
          ENNReal.ofReal (1 / (2 * t)) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            (c x * c y * (freeKernel u (x - y) - a) ^ 2) := by
        set M := ∫⁻ y, ENNReal.ofReal (c y)
        have hin : ∀ x, ∫⁻ y, (ENNReal.ofReal ((a + t / 2) * c x * c y) +
            ENNReal.ofReal (1 / (2 * t)) *
              ENNReal.ofReal (c x * c y * (freeKernel u (x - y) - a) ^ 2)) =
            ENNReal.ofReal (a + t / 2) * (ENNReal.ofReal (c x) * M) +
              ENNReal.ofReal (1 / (2 * t)) * ∫⁻ y, ENNReal.ofReal
                (c x * c y * (freeKernel u (x - y) - a) ^ 2) := fun x => by
          rw [lintegral_add_left (hmF1 x), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_mul (by have := hc0 x; positivity),
            ENNReal.ofReal_mul (by linarith), mul_assoc]
        simp_rw [hin]
        have hm : Measurable fun x => ENNReal.ofReal (a + t / 2) * (ENNReal.ofReal (c x) * M) :=
          ((ENNReal.measurable_ofReal.comp hc).mul_const M).const_mul _
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const (f := fun x => ENNReal.ofReal (c x)) M
            (ENNReal.measurable_ofReal.comp hc),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sq]


open scoped InnerProductSpace in
/-- The diagonal term of a slowest cell: `⟪B_W(k) √W_i, √W_i⟫ ≤ C m_i² (T + 1/γ)`
(from `rank_one` and the reference radius). -/
theorem ComponentHyp.diag_bound (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, H.native n i = 1 →
      ⟪bsMul (W n) (k n) (sqrtL2 (H.cell n i)), sqrtL2 (H.cell n i)⟫_ℝ ≤
        C * mass (H.cell n i) Set.univ ^ 2 * (Real.log (1 / k n) + 1 / γ n) := by
  obtain ⟨c, C', hc, hmass⟩ := H.cell_mass
  obtain ⟨Cρ, hCρ⟩ := H.rho_log
  set C := max 1 (Real.log 3 + |Cρ| + 1 + 1 / (4 * c ^ 2))
  refine ⟨C, ?_⟩
  have hr : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ u > 0, ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (H.cell n i x * H.cell n i y *
        (freeKernel u (x - y) - freeKernelAt u (H.ρ n i / H.native n i)) ^ 2) ≤
      ENNReal.ofReal 1 := Filter.eventually_all.2 fun i => H.rank_one i 1 one_pos
  filter_upwards [hr, H.γ_lim.eventually (ge_mem_nhds one_pos)] with n hr hγ1 i hi
  have hγ := H.γ_pos n
  have hk0 := H.k_pos n
  set c' := H.cell n i
  have hcm := (H.cell_admissible n i).1
  have hc0 := (H.cell_admissible n i).2.1
  have hci := H.cell_integrable n i
  set m := mass c' Set.univ
  set T := Real.log (1 / k n)
  set w := sqrtL2 c'
  have hm : c * γ n ≤ m := (hmass n i).1
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hc hγ) hm
  have hmeq : m = ∫ x, c' x := by simp [m, mass]
  -- the quadratic form as a double integral
  have hw : (w : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (c' x) := by
    have e : w = (H.memLp_sqrt_cell n i).toLp _ := by
      simp only [w, sqrtL2, toL2Fun]; rw [dif_pos (H.memLp_sqrt_cell n i)]
    rw [e]; exact MemLp.coeFn_toLp _
  have hquad : ⟪bsMul (W n) (k n) w, w⟫_ℝ =
      ∫ x, c' x * ∫ y, freeKernel (k n) (x - y) * c' y := by
    rw [real_inner_comm, bsMul, inner_kernelOp (k := bsKernel (W n) (k n))
      (isBoundedKernel_bs_of_admissible hγ (H.admissible n) hk0)]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx]
    have hin : ∫ y, bsKernel (W n) (k n) x y * w y =
        ∫ y, Real.sqrt (W n x) * (freeKernel (k n) (x - y) * c' y) := by
      refine integral_congr_ae ?_
      filter_upwards [hw] with y hy
      rw [hy, bsKernel]
      have := H.sqrt_mul_sqrt_cell n i y
      calc Real.sqrt (W n x) * freeKernel (k n) (x - y) * Real.sqrt (W n y) * Real.sqrt (c' y)
          = Real.sqrt (W n x) * (freeKernel (k n) (x - y) *
              (Real.sqrt (W n y) * Real.sqrt (c' y))) := by ring
        _ = _ := by rw [this]
    rw [hin, integral_const_mul, ← mul_assoc, mul_comm (Real.sqrt (c' x)),
      H.sqrt_mul_sqrt_cell n i x]
  -- the bound in `ℝ≥0∞`
  set a := freeKernelAt (k n) (H.ρ n i / H.native n i)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (besselK0_nonneg _)
  have ht : (0 : ℝ) < 2 / γ n := by positivity
  have hdiag := ofReal_diag_le (u := k n) hcm hc0 ha ht
  rw [← hquad, ← ofReal_integral_eq_lintegral_ofReal hci (Filter.Eventually.of_forall hc0),
    ← hmeq] at hdiag
  have hle : ENNReal.ofReal ⟪bsMul (W n) (k n) w, w⟫_ℝ ≤
      ENNReal.ofReal ((a + 1 / γ n) * m ^ 2 + γ n / 4) := by
    refine hdiag.trans ?_
    have e1 : a + 2 / γ n / 2 = a + 1 / γ n := by ring
    have e2 : 1 / (2 * (2 / γ n)) = γ n / 4 := by field_simp; ring
    rw [e1, e2, ← ENNReal.ofReal_pow hm0.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    calc ENNReal.ofReal (γ n / 4) * _ ≤ ENNReal.ofReal (γ n / 4) * ENNReal.ofReal 1 :=
          mul_le_mul_right (hr i (k n) hk0) _
      _ = _ := by rw [ENNReal.ofReal_one, mul_one]
  have hle' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  -- the scalar bound on `a`
  have hρ := H.ρ_pos n i
  have hρ' : H.ρ n i / H.native n i = H.ρ n i := by rw [hi, div_one]
  have hz : 0 < k n * H.ρ n i := mul_pos hk0 hρ
  have hK : besselK0 (k n * H.ρ n i) ≤ Real.log 3 + T + |Cρ| / γ n := by
    refine (besselK0_le_log hz).trans ?_
    have hlogρ : -Real.log (H.ρ n i) ≤ |Cρ| / γ n := by
      rw [le_div_iff₀ hγ]
      have := hCρ n i
      have := neg_abs_le (Real.log (H.ρ n i))
      nlinarith [abs_nonneg (Real.log (H.ρ n i)), le_abs_self Cρ, abs_mul_abs_self Cρ]
    have hT : Real.log (1 / (k n * H.ρ n i)) = T - Real.log (H.ρ n i) := by
      rw [one_div, Real.log_inv, Real.log_mul hk0.ne' hρ.ne']
      simp only [T, one_div, Real.log_inv]; ring
    have hT0 : 0 ≤ T := by
      obtain ⟨c0, hc0', hT'⟩ := H.depth_large
      have := hT' n
      by_contra h; push Not at h; nlinarith
    rcases le_or_gt 1 (k n * H.ρ n i) with h1 | h1
    · have : 1 + 2 / (k n * H.ρ n i) ≤ 3 := by
        have : 2 / (k n * H.ρ n i) ≤ 2 := by rw [div_le_iff₀ hz]; linarith
        linarith
      have := Real.log_le_log (by positivity) this
      linarith [div_nonneg (abs_nonneg Cρ) hγ.le]
    · have h3 : 1 + 2 / (k n * H.ρ n i) ≤ 3 * (1 / (k n * H.ρ n i)) := by
        rw [mul_one_div, le_div_iff₀ hz, add_mul, div_mul_cancel₀ _ hz.ne']; linarith
      have := Real.log_le_log (by positivity) h3
      rw [Real.log_mul (by norm_num) (by positivity), hT] at this
      linarith
  have ha' : a ≤ Real.log 3 + T + |Cρ| / γ n := by
    simp only [a, freeKernelAt, hρ']
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have := besselK0_nonneg (k n * H.ρ n i)
    nlinarith
  -- final arithmetic
  have hγm : γ n / 4 ≤ 1 / (4 * c ^ 2) * m ^ 2 / γ n := by
    rw [le_div_iff₀ hγ]
    have : (c * γ n) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
    have hc2 : 0 < c ^ 2 := by positivity
    rw [show 1 / (4 * c ^ 2) * m ^ 2 = m ^ 2 / (4 * c ^ 2) by ring, le_div_iff₀ (by positivity)]
    nlinarith
  have hCge : Real.log 3 + |Cρ| + 1 + 1 / (4 * c ^ 2) ≤ C := le_max_right _ _
  have hC1 : 1 ≤ C := le_max_left _ _
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1g : 1 ≤ 1 / γ n := by rw [le_div_iff₀ hγ]; linarith
  calc ⟪bsMul (W n) (k n) w, w⟫_ℝ ≤ (a + 1 / γ n) * m ^ 2 + γ n / 4 := hle'
    _ ≤ (Real.log 3 + T + |Cρ| / γ n + 1 / γ n) * m ^ 2 + 1 / (4 * c ^ 2) * m ^ 2 / γ n := by
        gcongr
    _ ≤ C * m ^ 2 * (T + 1 / γ n) := by
        have e : (Real.log 3 + T + |Cρ| / γ n + 1 / γ n) * m ^ 2 + 1 / (4 * c ^ 2) * m ^ 2 / γ n
            = m ^ 2 * (T + Real.log 3 + (|Cρ| + 1 + 1 / (4 * c ^ 2)) * (1 / γ n)) := by ring
        rw [e]
        have hm2 : 0 ≤ m ^ 2 := sq_nonneg _
        have : T + Real.log 3 + (|Cρ| + 1 + 1 / (4 * c ^ 2)) * (1 / γ n) ≤ C * (T + 1 / γ n) := by
          have hT0 : 0 ≤ T := by
            obtain ⟨c0, hc0', hT'⟩ := H.depth_large
            have := hT' n
            by_contra h; push Not at h; nlinarith
          have : Real.log 3 ≤ Real.log 3 * (1 / γ n) := le_mul_of_one_le_right hlog3 h1g
          nlinarith [abs_nonneg Cρ]
        nlinarith

open scoped InnerProductSpace in
/-- The neutral part of the field of a cell: `‖Q₀ B_W(k) √W_i‖² ≤ C m_i` (cross-cell
log-moment argument). -/
theorem ComponentHyp.cross_cell_bound (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      ‖(chargeSpace (H.cell n))ᗮ.starProjection
          (bsMul (W n) (k n) (sqrtL2 (H.cell n i)))‖ ^ 2 ≤ C * mass (H.cell n i) Set.univ := by
  exact cross_cell_bound_proof H

open scoped InnerProductSpace in
/-- Upper half of `(depth)`: `τ ≤ C T`. -/
theorem ComponentHyp.depth_upper (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), responseDepth (W n) (k n) ≤ C * Real.log (1 / k n) := by
  obtain ⟨C1, hC1⟩ := H.diag_bound hh
  obtain ⟨C2, hC2⟩ := H.cross_cell_bound hh
  obtain ⟨c, C, hc, hmass⟩ := H.cell_mass
  obtain ⟨c0, hc0, hT⟩ := H.depth_large
  set C1' := max C1 0
  set C2' := max C2 0
  refine ⟨2 * Real.pi * (2 * C2' / (c * c0) + C1' + C1' / c0), ?_⟩
  filter_upwards [component_setup H hh, hC1, hC2] with n hset h1 h2
  obtain ⟨X, hS, hs⟩ := hset
  obtain ⟨i, hi⟩ := H.slowest n
  have hγ := H.γ_pos n
  set A := bsMul (W n) (k n)
  set Cs := chargeSpace (H.cell n)
  set v := sqrtL2 (W n)
  set w := sqrtL2 (H.cell n i)
  set m := mass (H.cell n i) Set.univ
  set T := Real.log (1 / k n)
  have hm : c * γ n ≤ m := (hmass n i).1
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hc hγ) hm
  have hT0 : c0 / γ n ≤ T := by rw [div_le_iff₀ hγ]; linarith [hT n]
  have hTpos : 0 < T := lt_of_lt_of_le (div_pos hc0 hγ) hT0
  set e := Csᗮ.starProjection (A w)
  have hw : ∀ q ∈ Csᗮ, ⟪w, q⟫_ℝ = 0 := fun q hq =>
    (Submodule.mem_orthogonal _ q).1 hq _ (Submodule.subset_span ⟨i, rfl⟩)
  have hPC : ∀ q ∈ Csᗮ, ⟪A w - e, q⟫_ℝ = 0 := by
    intro q hq
    have := Csᗮ.sub_starProjection_mem_orthogonal (A w)
    rw [real_inner_comm]
    exact this q hq
  have hcharge : ∀ q ∈ Csᗮ, ⟪w - (A w - e), q⟫_ℝ = 0 := fun q hq => by
    rw [inner_sub_left, hw q hq, hPC q hq, sub_zero]
  have hBw : (1 - A) w = (w - (A w - e)) - e := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; abel
  have key := hS.inner_sq_le_of_neutral_part hs (H.sqrtL2_orth n) hcharge hBw
  rw [H.inner_sqrtL2_cell n i] at key
  have hBww : ⟪(1 - A) w, w⟫_ℝ = m - ⟪A w, w⟫_ℝ := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    rw [H.norm_sqrtL2_cell_sq n i]
  rw [hBww] at key
  set P := -⟪v, bsInv (W n) (k n) v⟫_ℝ
  have hdiag : ⟪A w, w⟫_ℝ ≤ C1' * m ^ 2 * (T + 1 / γ n) :=
    (h1 i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity))
  have hneu : ‖e‖ ^ 2 ≤ C2' * m := (h2 i).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0.le)
  set D := ‖e‖ ^ 2 / (1 / 2) - (m - ⟪A w, w⟫_ℝ)
  have hD : D ≤ 2 * C2' * m + C1' * m ^ 2 * (T + 1 / γ n) := by
    simp only [D]; nlinarith
  have hPD : m ^ 2 ≤ P * D := key
  have hPpos : 0 < P := by
    by_contra hP; push Not at hP
    have hP0 : 0 ≤ P := by
      have := hS.inner_S_le_X hs v
      rw [hS.X_eq_zero (H.sqrtL2_orth n), inner_zero_right] at this
      simp only [P]; linarith
    have : P = 0 := le_antisymm hP hP0
    rw [this, zero_mul] at hPD
    nlinarith
  have hτ : responseDepth (W n) (k n) = 2 * Real.pi / P := by
    simp only [responseDepth, P]; rw [div_neg, neg_div]
  rw [hτ]
  have hC1 : 0 ≤ C1' := le_max_right _ _
  have hC2 : 0 ≤ C2' := le_max_right _ _
  have hm2 : 0 < m ^ 2 := by positivity
  have hstep1 : 2 * Real.pi / P ≤ 2 * Real.pi * D / m ^ 2 := by
    rw [div_le_div_iff₀ hPpos hm2]
    have := mul_le_mul_of_nonneg_left hPD (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  have h1g : 1 / γ n ≤ T / c0 := by
    rw [div_le_div_iff₀ hγ hc0]; linarith [hT n]
  have hmT : 1 ≤ m * (T / (c * c0)) := by
    rw [mul_div_assoc', le_div_iff₀ (mul_pos hc hc0), one_mul]
    have : c * c0 ≤ c * (γ n * T) := mul_le_mul_of_nonneg_left (hT n) hc.le
    nlinarith
  have e1 : 2 * C2' * m ≤ 2 * C2' * (T / (c * c0)) * m ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmT (by positivity : (0 : ℝ) ≤ 2 * C2' * m)
    nlinarith
  have e2 : C1' * m ^ 2 * (T + 1 / γ n) ≤ C1' * m ^ 2 * (T + T / c0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hDle : D ≤ (2 * C2' / (c * c0) + C1' + C1' / c0) * T * m ^ 2 := by
    have e3 : (2 * C2' / (c * c0) + C1' + C1' / c0) * T * m ^ 2 =
        2 * C2' * (T / (c * c0)) * m ^ 2 + C1' * m ^ 2 * (T + T / c0) := by ring
    rw [e3]; linarith
  have hstep2 : 2 * Real.pi * D / m ^ 2 ≤
      2 * Real.pi * (2 * C2' / (c * c0) + C1' + C1' / c0) * T := by
    rw [div_le_iff₀ hm2]
    have := mul_le_mul_of_nonneg_left hDle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  exact hstep1.trans hstep2

/-- `(depth)`: `(1 - o(1)) ℓ' ≤ τ ≤ C T`, `ℓ' = T - log S'`. -/
theorem depth_bounds (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (1 - ε) * (Real.log (1 / k n) - Real.log (S' n)) ≤ responseDepth (W n) (k n)) ∧
    ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), responseDepth (W n) (k n) ≤ C * Real.log (1 / k n) := by
  exact ⟨depth_lower_proof H hh H.far_mass, H.depth_upper hh⟩

end LTFixedRank
