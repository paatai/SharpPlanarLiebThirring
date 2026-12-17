import LTSmallExp.Trace.Isolation
import LTFixedRank.Analysis.Cutoff
import LTFixedRank.Analysis.LogCutoff

/-!
# Testing the free-kernel form (paper, lines 860–872)

For points `y_l` and weights `v_l` let `N(v) = Σ v_l v_m P(|y_l - y_m|)` (`besselForm`); it is
`4π ‖F‖²` for `F = Σ v_l G_1(· - y_l)`, `G_1` the free kernel. Since `G_1 * (-Δ + 1)φ = φ` for a
test function `φ`, Cauchy–Schwarz gives

  `(Σ v_l φ(y_l))² ≤ N(v)/(4π) · ‖(-Δ + 1)φ‖²`   (`sq_sum_le_besselForm`),

a substitute for the Fourier description of `N`. With a fixed cutoff `χ` (`χ = 1` on `B̄(0,1)`,
`χ = 0` off `B(0,2)`) and the product rule for `Δ(χf)`: for points in the closed unit disk and `f`
smooth on `B(0,3)` with `|f|, |∇f|, |Δf| ≤ a` on `B̄(0,2)`, `(Σ v_l f(y_l))² ≤ K a² N(v)` with an
absolute constant `K` (`exists_testing_bound`). It is applied to the constant `1`, to the plane
waves `cos⟨w,·⟩ - 1`, `sin⟨w,·⟩` (`|Δ| ≤ |w|²`) and to the harmonic function
`log|· - P| - log|P|` for `|P| ≥ 4` (`exists_testing_waves`, `exists_testing_log`).
-/

open MeasureTheory Metric Set Filter
open scoped Laplacian ContDiff RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local.Cluster

open LTFixedRank (besselPInt freeKernel pb d2)

section Form

variable {ι : Type*} [Fintype ι]

/-- `N(v) = Σ_{l,m} v_l v_m P(|y_l - y_m|)`. -/
def besselForm (y : ι → Plane) (v : ι → ℝ) : ℝ :=
  ∑ l, ∑ m, v l * v m * besselPInt ‖y l - y m‖

theorem integral_sq_eq_besselForm (y : ι → Plane) (v : ι → ℝ) :
    ∫ x, (∑ a, v a * freeKernel 1 (x - y a)) ^ 2 = besselForm y v / (4 * Real.pi) := by
  rw [(Trace.Isolation.integral_sum_sq y one_pos v).2]
  simp only [one_mul, one_pow, mul_one, besselForm]

theorem besselForm_nonneg (y : ι → Plane) (v : ι → ℝ) : 0 ≤ besselForm y v := by
  have h := integral_sq_eq_besselForm y v
  have h0 : 0 ≤ ∫ x, (∑ a, v a * freeKernel 1 (x - y a)) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  rw [h] at h0
  have hπ : 0 < 4 * Real.pi := by positivity
  exact (div_nonneg_iff.1 h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hπ)

/-- Cauchy–Schwarz in `L²(ℝ²)`. -/
theorem sq_integral_mul_le {f g : Plane → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ z, f z * g z) ^ 2 ≤ (∫ z, f z ^ 2) * ∫ z, g z ^ 2 := by
  have hfg : Integrable (fun z => f z * g z) := hf.integrable_mul hg
  have hf2 := hf.integrable_sq
  have hg2 := hg.integrable_sq
  have h : ∀ t : ℝ,
      0 ≤ (∫ z, f z ^ 2) * (t * t) + (-2 * ∫ z, f z * g z) * t + ∫ z, g z ^ 2 := by
    intro t
    have e1 : (fun z => (t * f z - g z) ^ 2) =
        fun z => (t * t) * f z ^ 2 + ((-2 * t) * (f z * g z) + g z ^ 2) := by
      funext z; ring
    have i1 : Integrable (fun z => (t * t) * f z ^ 2) := hf2.const_mul _
    have i2 : Integrable (fun z => (-2 * t) * (f z * g z)) := hfg.const_mul _
    have i3 : Integrable (fun z => (-2 * t) * (f z * g z) + g z ^ 2) := i2.add hg2
    have e2 : ∫ z, (t * f z - g z) ^ 2 =
        (∫ z, f z ^ 2) * (t * t) + (-2 * ∫ z, f z * g z) * t + ∫ z, g z ^ 2 := by
      rw [e1, integral_add i1 i3, integral_add i2 hg2, integral_const_mul, integral_const_mul]
      ring
    rw [← e2]
    exact integral_nonneg fun z => sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- **Testing**: `(Σ v_l φ(y_l))² ≤ N(v)/(4π) · ‖(-Δ + 1)φ‖²`. -/
theorem sq_sum_le_besselForm (y : ι → Plane) (v : ι → ℝ) {φ : Plane → ℝ}
    (hφ : φ ∈ LTFixedRank.testFunctions) :
    (∑ l, v l * φ (y l)) ^ 2 ≤
      besselForm y v / (4 * Real.pi) * ∫ z, (-(Δ φ z) + 1 ^ 2 * φ z) ^ 2 := by
  set F : Plane → ℝ := fun x => ∑ a, v a * freeKernel 1 (x - y a) with hFdef
  set ψ : Plane → ℝ := fun z => -(Δ φ z) + 1 ^ 2 * φ z with hψdef
  set Sψ := -Δ (LTFixedRank.FreeKernel.testSchwartz hφ) +
    (((1 : ℝ) ^ 2 : ℝ) : ℂ) • LTFixedRank.FreeKernel.testSchwartz hφ
  have hψS : ∀ z, ψ z = (Sψ z).re := fun z => by
    simp only [Sψ, LTFixedRank.FreeKernel.resolvent_testSchwartz, Complex.ofReal_re, ψ]
  have hψ : MemLp ψ 2 := by
    have h := (Sψ.memLp 2 volume).re
    refine h.ae_eq (Eventually.of_forall fun z => ?_)
    simp only [hψS]
    rfl
  have hF : MemLp F 2 := memLp_finsetSum _ fun a _ =>
    (LTFixedRank.memLp_freeKernel_shift one_pos (y a)).const_mul (v a)
  have hpair := fun a => LTFixedRank.freeKernel_resolvent_pair one_pos hφ (y a)
  have hFψe : ∀ x, F x * ψ x = ∑ a, v a * (freeKernel 1 (x - y a) * ψ x) := by
    intro x
    simp only [F, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hFψ : ∫ x, F x * ψ x = ∑ l, v l * φ (y l) := by
    simp_rw [hFψe]
    rw [integral_finsetSum _ fun a _ => (hpair a).1.const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, (hpair a).2]
  calc (∑ l, v l * φ (y l)) ^ 2 = (∫ x, F x * ψ x) ^ 2 := by rw [hFψ]
    _ ≤ (∫ x, F x ^ 2) * ∫ x, ψ x ^ 2 := sq_integral_mul_le hF hψ
    _ = _ := by rw [hFdef, integral_sq_eq_besselForm]

end Form

/-! ### The cutoff -/

/-- The bump `χ = 1` on `B̄(0,1)`, vanishing off `B(0,2)`. -/
def cutoffBump : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩

theorem cutoffBump_mem : (⇑cutoffBump : Plane → ℝ) ∈ LTFixedRank.testFunctions :=
  ⟨cutoffBump.contDiff, cutoffBump.hasCompactSupport⟩

theorem cutoffBump_eq_one {z : Plane} (hz : ‖z‖ ≤ 1) : cutoffBump z = 1 :=
  cutoffBump.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)

theorem cutoffBump_eq_zero {z : Plane} (hz : 2 ≤ ‖z‖) : cutoffBump z = 0 :=
  cutoffBump.zero_of_le_dist (by rw [dist_zero_right]; exact hz)

theorem cutoffBump_eventually_zero {z : Plane} (hz : 2 < ‖z‖) :
    (fun x => cutoffBump x) =ᶠ[nhds z] fun _ => 0 := by
  have hopen : IsOpen {x : Plane | 2 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hz] with x hx
  exact cutoffBump_eq_zero (le_of_lt hx)

theorem abs_sum_fderiv_mul_le {L M : Plane →L[ℝ] ℝ} {A a : ℝ} (hL : ‖L‖ ≤ A) (hM : ‖M‖ ≤ a) :
    |∑ i, L (pb i) * M (pb i)| ≤ 2 * (A * a) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hL
  have h1 : ∀ i, |L (pb i) * M (pb i)| ≤ A * a := by
    intro i
    have hn : ‖pb i‖ = 1 := pb.orthonormal.1 i
    have hLi : |L (pb i)| ≤ A := by
      have := L.le_opNorm (pb i)
      rw [hn, mul_one, Real.norm_eq_abs] at this
      exact this.trans hL
    have hMi : |M (pb i)| ≤ a := by
      have := M.le_opNorm (pb i)
      rw [hn, mul_one, Real.norm_eq_abs] at this
      exact this.trans hM
    rw [abs_mul]
    exact mul_le_mul hLi hMi (abs_nonneg _) hA
  calc |∑ i, L (pb i) * M (pb i)| ≤ ∑ i, |L (pb i) * M (pb i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, A * a := Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * (A * a) := by simp

/-- **The testing bound** for functions smooth near the support of the cutoff. -/
theorem exists_testing_bound : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (y : ι → Plane), (∀ l, ‖y l‖ ≤ 1) → ∀ (v : ι → ℝ)
      (f : Plane → ℝ) (a : ℝ),
      (∀ z ∈ ball (0 : Plane) 3, ContDiffAt ℝ (⊤ : ℕ∞) f z) →
      (∀ z ∈ closedBall (0 : Plane) 2, |f z| ≤ a ∧ ‖fderiv ℝ f z‖ ≤ a ∧ |Δ f z| ≤ a) →
      (∑ l, v l * f (y l)) ^ 2 ≤ K * a ^ 2 * besselForm y v := by
  set χ : Plane → ℝ := ⇑cutoffBump with hχdef
  obtain ⟨A, hA0, hA1, hA2⟩ := LTFixedRank.exists_bound_cutoff cutoffBump_mem
  refine ⟨(2 + 5 * A) ^ 2, by positivity, ?_⟩
  intro ι _ y hy v f a hf hb
  have ha : 0 ≤ a := (abs_nonneg _).trans (hb 0 (mem_closedBall_self zero_le_two)).1
  set φ : Plane → ℝ := fun z => χ z * f z with hφdef
  -- `χ f` is a test function
  have hφ : φ ∈ LTFixedRank.testFunctions := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, cutoffBump_mem.2.mul_right⟩
    by_cases hz : z ∈ ball (0 : Plane) 3
    · exact cutoffBump.contDiffAt.mul (hf z hz)
    · have hz' : 2 < ‖z‖ := by
        rw [mem_ball, dist_zero_right, not_lt] at hz; linarith
      have hev : φ =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [cutoffBump_eventually_zero hz'] with x hx
        simp only [φ, χ, hx, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- the pointwise bound for `(-Δ + 1)(χ f)`
  set c : ℝ := ((2 + 5 * A) * a) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hzero : ∀ z, z ∉ closedBall (0 : Plane) 2 → (-(Δ φ z) + 1 ^ 2 * φ z) ^ 2 = 0 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    have hev : φ =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [cutoffBump_eventually_zero hz] with x hx
      simp only [φ, χ, hx, zero_mul]
    rw [Trace.Isolation.laplacian_eq_zero_of_eventuallyEq hev, hev.eq_of_nhds]
    simp
  have hbound : ∀ z, (-(Δ φ z) + 1 ^ 2 * φ z) ^ 2 ≤ c := by
    intro z
    by_cases hz : z ∈ closedBall (0 : Plane) 2
    · obtain ⟨hf0, hf1, hf2⟩ := hb z hz
      have hz3 : z ∈ ball (0 : Plane) 3 := by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [mem_ball, dist_zero_right]; linarith
      have hχ2 : ContDiffAt ℝ 2 χ z := cutoffBump.contDiffAt
      have hf2' : ContDiffAt ℝ 2 f z := (hf z hz3).of_le (by simp)
      have hlap := LTFixedRank.laplacian_mul hχ2 hf2'
      have hχ0 : 0 ≤ χ z := cutoffBump.nonneg
      have hχ1 : χ z ≤ 1 := cutoffBump.le_one
      have hsum := abs_sum_fderiv_mul_le (hA1 z) hf1
      have hΔχ := hA2 z
      have key : |-(Δ φ z) + 1 ^ 2 * φ z| ≤ (2 + 5 * A) * a := by
        rw [show Δ φ z = Δ (fun z => χ z * f z) z from rfl, hlap]
        have e1 : |χ z * Δ f z| ≤ a := by
          rw [abs_mul, abs_of_nonneg hχ0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχ1).trans hf2
        have e2 : |f z * Δ χ z| ≤ a * A := by
          rw [abs_mul]; exact mul_le_mul hf0 hΔχ (abs_nonneg _) ha
        have e3 : |1 ^ 2 * φ z| ≤ a := by
          simp only [one_pow, one_mul, φ, abs_mul, abs_of_nonneg hχ0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχ1).trans hf0
        set S := ∑ i, fderiv ℝ χ z (pb i) * fderiv ℝ f z (pb i)
        calc |-(χ z * Δ f z + 2 * S + f z * Δ χ z) + 1 ^ 2 * φ z|
            ≤ |χ z * Δ f z| + 2 * |S| + |f z * Δ χ z| + |1 ^ 2 * φ z| := by
              have h1 := abs_add_le (-(χ z * Δ f z + 2 * S + f z * Δ χ z)) (1 ^ 2 * φ z)
              have h2 := abs_add_le (χ z * Δ f z + 2 * S) (f z * Δ χ z)
              have h3 := abs_add_le (χ z * Δ f z) (2 * S)
              have h4 : |2 * S| = 2 * |S| := by rw [abs_mul, abs_two]
              rw [abs_neg] at h1
              linarith
          _ ≤ a + 2 * (2 * (A * a)) + a * A + a := by linarith
          _ = (2 + 5 * A) * a := by ring
      calc (-(Δ φ z) + 1 ^ 2 * φ z) ^ 2 = |-(Δ φ z) + 1 ^ 2 * φ z| ^ 2 := (sq_abs _).symm
        _ ≤ ((2 + 5 * A) * a) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) key 2
    · rw [hzero z hz]; exact hc0
  have hint : ∫ z, (-(Δ φ z) + 1 ^ 2 * φ z) ^ 2 ≤ c * (Real.pi * 2 ^ 2) :=
    LTFixedRank.integral_le_of_bound hc0 hbound zero_le_two hzero
  have htest := sq_sum_le_besselForm y v hφ
  have hval : ∀ l, φ (y l) = f (y l) := fun l => by
    simp only [φ, χ, cutoffBump_eq_one (hy l), one_mul]
  simp only [hval] at htest
  have hN := besselForm_nonneg y v
  calc (∑ l, v l * f (y l)) ^ 2
      ≤ besselForm y v / (4 * Real.pi) * ∫ z, (-(Δ φ z) + 1 ^ 2 * φ z) ^ 2 := htest
    _ ≤ besselForm y v / (4 * Real.pi) * (c * (Real.pi * 2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (2 + 5 * A) ^ 2 * a ^ 2 * besselForm y v := by
        rw [hc]; field_simp; ring

/-! ### Plane waves and the logarithm -/

theorem hasFDerivAt_comp_inner {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (w z : Plane) :
    HasFDerivAt (fun x : Plane => h ⟪w, x⟫) (h' ⟪w, z⟫ • innerSL ℝ w) z :=
  (hd _).comp_hasFDerivAt z (innerSL ℝ w).hasFDerivAt

theorem norm_fderiv_comp_inner {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (w z : Plane) :
    ‖fderiv ℝ (fun x : Plane => h ⟪w, x⟫) z‖ = |h' ⟪w, z⟫| * ‖w‖ := by
  rw [(hasFDerivAt_comp_inner hd w z).fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]

theorem laplacian_comp_inner {h h' h'' : ℝ → ℝ} (hC : ContDiff ℝ 2 h)
    (hd : ∀ t, HasDerivAt h (h' t) t) (hd' : ∀ t, HasDerivAt h' (h'' t) t) (w z : Plane) :
    Δ (fun x : Plane => h ⟪w, x⟫) z = h'' ⟪w, z⟫ * ‖w‖ ^ 2 := by
  have hfd : ∀ x v, fderiv ℝ (fun x : Plane => h ⟪w, x⟫) x v = h' ⟪w, x⟫ * ⟪w, v⟫ := by
    intro x v
    rw [(hasFDerivAt_comp_inner hd w x).fderiv]
    simp [innerSL_apply_apply]
  have hd2 : ∀ v, d2 (fun x : Plane => h ⟪w, x⟫) v z = h'' ⟪w, z⟫ * ⟪w, v⟫ ^ 2 := by
    intro v
    have e1 : (fun x => fderiv ℝ (fun x : Plane => h ⟪w, x⟫) x v) =
        fun x => h' ⟪w, x⟫ * ⟪w, v⟫ := by
      funext x; exact hfd x v
    rw [d2, e1, ((hasFDerivAt_comp_inner hd' w z).mul_const ⟪w, v⟫).fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hC2 : ContDiffAt ℝ 2 (fun x : Plane => h ⟪w, x⟫) z :=
    (hC.comp (innerSL ℝ w).contDiff).contDiffAt
  rw [LTFixedRank.laplacian_eq_sum_d2 hC2]
  simp only [hd2, ← Finset.mul_sum]
  have hsum : ∑ i, ⟪w, pb i⟫ ^ 2 = ‖w‖ ^ 2 := by
    have h := pb.sum_inner_mul_inner w w
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (pb i) w]
  rw [hsum]

theorem abs_inner_le_two {w z : Plane} (hz : z ∈ closedBall (0 : Plane) 2) :
    |⟪w, z⟫| ≤ 2 * ‖w‖ := by
  rw [mem_closedBall, dist_zero_right] at hz
  calc |⟪w, z⟫| ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z
    _ ≤ ‖w‖ * 2 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = 2 * ‖w‖ := mul_comm _ _

/-- Testing the constant and the plane waves `cos⟨w,·⟩ - 1`, `sin⟨w,·⟩`. -/
theorem exists_testing_waves : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (y : ι → Plane), (∀ l, ‖y l‖ ≤ 1) → ∀ (v : ι → ℝ) (w : Plane),
      (∑ l, v l) ^ 2 ≤ K * besselForm y v ∧
      (∑ l, v l * (Real.cos ⟪w, y l⟫ - 1)) ^ 2 ≤ K * ‖w‖ ^ 4 * besselForm y v ∧
      (∑ l, v l * Real.sin ⟪w, y l⟫) ^ 2 ≤ K * (‖w‖ ^ 2 + ‖w‖ ^ 4) * besselForm y v := by
  obtain ⟨K, hK, hKb⟩ := exists_testing_bound
  refine ⟨8 * K, by positivity, ?_⟩
  intro ι _ y hy v w
  have hN := besselForm_nonneg y v
  have hw := norm_nonneg w
  refine ⟨?_, ?_, ?_⟩
  · have h := hKb y hy v (fun _ => 1) 1 (fun z _ => contDiffAt_const) fun z _ => by
      simp [InnerProductSpace.laplacian_const]
    simp only [mul_one, one_pow] at h
    nlinarith
  · have hcos : ∀ t, HasDerivAt (fun t => Real.cos t - 1) (-Real.sin t) t :=
      fun t => (Real.hasDerivAt_cos t).sub_const 1
    have hcos' : ∀ t, HasDerivAt (fun t => -Real.sin t) (-Real.cos t) t :=
      fun t => (Real.hasDerivAt_sin t).neg
    have hC : ContDiff ℝ 2 (fun t => Real.cos t - 1) := Real.contDiff_cos.sub contDiff_const
    have h := hKb y hy v (fun x => Real.cos ⟪w, x⟫ - 1) (2 * ‖w‖ ^ 2)
      (fun z _ => ((Real.contDiff_cos.sub contDiff_const).comp
        (innerSL ℝ w).contDiff).contDiffAt) fun z hz => by
      have ht := abs_inner_le_two (w := w) hz
      refine ⟨?_, ?_, ?_⟩
      · have h1 := Real.one_sub_sq_div_two_le_cos (x := ⟪w, z⟫)
        have h2 := Real.cos_le_one ⟪w, z⟫
        rw [abs_of_nonpos (by linarith)]
        have h3 : ⟪w, z⟫ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
        nlinarith
      · rw [norm_fderiv_comp_inner hcos w z, abs_neg]
        calc |Real.sin ⟪w, z⟫| * ‖w‖ ≤ |⟪w, z⟫| * ‖w‖ :=
              mul_le_mul_of_nonneg_right Real.abs_sin_le_abs hw
          _ ≤ 2 * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right ht hw
          _ = 2 * ‖w‖ ^ 2 := by ring
      · rw [laplacian_comp_inner hC hcos hcos' w z, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg ‖w‖)]
        have := Real.abs_cos_le_one ⟪w, z⟫
        nlinarith [sq_nonneg ‖w‖]
    calc (∑ l, v l * (Real.cos ⟪w, y l⟫ - 1)) ^ 2 ≤ K * (2 * ‖w‖ ^ 2) ^ 2 * besselForm y v := h
      _ ≤ 8 * K * ‖w‖ ^ 4 * besselForm y v := by
          have : K * (2 * ‖w‖ ^ 2) ^ 2 = 4 * K * ‖w‖ ^ 4 := by ring
          rw [this]
          have h4 : 0 ≤ K * ‖w‖ ^ 4 * besselForm y v := by positivity
          nlinarith
  · have hsin : ∀ t, HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin
    have hsin' : ∀ t, HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos
    have h := hKb y hy v (fun x => Real.sin ⟪w, x⟫) (2 * ‖w‖ + ‖w‖ ^ 2)
      (fun z _ => (Real.contDiff_sin.comp (innerSL ℝ w).contDiff).contDiffAt) fun z hz => by
      have ht := abs_inner_le_two (w := w) hz
      refine ⟨?_, ?_, ?_⟩
      · calc |Real.sin ⟪w, z⟫| ≤ |⟪w, z⟫| := Real.abs_sin_le_abs
          _ ≤ 2 * ‖w‖ + ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
      · rw [norm_fderiv_comp_inner hsin w z]
        have := Real.abs_cos_le_one ⟪w, z⟫
        nlinarith [sq_nonneg ‖w‖]
      · rw [laplacian_comp_inner Real.contDiff_sin hsin hsin' w z, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg ‖w‖)]
        have := Real.abs_sin_le_one ⟪w, z⟫
        nlinarith [sq_nonneg ‖w‖]
    calc (∑ l, v l * Real.sin ⟪w, y l⟫) ^ 2 ≤ K * (2 * ‖w‖ + ‖w‖ ^ 2) ^ 2 * besselForm y v := h
      _ ≤ 8 * K * (‖w‖ ^ 2 + ‖w‖ ^ 4) * besselForm y v := by
          have h1 : (2 * ‖w‖ + ‖w‖ ^ 2) ^ 2 ≤ 8 * (‖w‖ ^ 2 + ‖w‖ ^ 4) := by
            nlinarith [sq_nonneg (‖w‖ ^ 2 - 2 * ‖w‖)]
          have h2 : 0 ≤ K * besselForm y v := by positivity
          nlinarith

theorem abs_log_le_two_mul {t : ℝ} (ht : 1 / 2 ≤ t) : |Real.log t| ≤ 2 * |t - 1| := by
  have htpos : 0 < t := by linarith
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 htpos)
    rw [Real.log_inv] at h
    have h1 : t⁻¹ - 1 ≤ 2 * |t - 1| := by
      rcases le_or_gt t 1 with h1 | h1
      · rw [abs_of_nonpos (by linarith)]
        have : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ htpos (by norm_num)]; linarith
        have e : t⁻¹ - 1 = (1 - t) * t⁻¹ := by field_simp
        rw [e]; nlinarith [inv_pos.2 htpos]
      · have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        have := abs_nonneg (t - 1)
        linarith
    linarith
  · have h := Real.log_le_sub_one_of_pos htpos
    linarith [le_abs_self (t - 1), abs_nonneg (t - 1)]

/-- Testing the harmonic function `log|· - P| - log|P|` for `|P| ≥ 4`. -/
theorem exists_testing_log : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (y : ι → Plane), (∀ l, ‖y l‖ ≤ 1) → ∀ (v : ι → ℝ) (P : Plane),
      4 ≤ ‖P‖ →
      (∑ l, v l * (Real.log ‖y l - P‖ - Real.log ‖P‖)) ^ 2 ≤ K * ‖P‖⁻¹ ^ 2 * besselForm y v := by
  obtain ⟨K, hK, hKb⟩ := exists_testing_bound
  refine ⟨16 * K, by positivity, ?_⟩
  intro ι _ y hy v P hP
  have hP0 : 0 < ‖P‖ := by linarith
  have hne : ∀ z ∈ ball (0 : Plane) 3, z - P ≠ 0 := by
    intro z hz h
    rw [mem_ball, dist_zero_right] at hz
    rw [sub_eq_zero] at h
    rw [h] at hz; linarith
  have hfar : ∀ z ∈ closedBall (0 : Plane) 2, ‖P‖ / 2 ≤ ‖z - P‖ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have := norm_sub_norm_le P z
    rw [norm_sub_rev] at this
    linarith
  set f : Plane → ℝ := fun x => Real.log ‖x - P‖ - Real.log ‖P‖ with hfdef
  have hfC : ∀ z ∈ ball (0 : Plane) 3, ContDiffAt ℝ (⊤ : ℕ∞) f z := by
    intro z hz
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Plane => ‖x - P‖) z :=
      (contDiffAt_norm ℝ (hne z hz)).comp z (contDiffAt_id.sub contDiffAt_const)
    exact ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 (hne z hz))).comp z h1).sub contDiffAt_const
  have h := hKb y hy v f (4 * ‖P‖⁻¹) hfC fun z hz => by
    have hz3 : z ∈ ball (0 : Plane) 3 := by
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right]; linarith
    have hzP := hne z hz3
    have hzPn : 0 < ‖z - P‖ := norm_pos_iff.2 hzP
    have hfz := hfar z hz
    refine ⟨?_, ?_, ?_⟩
    · -- `|log(|z - P|/|P|)| ≤ 2 |z|/|P|`
      have hz' : ‖z‖ ≤ 2 := by rwa [mem_closedBall, dist_zero_right] at hz
      have ht : 1 / 2 ≤ ‖z - P‖ / ‖P‖ := by
        rw [le_div_iff₀ hP0]; linarith
      have hlog := abs_log_le_two_mul ht
      rw [Real.log_div hzPn.ne' hP0.ne'] at hlog
      have hd : |‖z - P‖ / ‖P‖ - 1| ≤ 2 * ‖P‖⁻¹ := by
        have e : ‖z - P‖ / ‖P‖ - 1 = (‖z - P‖ - ‖P‖) * ‖P‖⁻¹ := by field_simp
        rw [e, abs_mul, abs_of_pos (inv_pos.2 hP0)]
        have h1 : |‖z - P‖ - ‖P‖| ≤ ‖z‖ := by
          have := abs_norm_sub_norm_le (z - P) (-P)
          simpa [sub_neg_eq_add] using this
        exact mul_le_mul_of_nonneg_right (h1.trans hz') (inv_nonneg.2 hP0.le)
      show |Real.log ‖z - P‖ - Real.log ‖P‖| ≤ 4 * ‖P‖⁻¹
      linarith
    · -- `|∇f(z)| = 1/|z - P|`
      have hfd : fderiv ℝ f z = fderiv ℝ (fun x : Plane => Real.log ‖x‖) (z - P) := by
        have e : f = fun x => (fun y : Plane => Real.log ‖y‖) (x - P) - Real.log ‖P‖ := rfl
        rw [e, fderiv_sub_const]
        exact fderiv_comp_sub (f := fun y : Plane => Real.log ‖y‖) P
      rw [hfd, LTFixedRank.norm_fderiv_radial hzP
        (Real.differentiableAt_log (norm_ne_zero_iff.2 hzP)), Real.deriv_log,
        abs_of_pos (inv_pos.2 hzPn)]
      calc ‖z - P‖⁻¹ ≤ (‖P‖ / 2)⁻¹ := inv_anti₀ (by positivity) hfz
        _ = 2 * ‖P‖⁻¹ := by field_simp
        _ ≤ 4 * ‖P‖⁻¹ := by nlinarith [inv_pos.2 hP0]
    · -- `Δf = 0`
      have hΔ : Δ f z = 0 := by
        have e : f = (fun x : Plane => (fun y : Plane => Real.log ‖y‖) (x - P)) -
            fun _ => Real.log ‖P‖ := rfl
        have hc2 : ContDiffAt ℝ 2 (fun x : Plane => (fun y : Plane => Real.log ‖y‖) (x - P)) z :=
          (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hzP)).comp z
            ((contDiffAt_norm ℝ hzP).comp z (contDiffAt_id.sub contDiffAt_const))
        rw [e, hc2.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const,
          Pi.zero_apply, sub_zero,
          Trace.Isolation.laplacian_comp_sub (fun y : Plane => Real.log ‖y‖) P z]
        have hr : 0 < ‖z - P‖ := hzPn
        have hlog2 : ContDiffAt ℝ 2 Real.log ‖z - P‖ := Real.contDiffAt_log.2 hr.ne'
        have hd2 : HasDerivAt (deriv Real.log) (-(‖z - P‖ ^ 2)⁻¹) ‖z - P‖ := by
          rw [Real.deriv_log']
          exact hasDerivAt_inv hr.ne'
        rw [LTFixedRank.laplacian_radial hzP hlog2 hd2, Real.deriv_log]
        field_simp
        ring
      rw [hΔ, abs_zero]
      positivity
  calc (∑ l, v l * (Real.log ‖y l - P‖ - Real.log ‖P‖)) ^ 2
      ≤ K * (4 * ‖P‖⁻¹) ^ 2 * besselForm y v := h
    _ = 16 * K * ‖P‖⁻¹ ^ 2 * besselForm y v := by ring

end LTSmallExp.Local.Cluster
