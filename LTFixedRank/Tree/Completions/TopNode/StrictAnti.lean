import LTFixedRank.Tree.Completions.TopBlocks
import LTFixedRank.Shallow.Blocks.Strip
import LTFixedRank.Screen.Component.CapEnergyH1
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# The strict crossing direction at the top node

Paper, Section 6.1, `(strict)` for the top blocks `A_{ik}(t) = √Y_i R_{e^t}^𝒲 √Y_k`. At a point
`t` of the window, with `u = e^t` and `B_i = R_u √Y_i` (kernel `Γ_u(x, y) √Y_i(y)`), the
spectral-parameter identity of `Shallow/Blocks/Strip.lean` gives
`∂_t A_{ik}(t) = -2u² B_i* B_k` (`hasDerivAt_blkA`), so
`⟪∂_t A x, x⟫ = -2u² ‖Σ_i B_i x_i‖²`. If `Σ_i B_i x_i = 0`, then testing against
`h = (-Δ + u² - 𝒲) φ` (so `R_u h = φ`) gives `∫ φ Σ_i √Y_i x_i = 0` for every test function `φ`,
hence `Σ_i √Y_i x_i = 0` a.e.; the cores have disjoint supports and `x_i` vanishes off
`{Y_i > 0}`, so `x = 0`. The support property is assumed only for `√Y_i ≠ 0`, which holds
eventually (`μ_i = (4π + o(1))γ`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

section Deriv

theorem hasDerivAt_shiftForm (A₀ M₁ L Bk R : L2 →L[ℝ] L2) (t₀ : ℝ) :
    HasDerivAt (fun s => A₀ - (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • M₁ +
        (Real.exp s ^ 2 - Real.exp t₀ ^ 2) ^ 2 •
          (L ∘L (R ∘L Ring.inverse (1 + (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • R)) ∘L Bk))
      (-(2 * Real.exp t₀ ^ 2) • M₁) t₀ := by
  have hc0 : Real.exp t₀ ^ 2 - Real.exp t₀ ^ 2 = 0 := sub_self _
  have hz : ∀ X : L2 →L[ℝ] L2, (0 : ℝ) • X = 0 := fun X => zero_smul ℝ X
  have hc : HasDerivAt (fun s => Real.exp s ^ 2 - Real.exp t₀ ^ 2) (2 * Real.exp t₀ ^ 2) t₀ := by
    have := ((Real.hasDerivAt_exp t₀).pow 2).sub_const (Real.exp t₀ ^ 2)
    convert this using 1; push_cast; ring
  have hM₂ : DifferentiableAt ℝ (fun s => L ∘L (R ∘L
      Ring.inverse (1 + (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • R)) ∘L Bk) t₀ := by
    have hcd : ContDiff ℝ ⊤ fun s : ℝ => Real.exp s ^ 2 - Real.exp t₀ ^ 2 :=
      (Real.contDiff_exp.pow 2).sub contDiff_const
    have hc1 : ‖(-(Real.exp t₀ ^ 2 - Real.exp t₀ ^ 2)) • R‖ < 1 := by
      rw [hc0, neg_zero, hz, norm_zero]; norm_num
    have h1 : ContDiffAt ℝ ⊤ Ring.inverse (1 + (Real.exp t₀ ^ 2 - Real.exp t₀ ^ 2) • R) := by
      have := contDiffAt_ringInverse ℝ (n := ⊤) (Units.oneSub _ hc1)
      rwa [oneSub_coe_eq hc1] at this
    have hinv : ContDiffAt ℝ ⊤
        (fun s : ℝ => Ring.inverse (1 + (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • R)) t₀ := by
      have hlin : ContDiffAt ℝ ⊤ (fun s : ℝ => (1 : L2 →L[ℝ] L2) +
          (Real.exp s ^ 2 - Real.exp t₀ ^ 2) • R) t₀ :=
        contDiffAt_const.add (hcd.contDiffAt.smul contDiffAt_const)
      have h2 := h1.comp t₀ hlin
      exact h2
    exact (contDiffAt_const.clm_comp ((contDiffAt_const.clm_comp hinv).clm_comp
      contDiffAt_const)).differentiableAt (by simp)
  have h := ((hasDerivAt_const t₀ A₀).sub (hc.smul_const M₁)).add ((hc.pow 2).smul hM₂.hasDerivAt)
  convert h using 1
  simp only [hc0, Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hz,
    Nat.reduceSub, pow_one, mul_zero, zero_mul, zero_sub, add_zero]
  exact neg_smul (2 * Real.exp t₀ ^ 2) M₁

variable {γ : ℝ} {W Yi Yk : Plane → ℝ} {t₀ C₀ K : ℝ}

/-- `∂_t A(t₀) = -2u² B_i* B_k`, `B = R_u √Y`, `u = e^{t₀}`. -/
theorem hasDerivAt_blkA (hγ : 0 < γ) (H : BaseHyp γ W Yi Yk t₀ C₀ K) :
    HasDerivAt (blkA W Yi Yk)
      (-(2 * Real.exp t₀ ^ 2) • (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)))) t₀ :=
  (hasDerivAt_shiftForm _ _ _ _ _ t₀).congr_of_eventuallyEq
    (blkA_eventuallyEq hγ H (by simpa using stripRadius_pos H.C₀_pos))

end Deriv

/-- Vectors fixed by the projection onto the closed span of the functions vanishing a.e. on
`{Y ≤ 0}` vanish a.e. on `{Y ≤ 0}`. -/
theorem ae_zero_of_starProjection_eq {Y : Plane → ℝ} (hY : Measurable Y) {y : L2}
    (hy : (Submodule.span ℝ {f : L2 | ∀ᵐ x ∂volume, Y x ≤ 0 → f x = 0}).topologicalClosure.starProjection
      y = y) :
    ∀ᵐ x ∂volume, Y x ≤ 0 → y x = 0 := by
  set ind : Plane → ℝ := {x | Y x ≤ 0}.indicator 1
  have hm : Measurable ind := measurable_const.indicator (measurableSet_le hY measurable_const)
  have hb : ∀ x, |ind x| ≤ 1 := fun x => by
    by_cases hx : x ∈ {x | Y x ≤ 0}
    · simp [ind, Set.indicator_of_mem hx]
    · simp [ind, Set.indicator_of_notMem hx]
  set M := mulL2 ind hm hb
  have key : ∀ f : L2, M f = 0 ↔ ∀ᵐ x ∂volume, Y x ≤ 0 → f x = 0 := by
    intro f
    rw [Lp.eq_zero_iff_ae_eq_zero]
    constructor
    · intro h
      filter_upwards [h, coeFn_mulL2 hm hb f] with x h1 h2 hx
      rw [h2] at h1
      simpa [ind, Set.indicator_of_mem (show x ∈ {x | Y x ≤ 0} from hx)] using h1
    · intro h
      filter_upwards [h, coeFn_mulL2 hm hb f] with x h1 h2
      rw [h2]
      by_cases hx : Y x ≤ 0
      · simp [h1 hx]
      · simp [ind, Set.indicator_of_notMem (show x ∉ {x | Y x ≤ 0} from hx)]
  have hle : (Submodule.span ℝ {f : L2 | ∀ᵐ x ∂volume, Y x ≤ 0 → f x = 0}).topologicalClosure ≤
      M.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ M.isClosed_ker
    rw [Submodule.span_le]
    intro f hf
    simpa using (key f).2 hf
  have hmem : y ∈ (Submodule.span ℝ
      {f : L2 | ∀ᵐ x ∂volume, Y x ≤ 0 → f x = 0}).topologicalClosure :=
    Submodule.starProjection_eq_self_iff.1 hy
  exact (key y).1 (by simpa using hle hmem)

namespace ShallowCells

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} (C : ShallowCells F)

omit C in
private theorem V'_nonneg_sa (n : ℕ) (x : Plane) : 0 ≤ F.V' n x := by
  rw [F.V'_eq]
  exact mul_nonneg (sq_nonneg _) ((T.opt n).admissible.2.1 _)

private theorem Y_le_V'_sa (n : ℕ) (i : Fin F.q) (x : Plane) : C.Y n i x ≤ F.V' n x := by
  rw [C.Y_eq]
  by_cases hx : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n
  · rw [Set.indicator_of_mem hx]
    have hDf : 0 ≤ F.Df n x :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    have hmin : 0 ≤ min (F.V' n x) ((2 * F.Df n x) ^ (1 / T.γ n)) :=
      le_min (V'_nonneg_sa n x) (Real.rpow_nonneg (by positivity) _)
    simp only [FinalStage.U, FinalStage.U₀, FinalStage.Z, Pi.sub_apply,
      Set.indicator_of_mem hx.2]
    linarith
  · rw [Set.indicator_of_notMem hx]; exact V'_nonneg_sa n x

private theorem sqrtY_ae_bdd_sa (n : ℕ) (i : Fin F.q) :
    ∃ M : ℝ, ∀ᵐ x ∂volume, |Real.sqrt (C.Y n i x)| ≤ M := by
  obtain ⟨M, -, hM⟩ :=
    (F.dominated_V' n (C.Y_meas n i) (C.Y_nonneg n i) (C.Y_le_V'_sa n i)).2.1
  exact ⟨Real.sqrt M, hM.mono fun x hx => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hx⟩

private theorem rs_bdd_sa (n : ℕ) (t : ℝ) (hgap : NoEigenAt (C.bg n) (Real.exp t)) (i : Fin F.q) :
    IsBoundedKernel volume
      fun x y => resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n i y) := by
  have hΓ := C.bg_isBoundedKernel n (Real.exp_pos t) hgap
  obtain ⟨M, hM⟩ := C.sqrtY_ae_bdd_sa n i
  have h1 : ∀ᵐ x ∂volume, |(fun _ : Plane => (1 : ℝ)) x| ≤ 1 := ae_of_all _ fun _ => by simp
  exact (hΓ.mul_mul measurable_const (C.Y_meas n i).sqrt h1 hM).congr_ae
    (ae_of_all _ fun p => by simp)

private theorem baseHyp_sa (n : ℕ) (t : ℝ) (hgap : NoEigenAt (C.bg n) (Real.exp t))
    (i k : Fin F.q) : ∃ C₀ K : ℝ, BaseHyp (T.γ n) (C.bg n) (C.Y n i) (C.Y n k) t C₀ K := by
  have hΓ := C.bg_isBoundedKernel n (Real.exp_pos t) hgap
  obtain ⟨Mi, hMi⟩ := C.sqrtY_ae_bdd_sa n i
  obtain ⟨Mk, hMk⟩ := C.sqrtY_ae_bdd_sa n k
  exact ⟨Real.exp t ^ 2 * ‖resolvent (C.bg n) (Real.exp t)‖ + 1,
    Real.exp t * ‖kernelOp volume
      (fun x y => resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n i y))‖ +
    Real.exp t * ‖kernelOp volume
      (fun x y => resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n k y))‖,
    { memLp := C.bg_memLp n
      integrable := C.bg_integrable n
      meas := C.bg_measurable n
      nonneg := C.bg_nonneg n
      gap := hgap
      bi := C.rs_bdd_sa n t hgap i
      bk := C.rs_bdd_sa n t hgap k
      ba := hΓ.mul_mul (C.Y_meas n i).sqrt (C.Y_meas n k).sqrt hMi hMk
      C₀_pos := by positivity
      res := le_add_of_nonneg_right zero_le_one
      ki := le_add_of_nonneg_right (by positivity)
      kk := le_add_of_nonneg_left (by positivity) }⟩

private theorem eventually_sqrtY_ne_sa : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, C.sqrtY n i ≠ 0 := by
  refine eventually_all.2 fun i => ?_
  filter_upwards [(isO1_iff.1 (C.top_mass i (Finset.mem_univ i))) (1 / 2) (by norm_num)]
    with n hn h0
  have hm : C.topMass n i = 0 := by rw [← C.norm_sqrtY_sq, h0, norm_zero]; norm_num
  rw [hm, zero_div, zero_sub, abs_neg, abs_one] at hn
  norm_num at hn

set_option maxHeartbeats 1600000 in
/-- **Strict crossing direction at the top node**: `⟪∂_t A x, x⟫ < 0` for `x ≠ 0` whose
components vanish off the supports of the cores. -/
theorem topBlock_strict_anti (P : ℕ → Fin F.q → L2 →L[ℝ] L2)
    (hP : ∀ n i (y : L2), C.sqrtY n i ≠ 0 → P n i y = y →
      ∀ᵐ x ∂volume, C.Y n i x ≤ 0 → y x = 0) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n), ∀ x : SiteSpace F.q,
      x ≠ 0 → (∀ i ∉ (Finset.univ : Finset (Fin F.q)), x i = 0) → (∀ i, P n i (x i) = x i) →
        ⟪blockOp (fun i i' => deriv (C.topBlock n i i') t) Finset.univ x, x⟫_ℝ < 0 := by
  filter_upwards [bg_kernel_bounds C, C.eventually_sqrtY_ne_sa] with n hbg hne t ht x hx0 _ hPx
  have hu := C.exp_mem_window ht
  have hgap := (hbg _ hu).1
  have hγ := T.γ_pos n
  have hupos : 0 < Real.exp t := Real.exp_pos t
  set B : Fin F.q → L2 →L[ℝ] L2 := fun i => kernelOp volume
    (fun x y => resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n i y)) with hBdef
  -- the derivative
  have hder : ∀ i k, deriv (C.topBlock n i k) t =
      -(2 * Real.exp t ^ 2) • (ContinuousLinearMap.adjoint (B i) ∘L B k) := by
    intro i k
    obtain ⟨C₀, K, H⟩ := C.baseHyp_sa n t hgap i k
    exact (hasDerivAt_blkA hγ H).deriv
  -- the Gram form
  set S : L2 := ∑ i, B i (x i) with hSdef
  have hgram : ⟪blockOp (fun i i' => deriv (C.topBlock n i i') t) Finset.univ x, x⟫_ℝ =
      -(2 * Real.exp t ^ 2) * ‖S‖ ^ 2 := by
    rw [PiLp.inner_apply]
    simp_rw [blockOp_univ_apply, hder]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, sum_inner,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rw [← real_inner_self_eq_norm_sq, hSdef, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner, Finset.mul_sum]
  -- `S ≠ 0`
  have hS : S ≠ 0 := by
    intro hS0
    apply hx0
    have hspec := resolvent_spec hγ (C.bg_memLp n) (C.bg_measurable n) (C.bg_nonneg n) hupos hgap
    have hk := kernelOp_resolventKernel hγ (C.bg_memLp n) (C.bg_integrable n) (C.bg_measurable n)
      (C.bg_nonneg n) hupos hgap
    have hsym := resolventKernel_symm_of_spec hspec hk
    have hFB : FormBounded (C.bg n) := formBounded_of_memLp hγ (C.bg_measurable n) (C.bg_memLp n)
    set g : Plane → ℝ := fun z => ∑ i, Real.sqrt (C.Y n i z) * x i z with hgdef
    have hgi : ∀ i, Integrable fun z => Real.sqrt (C.Y n i z) * x i z := fun i =>
      (C.memLp_sqrtY n i).integrable_mul (Lp.memLp (x i))
    have hgloc : LocallyIntegrable g volume :=
      (integrable_finsetSum _ fun i _ => hgi i).locallyIntegrable
    have hg0 : ∀ᵐ z ∂volume, g z = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hgloc fun φ hφ hφs => ?_
      have hφt : φ ∈ testFunctions := ⟨hφ, hφs⟩
      set φT : testFunctions := ⟨φ, hφt⟩
      obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hφs
      have hWφ : MemLp (fun z => C.bg n z * φ z) 2 :=
        (C.bg_memLp_two n).of_le_mul (c := Bφ)
          ((C.bg_measurable n).aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
          (ae_of_all _ fun z => by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hBφ z) (norm_nonneg _))
      have hYφ : ∀ i, MemLp (fun z => Real.sqrt (C.Y n i z) * φ z) 2 := fun i =>
        (C.memLp_sqrtY n i).of_le_mul (c := Bφ)
          ((C.Y_meas n i).sqrt.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
          (ae_of_all _ fun z => by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hBφ z) (norm_nonneg _))
      set h : L2 := toL2 (ofTest (opU (Real.exp t) φT)) - hWφ.toLp _ with hhdef
      have hsol : ∀ v : H1, innerU (Real.exp t) (ofTest φT) v - formV (C.bg n) (ofTest φT) v =
          ⟪h, toL2 v⟫_ℝ := by
        intro v
        rw [innerU_ofTest, formV_apply hFB, hhdef, inner_sub_left]
        congr 1
        rw [Repulsive.inner_L2_eq]
        refine integral_congr_ae ?_
        filter_upwards [hWφ.coeFn_toLp, MemLp.coeFn_toLp (memLp_of_mem hφt 2)] with z h1 h2
        rw [toL2_ofTest, h1]
        change C.bg n z * (MemLp.toLp φ (memLp_of_mem hφt 2) : Plane → ℝ) z * _ = _
        rw [h2]
      have hRh : resolvent (C.bg n) (Real.exp t) h = toL2 (ofTest φT) :=
        (SolvesWeak.toL2_eq hspec hsol).symm
      have hBh : ∀ i, (ContinuousLinearMap.adjoint (B i) h : Plane → ℝ) =ᵐ[volume]
          fun z => Real.sqrt (C.Y n i z) * φ z := by
        intro i
        have hLA := left_kernel_adjoint (Γv := resolventKernel (C.bg n) (Real.exp t))
          (Y := C.Y n i) hsym (C.rs_bdd_sa n t hgap i)
        rw [hBdef]
        simp only
        rw [← hLA.2]
        filter_upwards [kernelOp_ae_eq hLA.1 h, kernelOp_ae_eq hk.1 h,
          MemLp.coeFn_toLp (memLp_of_mem hφt 2)] with z h1 h2 h3
        rw [h1, kernelApply]
        have e : (fun y => Real.sqrt (C.Y n i z) * resolventKernel (C.bg n) (Real.exp t) z y *
            h y) = fun y => Real.sqrt (C.Y n i z) * (resolventKernel (C.bg n) (Real.exp t) z y *
            h y) := funext fun y => by ring
        rw [e, integral_const_mul]
        congr 1
        rw [← kernelApply, ← h2, hk.2, hRh, toL2_ofTest]
        exact h3
      have hinner : ∀ i, ⟪B i (x i), h⟫_ℝ = ∫ z, x i z * (Real.sqrt (C.Y n i z) * φ z) := by
        intro i
        rw [← ContinuousLinearMap.adjoint_inner_right, Repulsive.inner_L2_eq]
        refine integral_congr_ae ?_
        filter_upwards [hBh i] with z hz
        rw [hz]
      have hsum : ⟪S, h⟫_ℝ = ∫ z, φ z • g z := by
        rw [hSdef, sum_inner]
        simp_rw [hinner]
        rw [← integral_finsetSum Finset.univ
          (f := fun i z => x i z * (Real.sqrt (C.Y n i z) * φ z))
          fun i _ => (Lp.memLp (x i)).integrable_mul (hYφ i)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [hgdef, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [← hsum, hS0, inner_zero_left]
    have hxi : ∀ i, x i = 0 := by
      intro i
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hg0, hP n i (x i) (hne i) (hPx i)] with z hz hsupp
      show x i z = 0
      by_cases hY : C.Y n i z ≤ 0
      · exact hsupp hY
      · have hmem : ∀ k, C.Y n k z ≠ 0 → z ∈ closedBall (C.x n k) (2 * C.rad n) := fun k hk => by
          rw [C.Y_eq] at hk
          exact (Set.mem_of_indicator_ne_zero hk).1
        have hYi : C.Y n i z ≠ 0 := fun h => hY h.le
        have hoth : ∀ k, k ≠ i → C.Y n k z = 0 := fun k hki => by
          by_contra hk
          exact Set.disjoint_left.1 (C.disjoint n hki) (hmem k hk) (hmem i hYi)
        simp only [hgdef] at hz
        rw [Finset.sum_eq_single i (fun k _ hki => by rw [hoth k hki, Real.sqrt_zero, zero_mul])
          (by simp)] at hz
        have hpos : 0 < Real.sqrt (C.Y n i z) := Real.sqrt_pos.2 (lt_of_not_ge hY)
        exact (mul_eq_zero.1 hz).resolve_left hpos.ne'
    exact PiLp.ext fun i => by rw [hxi i]; rfl
  have hpos : 0 < ‖S‖ ^ 2 := pow_pos (norm_pos_iff.2 hS) 2
  have hu2 : 0 < 2 * Real.exp t ^ 2 := by positivity
  rw [hgram]
  have := mul_pos hu2 hpos
  linarith

end ShallowCells

end LTFixedRank
