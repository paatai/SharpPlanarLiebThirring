import LTFixedRank.Tree.Completions.TopDefs
import LTFixedRank.Shallow.Blocks
import LTFixedRank.Selection.Cells.Split

/-!
# Structure and block estimates of the top node

Paper, Sections 5.4 and 6.1. For the top blocks `A_{ik}(t) = √Y_i R^𝒲_{e^t} √Y_k`: unit charge
vectors, masses `(4π + o(1))γ`, symmetry and compactness of the blocks, and the block estimates
`(blocks)` in operator norm on the window (from the Hilbert–Schmidt forms of `Shallow/Blocks`).

The block estimates split the kernel `√Y_i(x) Γ(x,y) √Y_k(y)` into the constant part
`c √Y_i(x) √Y_k(y)`, a rank-one operator `c |√Y_i⟩⟨√Y_k|`, and a remainder whose
Hilbert–Schmidt norm is the quantity bounded in `blocks_neutral`/`blocks_mixed`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

namespace ShallowCells

variable (C : ShallowCells F)

/-! ### Rank-one operators and the charge vectors -/

theorem rankOneOp_apply (v w f : L2) : rankOneOp v w f = ⟪w, f⟫_ℝ • v := by
  simp [rankOneOp]

theorem rankOneOp_smul (a b : ℝ) (v w : L2) :
    rankOneOp (a • v) (b • w) = (a * b) • rankOneOp v w := by
  ext1 f
  simp only [rankOneOp_apply, ContinuousLinearMap.smul_apply, inner_smul_left, smul_smul,
    RCLike.conj_to_real]
  ring_nf

theorem neutralProj_apply (w f : L2) : neutralProj w f = f - ⟪w, f⟫_ℝ • w := by
  simp [neutralProj, rankOneOp_apply]

theorem norm_neutralProj_le {w : L2} (hw : ‖w‖ = 1) : ‖neutralProj w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [neutralProj_apply, one_mul]
  have h : ‖f - ⟪w, f⟫_ℝ • w‖ ^ 2 = ‖f‖ ^ 2 - ⟪w, f⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw, one_pow, mul_one, real_inner_comm w f]
    ring
  have h2 : ‖f - ⟪w, f⟫_ℝ • w‖ ^ 2 ≤ ‖f‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪w, f⟫_ℝ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem neutralProj_comp_rankOne {w v : L2} (hw : ‖w‖ = 1) {a : ℝ} (hv : v = a • w) (u : L2) :
    neutralProj w ∘L rankOneOp v u = 0 := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, rankOneOp_apply, map_smul, neutralProj_apply, hv,
    inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one, sub_self, smul_zero,
    ContinuousLinearMap.zero_apply]
  simp

theorem memLp_sqrtY (n : ℕ) (i : Fin F.q) : MemLp (fun x => Real.sqrt (C.Y n i x)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (C.Y_meas n i).sqrt.aestronglyMeasurable).2 ?_
  refine (C.Y_int n i).congr (Eventually.of_forall fun x => ?_)
  show C.Y n i x = ‖Real.sqrt (C.Y n i x)‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (C.Y_nonneg n i x)]

theorem sqrtY_eq (n : ℕ) (i : Fin F.q) : C.sqrtY n i = (C.memLp_sqrtY n i).toLp _ := by
  simp [sqrtY, C.memLp_sqrtY n i]

theorem coeFn_sqrtY (n : ℕ) (i : Fin F.q) :
    (C.sqrtY n i : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (C.Y n i x) := by
  rw [C.sqrtY_eq]; exact MemLp.coeFn_toLp _

theorem norm_sqrtY_sq (n : ℕ) (i : Fin F.q) : ‖C.sqrtY n i‖ ^ 2 = C.topMass n i := by
  rw [Cells.norm_sq_L2, topMass]
  refine integral_congr_ae ((C.coeFn_sqrtY n i).mono fun x hx => ?_)
  simp only [hx, Real.sq_sqrt (C.Y_nonneg n i x)]

theorem topMass_nonneg (n : ℕ) (i : Fin F.q) : 0 ≤ C.topMass n i :=
  integral_nonneg (C.Y_nonneg n i)

theorem norm_sqrtY (n : ℕ) (i : Fin F.q) : ‖C.sqrtY n i‖ = Real.sqrt (C.topMass n i) := by
  rw [← C.norm_sqrtY_sq, Real.sqrt_sq (norm_nonneg _)]

theorem unitL2_norm : ‖(unitL2 : L2)‖ = 1 := by
  have hex : ∃ v : L2, ‖v‖ = 1 := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    set e : L2 := indicatorConstLp 2 (s := Metric.ball (0 : Plane) 1) measurableSet_ball
      (measure_ball_lt_top).ne (1 : ℝ)
    have he : e ≠ 0 := by
      intro h
      have := congrArg (fun f : L2 => ‖f‖) h
      simp only [norm_zero, e] at this
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)] at this
      simp only [norm_one, one_mul] at this
      have hpos : 0 < (volume : Measure Plane).real (Metric.ball 0 1) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
      have : (0 : ℝ) < (volume : Measure Plane).real (Metric.ball 0 1) ^
          (1 / (2 : ℝ≥0∞).toReal) := Real.rpow_pos_of_pos hpos _
      linarith
    refine ⟨‖e‖⁻¹ • e, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he)]
  simp only [unitL2, hex, dite_true]
  exact hex.choose_spec

/-- The charge vectors are unit vectors. -/
theorem topW_norm : ∀ n i, ‖C.topW n i‖ = 1 := by
  intro n i
  unfold topW
  split_ifs with h
  · exact unitL2_norm
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem sqrtY_eq_smul_topW (n : ℕ) (i : Fin F.q) :
    C.sqrtY n i = Real.sqrt (C.topMass n i) • C.topW n i := by
  unfold topW
  split_ifs with h
  · have : ‖C.sqrtY n i‖ = 0 := by rw [h, norm_zero]
    rw [h, ← C.norm_sqrtY, this, zero_smul]
  · rw [← C.norm_sqrtY, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- The masses are `(4π + o(1)) γ`. -/
theorem top_mass : ∀ i ∈ (Finset.univ : Finset (Fin F.q)),
    IsO1 fun n => C.topMass n i / (4 * Real.pi * T.γ n) - 1 := by
  intro i _
  refine (C.mass i).congr fun n => ?_
  simp only [LTFixedRank.mass, topMass, setIntegral_univ]

/-! ### The kernel decomposition -/

theorem isBoundedKernel_sqrtY_prod (n : ℕ) (i k : Fin F.q) :
    IsBoundedKernel volume (fun x y => Real.sqrt (C.Y n i x) * Real.sqrt (C.Y n k y)) := by
  have h2 : ∀ i, ∫⁻ x, ‖Real.sqrt (C.Y n i x)‖ₑ ^ 2 ≠ ⊤ := fun i => by
    have : ∫⁻ x, ‖Real.sqrt (C.Y n i x)‖ₑ ^ 2 = ∫⁻ x, ENNReal.ofReal (C.Y n i x) :=
      lintegral_congr fun x => Cells.enorm_sqrt_sq (C.Y_nonneg n i x)
    rw [this]
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall (C.Y_nonneg n i))).1
      (C.Y_int n i).2).ne
  exact Cells.isBoundedKernel_prod (C.Y_meas n i).sqrt (C.Y_meas n k).sqrt (h2 i) (h2 k)

theorem kernelOp_sqrtY_prod (n : ℕ) (i k : Fin F.q) :
    kernelOp volume (fun x y => Real.sqrt (C.Y n i x) * Real.sqrt (C.Y n k y)) =
      rankOneOp (C.sqrtY n i) (C.sqrtY n k) := by
  refine kernelOp_eq_of_ae_eq (μ := (volume : Measure Plane)) _ fun f => ?_
  rw [rankOneOp_apply]
  have hin : ⟪C.sqrtY n k, f⟫_ℝ = ∫ y, Real.sqrt (C.Y n k y) * f y := by
    rw [L2.inner_def]
    refine integral_congr_ae ((C.coeFn_sqrtY n k).mono fun y hy => ?_)
    simp [hy, mul_comm]
  filter_upwards [Lp.coeFn_smul ⟪C.sqrtY n k, f⟫_ℝ (C.sqrtY n i), C.coeFn_sqrtY n i] with x h1 h2
  rw [h1, Pi.smul_apply, h2, hin, kernelApply, smul_eq_mul, ← integral_mul_const]
  congr 1; ext y; ring

/-- The decomposition `A_{ik} = c |√Y_i⟩⟨√Y_k| + K_rem` with `‖K_rem‖ ≤ M` if
`∫∫ Y_i Y_k (Γ - c)² ≤ M²`. -/
theorem topBlock_decomp (n : ℕ) (i k : Fin F.q) (t c M : ℝ) (hM : 0 ≤ M)
    (hΓ : IsBoundedKernel volume (resolventKernel (C.bg n) (Real.exp t)))
    (hhs : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n k y *
      (resolventKernel (C.bg n) (Real.exp t) x y - c) ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ‖C.topBlock n i k t - c • rankOneOp (C.sqrtY n i) (C.sqrtY n k)‖ ≤ M := by
  set rem : Plane → Plane → ℝ := fun x y => Real.sqrt (C.Y n i x) *
    (resolventKernel (C.bg n) (Real.exp t) x y - c) * Real.sqrt (C.Y n k y)
  have hremm : AEStronglyMeasurable (Function.uncurry rem) (volume.prod volume) :=
    (((C.Y_meas n i).sqrt.comp measurable_fst).aestronglyMeasurable.mul
      (hΓ.aestronglyMeasurable.sub aestronglyMeasurable_const)).mul
      ((C.Y_meas n k).sqrt.comp measurable_snd).aestronglyMeasurable
  obtain ⟨hrb, hrn⟩ := hs_kernel_bound hremm hM (le_trans (le_of_eq (lintegral_congr fun x =>
    lintegral_congr fun y => by
      congr 1
      simp only [rem, mul_pow, Real.sq_sqrt (C.Y_nonneg n i x), Real.sq_sqrt (C.Y_nonneg n k y)]
      ring)) hhs)
  have hdec : (fun x y => Real.sqrt (C.Y n i x) * resolventKernel (C.bg n) (Real.exp t) x y *
      Real.sqrt (C.Y n k y)) =
      c • (fun x y => Real.sqrt (C.Y n i x) * Real.sqrt (C.Y n k y)) + rem := by
    ext x y; simp only [rem, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have htop : C.topBlock n i k t = c • rankOneOp (C.sqrtY n i) (C.sqrtY n k) +
      kernelOp volume rem := by
    rw [topBlock, hdec, kernelOp_add (Cells.isBoundedKernel_smul c (C.isBoundedKernel_sqrtY_prod n i k))
      hrb, kernelOp_smul c (C.isBoundedKernel_sqrtY_prod n i k), C.kernelOp_sqrtY_prod]
  rw [htop, add_sub_cancel_left]
  exact hrn

/-- The enlarged top window `[lo - 1, hi + 1]` lies in the shallow window. -/
theorem exp_mem_window_wide {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (C.topLo n - 1) (C.topHi n + 1)) :
    Real.exp t ∈ shallowWindow (T.γ n) (F.h n) := by
  have hh : 0 < F.h n := by
    have hm : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
    exact div_pos (T.k_pos n (by omega) le_rfl) (T.k_pos n (by omega) hm)
  constructor
  · have := Real.exp_le_exp.2 ht.1
    rwa [topLo, add_sub_cancel_right, Real.exp_log (by positivity)] at this
  · have := Real.exp_le_exp.2 ht.2
    rwa [topHi, sub_add_cancel, Real.exp_log (by positivity)] at this

theorem exp_mem_window {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (C.topLo n) (C.topHi n)) :
    Real.exp t ∈ shallowWindow (T.γ n) (F.h n) :=
  C.exp_mem_window_wide ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `(blocks)`, neutral part, in operator norm: `‖Q_i A_ii‖ = o(1)` on the window. -/
theorem topBlock_neutral : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n),
    ∀ i ∈ (Finset.univ : Finset (Fin F.q)), ‖neutralProj (C.topW n i) ∘L C.topBlock n i i t‖ ≤ ε := by
  intro ε hε
  filter_upwards [blocks_neutral C (ε ^ 2) (by positivity), bg_kernel_bounds C] with n hn hbg
    t ht i _
  have hu := C.exp_mem_window ht
  obtain ⟨c, hc⟩ := hn _ hu i
  have hΓ := C.bg_isBoundedKernel n (Real.exp_pos t) (hbg _ hu).1
  have hdec := C.topBlock_decomp n i i t c ε hε.le hΓ hc
  have hzero : neutralProj (C.topW n i) ∘L (c • rankOneOp (C.sqrtY n i) (C.sqrtY n i)) = 0 := by
    rw [ContinuousLinearMap.comp_smul, neutralProj_comp_rankOne (C.topW_norm n i)
      (C.sqrtY_eq_smul_topW n i)]
    ext1 f
    simp
  have : neutralProj (C.topW n i) ∘L C.topBlock n i i t = neutralProj (C.topW n i) ∘L
      (C.topBlock n i i t - c • rankOneOp (C.sqrtY n i) (C.sqrtY n i)) := by
    rw [ContinuousLinearMap.comp_sub, hzero, sub_zero]
  rw [this]
  calc ‖neutralProj (C.topW n i) ∘L (C.topBlock n i i t - c • rankOneOp (C.sqrtY n i) (C.sqrtY n i))‖
      ≤ ‖neutralProj (C.topW n i)‖ * ‖C.topBlock n i i t - c • rankOneOp (C.sqrtY n i) (C.sqrtY n i)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ε := mul_le_mul (norm_neutralProj_le (C.topW_norm n i)) hdec (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε

/-- `(blocks)`, mixed part, in operator norm:
`A_{ik} = m_{ik} K(e^t D_{ik}) |w_i⟩⟨w_k| + o(γ K(e^t D_{ik}))` on the window. -/
theorem topBlock_mixed : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n),
    ∀ i ∈ (Finset.univ : Finset (Fin F.q)), ∀ k ∈ (Finset.univ : Finset (Fin F.q)), i ≠ k →
      ‖C.topBlock n i k t - (chargeWeight (C.topMass n) i k *
          besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)) • rankOneOp (C.topW n i) (C.topW n k)‖ ≤
        ε * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) := by
  intro ε hε
  filter_upwards [blocks_mixed C ε hε, bg_kernel_bounds C] with n hn hbg t ht i _ k _ hik
  have hu := C.exp_mem_window ht
  have hΓ := C.bg_isBoundedKernel n (Real.exp_pos t) (hbg _ hu).1
  have hM : 0 ≤ ε * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) :=
    mul_nonneg (mul_nonneg hε.le (T.γ_pos n).le) (besselK0_nonneg _)
  have hdec := C.topBlock_decomp n i k t _ _ hM hΓ (hn _ hu i k hik)
  have hrank : freeKernel (Real.exp t) (C.x n i - C.x n k) • rankOneOp (C.sqrtY n i) (C.sqrtY n k) =
      (chargeWeight (C.topMass n) i k * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)) •
        rankOneOp (C.topW n i) (C.topW n k) := by
    rw [C.sqrtY_eq_smul_topW n i, C.sqrtY_eq_smul_topW n k, rankOneOp_smul, smul_smul]
    congr 1
    simp only [freeKernel, chargeWeight]
    rw [Real.sqrt_mul (C.topMass_nonneg n i)]
    field_simp
  rw [← hrank]
  exact hdec

/-! ### Symmetry and compactness -/

theorem isBoundedKernel_zero' : IsBoundedKernel volume (0 : Plane → Plane → ℝ) :=
  Cells.isBoundedKernel_of_bound (k := 0) measurable_const (C := 0) (fun f g hf hg => by simp)

/-- At every `t`, either `-e^{2t}` is not an eigenvalue of `-Δ - 𝒲`, or all blocks vanish
(no weak resolvent: then the resolvent and its kernel vanish). -/
theorem noEigen_or_topBlock_zero (n : ℕ) (t : ℝ) :
    NoEigenAt (C.bg n) (Real.exp t) ∨ ∀ i k, C.topBlock n i k t = 0 := by
  by_cases h : ∃ S : L2 →L[ℝ] L2, SolvesWeak (C.bg n) (Real.exp t) S
  · left
    obtain ⟨S, hS⟩ := h
    exact noEigenAt_of_solvesWeak (T.γ_pos n) (C.bg_measurable n) (C.bg_nonneg n) (C.bg_memLp n)
      (Real.exp_pos t) hS
  right
  have hR : resolvent (C.bg n) (Real.exp t) = 0 := by
    simp only [resolvent]
    split_ifs with h'
    · exact absurd ⟨_, h'.choose_spec⟩ h
    · rfl
  have hK : ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel (C.bg n) (Real.exp t) p.1 p.2 = 0 := by
    simp only [resolventKernel]
    split_ifs with hk
    · have := ae_eq_of_kernelOp_eq hk.choose_spec.1 isBoundedKernel_zero'
        (by rw [hk.choose_spec.2, hR, kernelOp_zero])
      filter_upwards [this] with p hp
      exact hp
    · exact Eventually.of_forall fun p => rfl
  intro i k
  rw [topBlock]
  have : kernelOp volume (fun x y => Real.sqrt (C.Y n i x) *
      resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n k y)) =
      kernelOp volume (0 : Plane → Plane → ℝ) := by
    refine kernelOp_congr ?_
    filter_upwards [hK] with p hp
    show Real.sqrt (C.Y n i p.1) * resolventKernel (C.bg n) (Real.exp t) p.1 p.2 *
      Real.sqrt (C.Y n k p.2) = 0
    rw [hp]; ring
  rw [this, kernelOp_zero]

theorem sqrtY_ae_bdd (n : ℕ) (i : Fin F.q) :
    ∃ M : ℝ, ∀ᵐ x ∂volume, |Real.sqrt (C.Y n i x)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := (F.dominated_V' n (C.Y_meas n i) (C.Y_nonneg n i)
    (fun x => (C.Y_le_U n i x).trans (F.U_le_V' n x))).2.1
  refine ⟨Real.sqrt M, hM.mono fun x hx => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hx

theorem isBoundedKernel_topBlock (n : ℕ) (i k : Fin F.q) (t : ℝ)
    (hne : NoEigenAt (C.bg n) (Real.exp t)) :
    IsBoundedKernel volume (fun x y => Real.sqrt (C.Y n i x) *
      resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n k y)) := by
  obtain ⟨Ma, hMa⟩ := C.sqrtY_ae_bdd n i
  obtain ⟨Mb, hMb⟩ := C.sqrtY_ae_bdd n k
  exact (C.bg_isBoundedKernel n (Real.exp_pos t) hne).mul_mul (C.Y_meas n i).sqrt
    (C.Y_meas n k).sqrt hMa hMb

/-- The blocks are symmetric: `A_{ik}* = A_{ki}`. -/
theorem topBlock_symm : ∀ n i k t (x y : L2),
    ⟪C.topBlock n i k t x, y⟫_ℝ = ⟪x, C.topBlock n k i t y⟫_ℝ := by
  intro n i k t x y
  rcases C.noEigen_or_topBlock_zero n t with hne | h0
  · have hb := C.isBoundedKernel_topBlock n i k t hne
    have hsym := resolventKernel_symm (T.γ_pos n) (C.bg_memLp n) (C.bg_integrable n)
      (C.bg_measurable n) (C.bg_nonneg n) (Real.exp_pos t) hne
    have hadj : ContinuousLinearMap.adjoint (C.topBlock n i k t) = C.topBlock n k i t := by
      rw [topBlock, adjoint_kernelOp hb, topBlock]
      refine kernelOp_congr ?_
      filter_upwards [hsym] with p hp
      have hp' : resolventKernel (C.bg n) (Real.exp t) p.1 p.2 =
          resolventKernel (C.bg n) (Real.exp t) p.2 p.1 := hp
      show Real.sqrt (C.Y n i p.2) * resolventKernel (C.bg n) (Real.exp t) p.2 p.1 *
        Real.sqrt (C.Y n k p.1) = Real.sqrt (C.Y n k p.1) *
          resolventKernel (C.bg n) (Real.exp t) p.1 p.2 * Real.sqrt (C.Y n i p.2)
      rw [hp']; ring
    rw [← hadj, ContinuousLinearMap.adjoint_inner_right]
  · rw [h0 i k, h0 k i]; simp

/-- The blocks are compact (Hilbert–Schmidt: `Γ = G + ⟪√𝒲 G, S √𝒲 G⟫` with bounded
`‖√𝒲 G(x - ·)‖`, `Y_i` integrable and a.e. bounded). -/
theorem topBlock_compact : ∀ n i k t, IsCompactOperator (C.topBlock n i k t) := by
  intro n i k t
  rcases C.noEigen_or_topBlock_zero n t with hne | h0
  swap
  · rw [h0 i k]; exact isCompactOperator_zero
  set u := Real.exp t with hudef
  have hu : 0 < u := Real.exp_pos t
  have hγ := T.γ_pos n
  set W := C.bg n
  have hrep := resolventKernel_eq_bsInv hγ (C.bg_memLp n) (C.bg_integrable n)
    (C.bg_measurable n) (C.bg_nonneg n) hu hne
  set B := ((ResolventKernel.aBound (T.γ n) u W) ^ (1 / 2 : ℝ)).toReal
  have hB : ∀ x, ‖sqrtWG W u x‖ ≤ B := fun x =>
    ResolventKernel.norm_sqrtWG_le hγ (C.bg_memLp n) (C.bg_measurable n) (C.bg_nonneg n) hu x
  set D := ‖bsInv W u‖ * B * B
  have hΓ : ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      |resolventKernel W u p.1 p.2| ≤ freeKernel u (p.1 - p.2) + D := by
    filter_upwards [hrep] with p hp
    rw [hp]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg
      (freeKernel_nonneg _ _))) ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := (bsInv W u).le_opNorm (sqrtWG W u p.2)
    calc ‖sqrtWG W u p.1‖ * ‖bsInv W u (sqrtWG W u p.2)‖
        ≤ B * (‖bsInv W u‖ * B) := by
          have hB0 : 0 ≤ B := (norm_nonneg (sqrtWG W u p.1)).trans (hB _)
          exact mul_le_mul (hB _) (h1.trans (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)))
            (norm_nonneg _) hB0
      _ = D := by simp only [D]; ring
  have hb := C.isBoundedKernel_topBlock n i k t hne
  set k₀ : Plane → Plane → ℝ := fun x y => Real.sqrt (C.Y n i x) *
    resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n k y) with hk₀
  obtain ⟨M, hM0, hM⟩ := (F.dominated_V' n (C.Y_meas n k) (C.Y_nonneg n k)
    (fun x => (C.Y_le_U n k x).trans (F.U_le_V' n x))).2.1
  -- the dominating function
  set Fd : Plane × Plane → ℝ := fun p => 2 * M * (C.Y n i p.1 * freeKernel u (p.1 - p.2) ^ 2) +
    2 * D ^ 2 * (C.Y n i p.1 * C.Y n k p.2) with hFd
  have hGm : Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
    (measurable_freeKernel u).comp measurable_sub
  have hF1 : Integrable fun p : Plane × Plane => C.Y n i p.1 * freeKernel u (p.1 - p.2) ^ 2 := by
    refine ⟨(((C.Y_meas n i).comp measurable_fst).mul (hGm.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
      mul_nonneg (C.Y_nonneg n i _) (sq_nonneg _))]
    rw [show volume = (volume : Measure Plane).prod (volume : Measure Plane) from rfl,
      lintegral_prod (fun p : Plane × Plane => ENNReal.ofReal (C.Y n i p.1 *
        freeKernel u (p.1 - p.2) ^ 2))
      ((((C.Y_meas n i).comp measurable_fst).mul (hGm.pow_const 2)).ennreal_ofReal.aemeasurable)]
    have hG2 : Integrable fun y : Plane => freeKernel u y ^ 2 := by
      have := integrable_freeKernel_rpow hu (show (1 : ℝ) ≤ 2 by norm_num)
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp
    set c := ∫⁻ y, ENNReal.ofReal (freeKernel u y ^ 2)
    have hc : c ≠ ⊤ := ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
      sq_nonneg _)).1 hG2.2).ne
    have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * freeKernel u (x - y) ^ 2) =
        ENNReal.ofReal (C.Y n i x) * c := fun x => by
      have h1 : ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) ^ 2) = c :=
        lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (freeKernel u y ^ 2)) x
      rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y => ENNReal.ofReal_mul (C.Y_nonneg n i x)
    simp only [hin]
    rw [lintegral_mul_const' _ _ hc]
    exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (C.Y_nonneg n i))).1 (C.Y_int n i).2) hc.lt_top
  have hF2 : Integrable fun p : Plane × Plane => C.Y n i p.1 * C.Y n k p.2 :=
    (C.Y_int n i).mul_prod (C.Y_int n k)
  have hFdi : Integrable Fd := (hF1.const_mul _).add (hF2.const_mul _)
  have hMp : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), C.Y n k p.2 ≤ M :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae hM
  have hdom : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), ‖Function.uncurry k₀ p‖ ^ 2 ≤ Fd p := by
    filter_upwards [hΓ, hMp] with p hp hMk
    rw [Real.norm_eq_abs, sq_abs]
    show (Real.sqrt (C.Y n i p.1) * resolventKernel (C.bg n) (Real.exp t) p.1 p.2 *
      Real.sqrt (C.Y n k p.2)) ^ 2 ≤ 2 * M * (C.Y n i p.1 * freeKernel u (p.1 - p.2) ^ 2) +
        2 * D ^ 2 * (C.Y n i p.1 * C.Y n k p.2)
    rw [mul_pow, mul_pow, Real.sq_sqrt (C.Y_nonneg n i _), Real.sq_sqrt (C.Y_nonneg n k _)]
    have hY1 := C.Y_nonneg n i p.1
    have hY2 := C.Y_nonneg n k p.2
    have hG0 := freeKernel_nonneg u (p.1 - p.2)
    have hsq : resolventKernel (C.bg n) (Real.exp t) p.1 p.2 ^ 2 ≤
        2 * freeKernel u (p.1 - p.2) ^ 2 + 2 * D ^ 2 := by
      have h := sq_le_sq' (neg_le_of_abs_le hp) (le_of_abs_le hp)
      nlinarith [sq_nonneg (freeKernel u (p.1 - p.2) - D)]
    have e1 : C.Y n i p.1 * resolventKernel (C.bg n) (Real.exp t) p.1 p.2 ^ 2 * C.Y n k p.2 ≤
        C.Y n i p.1 * (2 * freeKernel u (p.1 - p.2) ^ 2 + 2 * D ^ 2) * C.Y n k p.2 := by
      gcongr
    have e2 : C.Y n i p.1 * (2 * freeKernel u (p.1 - p.2) ^ 2) * C.Y n k p.2 ≤
        C.Y n i p.1 * (2 * freeKernel u (p.1 - p.2) ^ 2) * M :=
      mul_le_mul_of_nonneg_left hMk (by positivity)
    nlinarith
  have hmem : MemLp (Function.uncurry k₀) 2 (volume.prod volume) := by
    refine (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).2 ?_
    refine hFdi.mono' (hb.aestronglyMeasurable.norm.pow 2) (hdom.mono fun p hp => ?_)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [topBlock]
  exact isCompactOperator_kernelOp hmem

/-! ### Projections onto the supports -/

/-- The closed span of the `L²` functions vanishing a.e. on `{Y_i ≤ 0}`. -/
def topSupp (n : ℕ) (i : Fin F.q) : Submodule ℝ L2 :=
  (Submodule.span ℝ {f : L2 | ∀ᵐ x ∂volume, C.Y n i x ≤ 0 → f x = 0}).topologicalClosure

instance (n : ℕ) (i : Fin F.q) : (C.topSupp n i).HasOrthogonalProjection := by
  unfold topSupp; infer_instance

/-- The projection `P_i` of the top node: onto `topSupp`, or the identity if `√Y_i = 0` (then
`w_i` is not supported in `{Y_i > 0}`). -/
def topP (n : ℕ) (i : Fin F.q) : L2 →L[ℝ] L2 :=
  open Classical in
  if C.sqrtY n i = 0 then ContinuousLinearMap.id ℝ L2 else (C.topSupp n i).starProjection

theorem topP_idem (n : ℕ) (i : Fin F.q) : C.topP n i ∘L C.topP n i = C.topP n i := by
  unfold topP
  split_ifs
  · rfl
  · exact Submodule.isIdempotentElem_starProjection _

theorem topP_adj (n : ℕ) (i : Fin F.q) (x y : L2) :
    ⟪C.topP n i x, y⟫_ℝ = ⟪x, C.topP n i y⟫_ℝ := by
  unfold topP
  split_ifs
  · rfl
  · exact Submodule.inner_starProjection_left_eq_right _ x y

theorem topBlock_vanish (n : ℕ) (i k : Fin F.q) (t : ℝ) (f : L2) :
    ∀ᵐ x ∂volume, C.Y n i x ≤ 0 → C.topBlock n i k t f x = 0 := by
  rcases C.noEigen_or_topBlock_zero n t with hne | h0
  · have hb := C.isBoundedKernel_topBlock n i k t hne
    filter_upwards [kernelOp_ae_eq hb f] with x hx hY
    rw [topBlock, hx]
    simp [kernelApply, Real.sqrt_eq_zero'.2 hY]
  · rw [h0 i k]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx _
    rw [zero_apply, hx]; rfl

theorem topBlock_mem_supp (n : ℕ) (i k : Fin F.q) (t : ℝ) (f : L2) :
    C.topBlock n i k t f ∈ C.topSupp n i :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (C.topBlock_vanish n i k t f))

theorem topBlock_orth (n : ℕ) (i k : Fin F.q) (t : ℝ) {h : L2} (hh : h ∈ (C.topSupp n k)ᗮ) :
    C.topBlock n i k t h = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), C.topBlock_symm]
  exact ((C.topSupp n k).mem_orthogonal' h).1 hh _ (C.topBlock_mem_supp n k i t _)

/-- `A_{ik} = P_i A_{ik} P_k`. -/
theorem topBlock_proj (n : ℕ) (i k : Fin F.q) (t : ℝ) :
    C.topP n i ∘L C.topBlock n i k t ∘L C.topP n k = C.topBlock n i k t := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : C.topBlock n i k t (C.topP n k f) = C.topBlock n i k t f := by
    unfold topP
    split_ifs
    · rfl
    · have := C.topBlock_orth n i k t ((C.topSupp n k).sub_starProjection_mem_orthogonal f)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
  rw [h1]
  unfold topP
  split_ifs
  · rfl
  · exact Submodule.starProjection_eq_self_iff.2 (C.topBlock_mem_supp n i k t f)

/-- `P_i w_i = w_i`. -/
theorem topW_proj (n : ℕ) (i : Fin F.q) : C.topP n i (C.topW n i) = C.topW n i := by
  unfold topP topW
  split_ifs
  · rfl
  · refine Submodule.starProjection_eq_self_iff.2 (Submodule.smul_mem _ _ ?_)
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    filter_upwards [C.coeFn_sqrtY n i] with x hx hY
    rw [hx, Real.sqrt_eq_zero'.2 hY]

end ShallowCells

end LTFixedRank
