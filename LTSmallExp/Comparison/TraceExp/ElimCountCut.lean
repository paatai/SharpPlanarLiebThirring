import LTSmallExp.Comparison.TraceExp.ElimDefs

/-!
# Section 10: existence of admissible cutoffs

(paper, lines 1616–1618, 1643–1644.) Admissible cutoffs `ψ, χ` in the sense of
`RealFormData.Cutoffs` exist, with an absolute bound on the first two derivatives.

* `ψ = 1 − Σ_i τ(K⁻¹(· − x_i))`, with a fixed bump `τ` equal to one on the closed ball of radius
  `1/8` and supported in the ball of radius `1/5`. The centers are `K/2`-separated, so near every
  point at most one term is nonzero, and `K ≥ 1` bounds the derivatives of the rescaled bumps by
  those of `τ`.
* `χ = 1_U ⋆ φ`, with `U` the open `5/4`-neighbourhood of the bad squares and `φ` a fixed
  normalized bump supported in the ball of radius `1/2`. Its derivatives are `1_U ⋆ Dφ` and
  `1_U ⋆ D²φ`, bounded by the `L¹` norms of `Dφ` and `D²φ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Convolution

noncomputable section

namespace LTSmallExp.Comparison

namespace ElimCut

/-! ### The cutoff `ψ` -/

/-- The bump `τ`: one on the closed ball of radius `1/8` about `0`, zero outside the ball of
radius `1/5`. -/
def tau : ContDiffBump (0 : Plane) := ⟨1 / 8, 1 / 5, by norm_num, by norm_num⟩

/-- The bump at scale `K` about `c`: `y ↦ τ(K⁻¹(y − c))`. -/
def bump (K : ℝ) (c y : Plane) : ℝ := tau (K⁻¹ • (y - c))

/-- `ψ = 1 − Σ_i τ(K⁻¹(· − x_i))`. -/
def psi {N : ℕ} (K : ℝ) (x : Fin N → Plane) (y : Plane) : ℝ := 1 - ∑ i, bump K (x i) y

theorem contDiff_bump (K : ℝ) (c : Plane) {n : ℕ∞} : ContDiff ℝ n (bump K c) :=
  tau.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul K⁻¹)

theorem bump_eq_one {K : ℝ} (hK : 0 < K) {c y : Plane} (h : dist y c ≤ K / 8) :
    bump K c y = 1 := by
  refine tau.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hK,
    ← dist_eq_norm]
  show K⁻¹ * dist y c ≤ 1 / 8
  rw [inv_mul_le_iff₀ hK]
  linarith

theorem bump_eq_zero {K : ℝ} (hK : 0 < K) {c y : Plane} (h : K / 5 ≤ dist y c) :
    bump K c y = 0 := by
  refine tau.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hK, ← dist_eq_norm]
  show 1 / 5 ≤ K⁻¹ * dist y c
  rw [le_inv_mul_iff₀ hK]
  linarith

theorem bump_eventuallyEq_zero {K : ℝ} (hK : 0 < K) {c y : Plane} (h : K / 5 < dist y c) :
    bump K c =ᶠ[𝓝 y] 0 := by
  have ho : IsOpen {z : Plane | K / 5 < dist z c} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  filter_upwards [ho.mem_nhds h] with z hz
  exact bump_eq_zero hK (le_of_lt hz)

/-- The derivatives of `τ` are bounded. -/
theorem exists_bound_iteratedFDeriv_tau (k : ℕ) :
    ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k tau z‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((tau.contDiff (n := ⊤)).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
    (tau.hasCompactSupport.iteratedFDeriv k).norm
  exact ⟨M, fun z => hM ⟨z, rfl⟩⟩

/-- For `K ≥ 1` the derivatives of the rescaled bump are bounded by those of `τ`. -/
theorem norm_iteratedFDeriv_bump_le {K : ℝ} (hK : 1 ≤ K) (c y : Plane) {k : ℕ} {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ k tau z‖ ≤ M) : ‖iteratedFDeriv ℝ k (bump K c) y‖ ≤ M := by
  have hK0 : 0 < K := by linarith
  let g : Plane →L[ℝ] Plane := K⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hg : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have e : g v = K⁻¹ • v := rfl
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK0), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hK)
  have e : bump K c = fun z => (tau ∘ g) (z - c) := by
    funext z
    simp [bump, g]
  rw [e, iteratedFDeriv_comp_sub, g.iteratedFDeriv_comp_right (tau.contDiff (n := ⊤)) _
    (by exact_mod_cast le_top)]
  calc ‖(iteratedFDeriv ℝ k tau (g (y - c))).compContinuousLinearMap fun _ => g‖
      ≤ ‖iteratedFDeriv ℝ k tau (g (y - c))‖ * ∏ _ : Fin k, ‖g‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ M * 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul (hM _) (pow_le_one₀ (norm_nonneg _) hg) (by positivity)
          ((norm_nonneg _).trans (hM 0))
    _ = M := mul_one M

variable {N : ℕ} {K : ℝ} {x : Fin N → Plane}

theorem contDiff_psi {n : ℕ∞} : ContDiff ℝ n (psi K x) :=
  contDiff_const.sub (ContDiff.sum fun i _ => contDiff_bump K (x i))

/-- Near a point within `K/4` of `x_i`, only the `i`-th bump survives. -/
theorem psi_eventuallyEq_of_lt (hK : 0 < K)
    (hsep : Pairwise fun i j => K / 2 ≤ dist (x i) (x j)) {i : Fin N} {y : Plane}
    (hy : dist y (x i) < K / 4) : psi K x =ᶠ[𝓝 y] fun z => 1 - bump K (x i) z := by
  have h : ∀ᶠ z in 𝓝 y, ∀ j, j ≠ i → bump K (x j) z = 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun z h => absurd hj h
    · have h1 := hsep hj
      have h2 := dist_triangle_left (x j) (x i) y
      filter_upwards [bump_eventuallyEq_zero hK (c := x j) (y := y) (by linarith)] with z hz _
      exact hz
  filter_upwards [h] with z hz
  simp only [psi]
  rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (fun hi => absurd (Finset.mem_univ i) hi)]

/-- Beyond `K/4` from every center all bumps vanish nearby. -/
theorem psi_eventuallyEq_one (hK : 0 < K) {y : Plane} (hy : ∀ i, K / 4 ≤ dist y (x i)) :
    psi K x =ᶠ[𝓝 y] fun _ => 1 := by
  have h : ∀ᶠ z in 𝓝 y, ∀ j, bump K (x j) z = 0 := by
    rw [eventually_all]
    intro j
    have := hy j
    exact bump_eventuallyEq_zero hK (by linarith)
  filter_upwards [h] with z hz
  simp [psi, hz]

theorem psi_mem (hK : 0 < K) (hsep : Pairwise fun i j => K / 2 ≤ dist (x i) (x j)) (y : Plane) :
    psi K x y ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i, dist y (x i) < K / 4
  · obtain ⟨i, hi⟩ := h
    rw [(psi_eventuallyEq_of_lt hK hsep hi).eq_of_nhds]
    exact ⟨sub_nonneg.2 tau.le_one, sub_le_self _ tau.nonneg⟩
  · simp only [not_exists, not_lt] at h
    rw [(psi_eventuallyEq_one hK h).eq_of_nhds]
    exact ⟨zero_le_one, le_rfl⟩

theorem psi_eq_zero (hK : 0 < K) (hsep : Pairwise fun i j => K / 2 ≤ dist (x i) (x j)) (i : Fin N)
    (y : Plane) (hy : dist y (x i) ≤ K / 8) : psi K x y = 0 := by
  rw [(psi_eventuallyEq_of_lt hK hsep (i := i) (by linarith)).eq_of_nhds, bump_eq_one hK hy,
    sub_self]

theorem psi_eq_one (hK : 0 < K) (y : Plane) (hy : ∀ i, K / 4 ≤ dist y (x i)) : psi K x y = 1 :=
  (psi_eventuallyEq_one hK hy).eq_of_nhds

/-- The derivatives of order `k ≥ 1` of `ψ` are bounded by those of `τ`. -/
theorem norm_iteratedFDeriv_psi_le (hK : 1 ≤ K)
    (hsep : Pairwise fun i j => K / 2 ≤ dist (x i) (x j)) {k : ℕ} (hk : k ≠ 0) {M : ℝ}
    (hM : ∀ z, ‖iteratedFDeriv ℝ k tau z‖ ≤ M) (y : Plane) :
    ‖iteratedFDeriv ℝ k (psi K x) y‖ ≤ M := by
  have hK0 : 0 < K := by linarith
  by_cases h : ∃ i, dist y (x i) < K / 4
  · obtain ⟨i, hi⟩ := h
    rw [((psi_eventuallyEq_of_lt hK0 hsep hi).iteratedFDeriv ℝ k).eq_of_nhds]
    have e : (fun z => 1 - bump K (x i) z) = (fun _ : Plane => (1 : ℝ)) - bump K (x i) := rfl
    rw [e, iteratedFDeriv_sub_apply contDiffAt_const (contDiff_bump K (x i)).contDiffAt,
      iteratedFDeriv_const_of_ne hk, Pi.zero_apply, zero_sub, norm_neg]
    exact norm_iteratedFDeriv_bump_le hK _ _ hM
  · simp only [not_exists, not_lt] at h
    rw [((psi_eventuallyEq_one hK0 h).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans (hM 0)

/-! ### The cutoff `χ` -/

/-- The mollifier `φ`: one on the closed ball of radius `1/4` about `0`, zero outside the ball
of radius `1/2`. -/
def phi : ContDiffBump (0 : Plane) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The open `5/4`-neighbourhood of the squares `Q_n`, `n ∈ B`. -/
def nbhd (B : Set (Fin 2 → ℤ)) : Set Plane := {y | ∃ n ∈ B, infDist y (unitSquare n) < 5 / 4}

/-- `χ = 1_U ⋆ φ` with `φ` normalized and `U` the `5/4`-neighbourhood of the squares `Q_n`,
`n ∈ B`. -/
def chi (B : Set (Fin 2 → ℤ)) : Plane → ℝ :=
  (nbhd B).indicator 1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] phi.normed volume

theorem isOpen_nbhd (B : Set (Fin 2 → ℤ)) : IsOpen (nbhd B) := by
  have e : nbhd B = ⋃ n ∈ B, {y | infDist y (unitSquare n) < 5 / 4} := by
    ext y
    simp [nbhd]
  rw [e]
  exact isOpen_biUnion fun n _ => isOpen_lt (continuous_infDist_pt _) continuous_const

theorem locallyIntegrable_indicator_nbhd (B : Set (Fin 2 → ℤ)) :
    LocallyIntegrable ((nbhd B).indicator (1 : Plane → ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator (isOpen_nbhd B).measurableSet

theorem norm_indicator_nbhd_le (B : Set (Fin 2 → ℤ)) (y : Plane) :
    ‖(nbhd B).indicator (1 : Plane → ℝ) y‖ ≤ 1 := by
  by_cases h : y ∈ nbhd B <;> simp [h]

theorem contDiff_chi (B : Set (Fin 2 → ℤ)) {n : ℕ∞} : ContDiff ℝ n (chi B) :=
  phi.hasCompactSupport_normed.contDiff_convolution_right _ (locallyIntegrable_indicator_nbhd B)
    phi.contDiff_normed

theorem chi_eq_convolution (B : Set (Fin 2 → ℤ)) (y : Plane) :
    chi B y = (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (nbhd B).indicator 1) y := by
  rw [chi, convolution_lsmul_swap, convolution_lsmul]
  simp_rw [smul_eq_mul, mul_comm]

theorem chi_mem (B : Set (Fin 2 → ℤ)) (y : Plane) : chi B y ∈ Icc (0 : ℝ) 1 := by
  have hφ := phi.integral_normed (μ := (volume : Measure Plane))
  rw [chi_eq_convolution]
  simp only [convolution_lsmul, smul_eq_mul]
  have h0 : ∀ t, 0 ≤ phi.normed volume t * (nbhd B).indicator 1 (y - t) := fun t =>
    mul_nonneg (phi.nonneg_normed t) (by by_cases h : y - t ∈ nbhd B <;> simp [h])
  have h1 : ∀ t, phi.normed volume t * (nbhd B).indicator 1 (y - t) ≤ phi.normed volume t :=
    fun t => by
      by_cases h : y - t ∈ nbhd B <;> simp [h, phi.nonneg_normed t]
  refine ⟨integral_nonneg h0, ?_⟩
  calc ∫ t, phi.normed volume t * (nbhd B).indicator 1 (y - t)
      ≤ ∫ t, phi.normed volume t :=
        integral_mono_of_nonneg (Eventually.of_forall h0) phi.integrable_normed
          (Eventually.of_forall h1)
    _ = 1 := hφ

theorem chi_eq_one {B : Set (Fin 2 → ℤ)} {n : Fin 2 → ℤ} (hn : n ∈ B) {y : Plane}
    (hy : infDist y (unitSquare n) < 1 / 2) : chi B y = 1 := by
  have hU : ∀ z ∈ ball y phi.rOut, (nbhd B).indicator (1 : Plane → ℝ) z = 1 := by
    intro z hz
    have hz' : dist z y < 1 / 2 := hz
    have := infDist_le_infDist_add_dist (s := unitSquare n) (x := z) (y := y)
    exact indicator_of_mem (show z ∈ nbhd B from ⟨n, hn, by linarith⟩) _
  rw [chi_eq_convolution, phi.normed_convolution_eq_right fun z hz => by
    rw [hU z hz, hU y (mem_ball_self phi.rOut_pos)]]
  exact hU y (mem_ball_self phi.rOut_pos)

theorem chi_eq_zero {B : Set (Fin 2 → ℤ)} {y : Plane}
    (hy : ∀ n ∈ B, 2 ≤ infDist y (unitSquare n)) : chi B y = 0 := by
  have hU : ∀ z ∈ ball y phi.rOut, (nbhd B).indicator (1 : Plane → ℝ) z = 0 := by
    intro z hz
    have hz' : dist z y < 1 / 2 := hz
    refine indicator_of_notMem ?_ _
    rintro ⟨n, hn, hlt⟩
    have h1 := hy n hn
    have h2 := infDist_le_infDist_add_dist (s := unitSquare n) (x := y) (y := z)
    rw [dist_comm] at h2
    linarith
  rw [chi_eq_convolution, phi.normed_convolution_eq_right fun z hz => by
    rw [hU z hz, hU y (mem_ball_self phi.rOut_pos)]]
  exact hU y (mem_ball_self phi.rOut_pos)

section Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `D(g ⋆ F) = g ⋆ DF` for `g` scalar and locally integrable, `F` of class `C¹` with compact
support. -/
theorem hasFDerivAt_convolution {g : Plane → ℝ} (hg : LocallyIntegrable g volume) {F : Plane → E}
    (hcF : HasCompactSupport F) (hF : ContDiff ℝ 1 F) (y : Plane) :
    HasFDerivAt (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F)
      ((g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ F) y) y := by
  have h := hcF.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg hF y
  convert h using 1
  simp only [convolution_def]
  congr 1

/-- `‖(g ⋆ F)(y)‖ ≤ ‖F‖₁` when `|g| ≤ 1`. -/
theorem norm_convolution_le {g : Plane → ℝ} (hg : ∀ y, ‖g y‖ ≤ 1) {F : Plane → E}
    (hF : Integrable (fun t => ‖F t‖) volume) (y : Plane) :
    ‖(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y‖ ≤ ∫ t, ‖F t‖ := by
  rw [convolution_lsmul_swap]
  refine norm_integral_le_of_norm_le hF (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg _)

/-- `‖D(g ⋆ F)(y)‖ ≤ ‖DF‖₁` when `|g| ≤ 1`. -/
theorem norm_fderiv_convolution_le {g : Plane → ℝ} (hg : LocallyIntegrable g volume)
    (hg1 : ∀ y, ‖g y‖ ≤ 1) {F : Plane → E} (hcF : HasCompactSupport F) (hF : ContDiff ℝ 1 F)
    (y : Plane) :
    ‖fderiv ℝ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y‖ ≤ ∫ t, ‖fderiv ℝ F t‖ := by
  rw [(hasFDerivAt_convolution hg hcF hF y).fderiv]
  exact norm_convolution_le hg1
    ((hF.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hcF.fderiv ℝ).norm) y

end Convolution

theorem fderiv_chi (B : Set (Fin 2 → ℤ)) :
    fderiv ℝ (chi B) = (nbhd B).indicator 1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fderiv ℝ (phi.normed volume) := by
  funext z
  exact (hasFDerivAt_convolution (locallyIntegrable_indicator_nbhd B) phi.hasCompactSupport_normed
    phi.contDiff_normed z).fderiv

/-- The first two derivatives of `χ` are bounded independently of `B`. -/
theorem exists_bound_deriv_chi : ∃ B₁ B₂ : ℝ, ∀ (B : Set (Fin 2 → ℤ)) (y : Plane),
    ‖fderiv ℝ (chi B) y‖ ≤ B₁ ∧ ‖iteratedFDeriv ℝ 2 (chi B) y‖ ≤ B₂ := by
  have hs1 : ContDiff ℝ 1 (fderiv ℝ (phi.normed volume)) :=
    ((phi.contDiff_normed (n := ⊤)).fderiv_right (m := (⊤ : ℕ∞))
      (by exact_mod_cast le_top)).of_le (by exact_mod_cast le_top)
  refine ⟨∫ t, ‖fderiv ℝ (phi.normed volume) t‖,
    ∫ t, ‖fderiv ℝ (fderiv ℝ (phi.normed volume)) t‖, fun B y => ⟨?_, ?_⟩⟩
  · exact norm_fderiv_convolution_le (locallyIntegrable_indicator_nbhd B)
      (norm_indicator_nbhd_le B) phi.hasCompactSupport_normed phi.contDiff_normed y
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, fderiv_chi]
    exact norm_fderiv_convolution_le (locallyIntegrable_indicator_nbhd B)
      (norm_indicator_nbhd_le B) (phi.hasCompactSupport_normed.fderiv ℝ) hs1 y

end ElimCut

open ElimCut in
/-- Admissible cutoffs exist (lines 1616–1618, 1643–1644), with an absolute bound on the first
two derivatives: `ψ = 1 − Σ_i τ(K⁻¹(· − x_i))` for a fixed bump `τ`, and `χ` the mollified
indicator of the `5/4`-neighbourhood of the bad squares. -/
theorem elim_exists_cutoffs_aux : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ),
    D.Hyp Cu → ∃ ψ χ : Plane → ℝ, D.Cutoffs C ψ χ := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_iteratedFDeriv_tau 1
  obtain ⟨M₂, hM₂⟩ := exists_bound_iteratedFDeriv_tau 2
  obtain ⟨B₁, B₂, hB⟩ := exists_bound_deriv_chi
  refine ⟨max (max M₁ M₂) (max (max B₁ B₂) 1), lt_max_of_lt_right (lt_max_of_lt_right one_pos),
    fun N D Cu hD => ⟨psi D.K D.x, chi D.bad, ?_⟩⟩
  have hK : 1 ≤ D.K := hD.K_ge
  have hK0 : 0 < D.K := by linarith
  have hsep := hD.sep
  refine
    { ψ_smooth := contDiff_psi (n := 2)
      χ_smooth := contDiff_chi D.bad (n := 2)
      ψ_mem := psi_mem hK0 hsep
      χ_mem := chi_mem D.bad
      ψ_zero := psi_eq_zero hK0 hsep
      ψ_one := psi_eq_one hK0
      χ_one := fun n hn y hy => chi_eq_one hn hy
      χ_zero := fun y hy => chi_eq_zero hy
      ψ_deriv := fun y => ⟨?_, ?_⟩
      χ_deriv := fun y => ⟨?_, ?_⟩ }
  · rw [← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_psi_le hK hsep one_ne_zero hM₁ y).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (norm_iteratedFDeriv_psi_le hK hsep two_ne_zero hM₂ y).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hB D.bad y).1.trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hB D.bad y).2.trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))

end LTSmallExp.Comparison
