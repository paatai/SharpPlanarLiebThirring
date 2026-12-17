import LTFixedRank.Cut.Fields.Group.Separation.ChargeForm
import LTFixedRank.Selection.Cells.Split

/-!
# The free operator on disjoint cells

For a potential `Y`, disjoint measurable sets `S_i` and the cells `Z_i = Y 𝟙_{S_i}` with masses
`μ_i > 0`, let `T = B_{Y 𝟙_{∪S_i}}(σ)` and `w_i = √(Z_i/μ_i)`. If every cell is Hilbert–Schmidt
`ε`-close to a constant kernel `c_i`, then
* the `w_i` are orthonormal, `⟪T w_i, w_i⟫ ≤ c_i μ_i + ε`, and `⟪T f, f⟫ ≤ d² ε ‖f‖²` on the
  orthogonal complement of the `w_i` (positivity and Cauchy–Schwarz);
* `⟪T w_k, w_i⟫ ≥ κ √(μ_i μ_k)` if `G_σ ≥ κ` on `S_i × S_k`.
With `charge_form_lower` and the two-by-two minor this gives `cells_mixed_le`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Separation

open Cells

/-- A lintegral Hilbert–Schmidt bound gives a bounded kernel and the operator-norm bound. -/
theorem hs_kernel_bound' {k : Plane → Plane → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry k) (volume.prod volume)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    IsBoundedKernel volume k ∧ ‖kernelOp volume k‖ ≤ M := by
  have hE : eLpNorm (Function.uncurry k) 2 (volume.prod volume) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    have hpt : ∀ p : Plane × Plane, ‖Function.uncurry k p‖ₑ ^ (ENNReal.toReal 2) =
        ENNReal.ofReal (Function.uncurry k p ^ 2) := by
      intro p
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp_rw [hpt]
    have hmeas : AEMeasurable (fun p : Plane × Plane => ENNReal.ofReal (Function.uncurry k p ^ 2))
        (volume.prod volume) := (hm.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hmeas, ENNReal.toReal_ofNat]
    calc (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Function.uncurry k (x, y) ^ 2)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (M ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hM]
  have hk : MemLp (Function.uncurry k) 2 (volume.prod volume) :=
    lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  refine ⟨isBoundedKernel_of_memLp hk, (norm_kernelOp_le hm (kernelBound_hilbertSchmidt hk)).trans ?_⟩
  rw [ENNReal.coe_toNNReal_eq_toReal]
  exact ENNReal.toReal_le_of_le_ofReal hM hE

/-- Two kernels agreeing on `A × A` have the same form on functions supported in `A`. -/
theorem qform_congr_on {k k' : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    (hk' : IsBoundedKernel volume k') {A : Set Plane} (hkk : ∀ x ∈ A, ∀ y ∈ A, k x y = k' x y)
    {g : L2} (hg : (g : Plane → ℝ) =ᵐ[volume] A.indicator g) : qform k g = qform k' g := by
  rw [qform_eq hk, qform_eq hk']
  refine integral_congr_ae (hg.mono fun x hx => ?_)
  dsimp only
  by_cases hxA : x ∈ A
  · have : ∫ y, k x y * g y = ∫ y, k' x y * g y := by
      refine integral_congr_ae (hg.mono fun y hy => ?_)
      dsimp only
      by_cases hyA : y ∈ A
      · rw [hkk x hxA y hyA]
      · rw [hy, Set.indicator_of_notMem hyA, mul_zero, mul_zero]
    rw [this]
  · rw [hx, Set.indicator_of_notMem hxA, zero_mul, zero_mul]

theorem coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2) :
    (⇑(∑ i ∈ s, f i) : Plane → ℝ) =ᵐ[volume] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
    simp [hx]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Cauchy–Schwarz for a positive operator on a finite sum. -/
theorem inner_sum_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT : T.IsPositive) {d : ℕ} (g : Fin d → H) :
    ⟪T (∑ i, g i), ∑ i, g i⟫ ≤ d * ∑ i, ⟪T (g i), g i⟫ := by
  have hpos : ∀ z, 0 ≤ ⟪T z, z⟫ := fun z => by
    have := hT.re_inner_nonneg_left z; simpa using this
  set a : Fin d → ℝ := fun i => √⟪T (g i), g i⟫
  have hcs : ∀ i k, ⟪T (g i), g k⟫ ≤ a i * a k := fun i k => by
    have h := hT.inner_sq_le (g k) (g i)
    have e1 : ⟪T (g i), g k⟫ = ⟪g k, T (g i)⟫ := real_inner_comm _ _
    have e2 : ⟪T (g k), g k⟫ = ⟪g k, T (g k)⟫ := real_inner_comm _ _
    have e3 : ⟪T (g i), g i⟫ = ⟪g i, T (g i)⟫ := real_inner_comm _ _
    rw [← e1, ← e2, ← e3] at h
    have h' : ⟪T (g i), g k⟫ ^ 2 ≤ (a i * a k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hpos _), Real.sq_sqrt (hpos _)]
      linarith
    exact abs_le_of_sq_le_sq' h' (by positivity) |>.2
  calc ⟪T (∑ i, g i), ∑ i, g i⟫ = ∑ i, ∑ k, ⟪T (g i), g k⟫ := by
        rw [map_sum, sum_inner]; simp only [inner_sum]
    _ ≤ ∑ i, ∑ k, a i * a k := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hcs i k
    _ = (∑ i, a i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ d * ∑ i, a i ^ 2 := by
        have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
        simpa using hsq
    _ = d * ∑ i, ⟪T (g i), g i⟫ := by
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        exact Real.sq_sqrt (hpos _)

variable {γ : ℝ} {Y : Plane → ℝ} {d : ℕ} {S : Fin d → Set Plane}

/-- The setting: a potential and disjoint cells. -/
structure CellData (γ : ℝ) (Y : Plane → ℝ) (d : ℕ) (S : Fin d → Set Plane) : Prop where
  γ_pos : 0 < γ
  meas : Measurable Y
  nonneg : ∀ x, 0 ≤ Y x
  memLp : MemLp Y (ENNReal.ofReal (1 + γ))
  S_meas : ∀ i, MeasurableSet (S i)
  S_disj : Pairwise fun i k => Disjoint (S i) (S k)
  int : ∀ i, Integrable ((S i).indicator Y)
  mass_pos : ∀ i, 0 < ∫ x, (S i).indicator Y x

namespace CellData

variable (D : CellData γ Y d S)

/-- The union of the cells. -/
def U (_ : CellData γ Y d S) : Set Plane := ⋃ i, S i

theorem U_meas : MeasurableSet D.U := MeasurableSet.iUnion D.S_meas

/-- The cell `Z_i = Y 𝟙_{S_i}`. -/
abbrev Z (_ : CellData γ Y d S) (i : Fin d) : Plane → ℝ := (S i).indicator Y

/-- The mass `μ_i`. -/
abbrev μ (D : CellData γ Y d S) (i : Fin d) : ℝ := ∫ x, D.Z i x

theorem Z_nonneg (i : Fin d) (x : Plane) : 0 ≤ D.Z i x :=
  Set.indicator_nonneg (fun y _ => D.nonneg y) x

theorem memLp_w (i : Fin d) : MemLp (fun x => √(D.Z i x) / √(D.μ i)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    ((D.meas.indicator (D.S_meas i)).sqrt.div_const _).aestronglyMeasurable).2 ?_
  refine ((D.int i).div_const (D.μ i)).congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (D.Z_nonneg i x),
    Real.sq_sqrt (D.mass_pos i).le]

/-- The charge vector `w_i = √(Z_i/μ_i)`. -/
def w (i : Fin d) : L2 := (D.memLp_w i).toLp _

theorem coeFn_w (i : Fin d) :
    (D.w i : Plane → ℝ) =ᵐ[volume] fun x => √(D.Z i x) / √(D.μ i) :=
  MemLp.coeFn_toLp _

theorem inner_w (i : Fin d) (f : L2) :
    ⟪D.w i, f⟫ = (∫ x, √(D.Z i x) * f x) / √(D.μ i) := by
  rw [L2.inner_def, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [D.coeFn_w i] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

theorem orthonormal_w : Orthonormal ℝ D.w := by
  rw [orthonormal_iff_ite]
  intro i k
  rw [D.inner_w]
  have hk := D.coeFn_w k
  split_ifs with h
  · subst h
    have : ∫ x, √(D.Z i x) * D.w i x = ∫ x, D.Z i x / √(D.μ i) := by
      refine integral_congr_ae (hk.mono fun x hx => ?_)
      dsimp only
      rw [hx, ← mul_div_assoc, Real.mul_self_sqrt (D.Z_nonneg i x)]
    rw [this, integral_div, div_div, Real.mul_self_sqrt (D.mass_pos i).le,
      div_self (D.mass_pos i).ne']
  · have : ∫ x, √(D.Z i x) * D.w k x = 0 := by
      refine integral_eq_zero_of_ae (hk.mono fun x hx => ?_)
      dsimp only
      rw [hx]
      by_cases hxi : x ∈ S i
      · have : x ∉ S k := Set.disjoint_left.1 (D.S_disj h) hxi
        simp [Z, this]
      · simp [Z, hxi]
    rw [this, zero_div]

/-- The potential `Y 𝟙_{∪ S_i}`. -/
abbrev Yc (D : CellData γ Y d S) : Plane → ℝ := D.U.indicator Y

theorem Yc_eq_Z {i : Fin d} {x : Plane} (hx : x ∈ S i) : D.Yc x = D.Z i x := by
  have : x ∈ D.U := Set.mem_iUnion.2 ⟨i, hx⟩
  simp [Yc, Z, this, hx]

theorem sqrt_Yc_mul_sqrt_Z (i : Fin d) (x : Plane) : √(D.Yc x) * √(D.Z i x) = D.Z i x := by
  by_cases hx : x ∈ S i
  · rw [D.Yc_eq_Z hx, Real.mul_self_sqrt (D.Z_nonneg i x)]
  · simp [Z, hx]

theorem hYcm : Measurable D.Yc := D.meas.indicator D.U_meas
theorem hYc0 : ∀ x, 0 ≤ D.Yc x := fun x => Set.indicator_nonneg (fun y _ => D.nonneg y) x
theorem hYcp : MemLp D.Yc (ENNReal.ofReal (1 + γ)) := D.memLp.indicator D.U_meas.nullMeasurableSet

theorem hZm (i : Fin d) : Measurable (D.Z i) := D.meas.indicator (D.S_meas i)
theorem hZp (i : Fin d) : MemLp (D.Z i) (ENNReal.ofReal (1 + γ)) :=
  D.memLp.indicator (D.S_meas i).nullMeasurableSet

/-- The cell kernel minus a constant. -/
def rem (σ c : ℝ) (i : Fin d) (x y : Plane) : ℝ :=
  √(D.Z i x) * (freeKernel σ (x - y) - c) * √(D.Z i y)

theorem rem_bound {σ c ε : ℝ} (hε : 0 ≤ ε) (i : Fin d)
    (hhs : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (D.Z i x * D.Z i y * (freeKernel σ (x - y) - c) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2)) :
    IsBoundedKernel volume (D.rem σ c i) ∧ ‖kernelOp volume (D.rem σ c i)‖ ≤ ε := by
  have hm : Measurable (Function.uncurry (D.rem σ c i)) :=
    (((D.hZm i).sqrt.comp measurable_fst).mul
      (((measurable_freeKernel σ).comp measurable_sub).sub measurable_const)).mul
      ((D.hZm i).sqrt.comp measurable_snd)
  refine hs_kernel_bound' hm.aestronglyMeasurable hε (le_trans (le_of_eq ?_) hhs)
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 1
  simp only [rem, mul_pow, Real.sq_sqrt (D.Z_nonneg i x), Real.sq_sqrt (D.Z_nonneg i y)]
  ring

theorem bsKernel_Z_eq (σ c : ℝ) (i : Fin d) :
    bsKernel (D.Z i) σ = c • (fun x y => √(D.Z i x) * √(D.Z i y)) + D.rem σ c i := by
  ext x y
  simp only [bsKernel, rem, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem isBK_Z (σ : ℝ) (hσ : 0 < σ) (i : Fin d) : IsBoundedKernel volume (bsKernel (D.Z i) σ) :=
  isBoundedKernel_bsKernel D.γ_pos (D.hZm i) (D.Z_nonneg i) (D.hZp i) hσ

theorem isBK_Yc (σ : ℝ) (hσ : 0 < σ) : IsBoundedKernel volume (bsKernel D.Yc σ) :=
  isBoundedKernel_bsKernel D.γ_pos D.hYcm D.hYc0 D.hYcp hσ

theorem sqrtZ_two (i : Fin d) : ∫⁻ x, ‖√(D.Z i x)‖ₑ ^ 2 ≠ ⊤ := by
  have : ∫⁻ x, ‖√(D.Z i x)‖ₑ ^ 2 = ∫⁻ x, ENNReal.ofReal (D.Z i x) :=
    lintegral_congr fun x => enorm_sqrt_sq (D.Z_nonneg i x)
  rw [this]
  exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall (D.Z_nonneg i))).1 (D.int i).2).ne

theorem isBK_prod (i : Fin d) : IsBoundedKernel volume (fun x y => √(D.Z i x) * √(D.Z i y)) :=
  isBoundedKernel_prod (D.hZm i).sqrt (D.hZm i).sqrt (D.sqrtZ_two i) (D.sqrtZ_two i)

/-- The cell form: `⟪B_{Z_i} f, f⟫ = c (∫ √Z_i f)² + ⟪K_rem f, f⟫`. -/
theorem qform_Z {σ c ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (i : Fin d)
    (hhs : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (D.Z i x * D.Z i y * (freeKernel σ (x - y) - c) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2)) (f : L2) :
    qform (bsKernel (D.Z i) σ) f ≤ c * (∫ x, √(D.Z i x) * f x) ^ 2 + ε * ‖f‖ ^ 2 := by
  obtain ⟨hb, hn⟩ := D.rem_bound hε i hhs
  rw [D.bsKernel_Z_eq σ c i, qform_add (isBoundedKernel_smul c (D.isBK_prod i)) hb,
    qform_smul c (D.isBK_prod i), qform_prod (D.isBK_prod i)]
  have h := abs_qform_le hb.aestronglyMeasurable (hb.exists_bound.choose_spec) f
  have h2 : |qform (D.rem σ c i) f| ≤ ε * ‖f‖ ^ 2 := by
    rw [qform]
    calc |⟪kernelOp volume (D.rem σ c i) f, f⟫| ≤ ‖kernelOp volume (D.rem σ c i) f‖ * ‖f‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖kernelOp volume (D.rem σ c i)‖ * ‖f‖ * ‖f‖ :=
          mul_le_mul_of_nonneg_right ((kernelOp volume _).le_opNorm f) (norm_nonneg _)
      _ ≤ ε * ‖f‖ * ‖f‖ := by gcongr
      _ = ε * ‖f‖ ^ 2 := by ring
  have := (abs_le.1 h2).2
  nlinarith [sq_nonneg (∫ x, √(D.Z i x) * f x)]

theorem ind_S_ae (i : Fin d) (f : L2) :
    (indL2 (S i) (D.S_meas i) f : Plane → ℝ) =ᵐ[volume]
      (S i).indicator (indL2 (S i) (D.S_meas i) f) := by
  filter_upwards [coeFn_indL2 (S i) (D.S_meas i) f] with x hx
  by_cases h : x ∈ S i <;> simp [h, hx]

theorem w_ae (i : Fin d) : (D.w i : Plane → ℝ) =ᵐ[volume] (S i).indicator (D.w i) := by
  filter_upwards [D.coeFn_w i] with x hx
  by_cases h : x ∈ S i
  · simp [h]
  · simp [h, hx, Z]

/-- The form of `T` on a function supported in one cell is the cell form. -/
theorem qform_Yc_cell (σ : ℝ) (hσ : 0 < σ) (i : Fin d) {g : L2}
    (hg : (g : Plane → ℝ) =ᵐ[volume] (S i).indicator g) :
    qform (bsKernel D.Yc σ) g = qform (bsKernel (D.Z i) σ) g :=
  qform_congr_on (D.isBK_Yc σ hσ) (D.isBK_Z σ hσ i) (fun x hx y hy => by
    simp only [bsKernel, D.Yc_eq_Z hx, D.Yc_eq_Z hy]) hg

theorem diag_le {σ c ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (i : Fin d)
    (hhs : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (D.Z i x * D.Z i y * (freeKernel σ (x - y) - c) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2)) :
    ⟪bsMul D.Yc σ (D.w i), D.w i⟫ ≤ c * D.μ i + ε := by
  have h := D.qform_Z hσ hε i hhs (D.w i)
  rw [← D.qform_Yc_cell σ hσ i (D.w_ae i)] at h
  have hint : ∫ x, √(D.Z i x) * D.w i x = √(D.μ i) := by
    have := D.inner_w i (D.w i)
    have h1 : ⟪D.w i, D.w i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (D.orthonormal_w).1 i]; norm_num
    rw [h1] at this
    have hμ := Real.sqrt_pos.2 (D.mass_pos i)
    rw [eq_div_iff hμ.ne', one_mul] at this
    exact this.symm
  rw [hint, Real.sq_sqrt (D.mass_pos i).le, (D.orthonormal_w).1 i, one_pow, mul_one] at h
  exact h

theorem neutral_le {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (c : Fin d → ℝ)
    (hhs : ∀ i, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (D.Z i x * D.Z i y * (freeKernel σ (x - y) - c i) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2)) (f : L2) (hf : ∀ i, ⟪D.w i, f⟫ = 0) :
    ⟪bsMul D.Yc σ f, f⟫ ≤ (d * d * ε) * ‖f‖ ^ 2 := by
  have hpos := bsMul_isPositive' D.γ_pos D.hYcm D.hYc0 D.hYcp hσ
  have hint : ∀ i, ∫ x, √(D.Z i x) * f x = 0 := fun i => by
    have := hf i
    rw [D.inner_w, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (Real.sqrt_pos.2 (D.mass_pos i)).ne'
  -- restrict to the union and split
  have hsupp : ∀ x y, (x ∉ D.U ∨ y ∉ D.U) → bsKernel D.Yc σ x y = 0 := by
    intro x y h
    rcases h with h | h <;> simp [bsKernel, Yc, h]
  have h1 : ⟪bsMul D.Yc σ f, f⟫ = qform (bsKernel D.Yc σ) (indL2 D.U D.U_meas f) :=
    qform_restrict (D.isBK_Yc σ hσ) D.U_meas hsupp f
  have hsplit : indL2 D.U D.U_meas f = ∑ i, indL2 (S i) (D.S_meas i) f := by
    refine Lp.ext_iff.2 ?_
    have hsum := coeFn_finset_sum Finset.univ (fun i => indL2 (S i) (D.S_meas i) f)
    filter_upwards [coeFn_indL2 D.U D.U_meas f, hsum,
      ae_all_iff.2 fun i => coeFn_indL2 (S i) (D.S_meas i) f] with x hx hs hi
    rw [hx, hs]
    simp only [hi]
    by_cases hxU : x ∈ D.U
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hxU
      rw [Set.indicator_of_mem hxU, Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hxi]
      · intro k _ hki
        exact Set.indicator_of_notMem (Set.disjoint_left.1 (D.S_disj (Ne.symm hki)) hxi) _
      · simp
    · rw [Set.indicator_of_notMem hxU]
      refine (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem
        (fun h => hxU (Set.mem_iUnion.2 ⟨i, h⟩)) _).symm
  rw [h1, hsplit]
  have hcs := inner_sum_le hpos (fun i => indL2 (S i) (D.S_meas i) f)
  refine (show qform (bsKernel D.Yc σ) (∑ i, indL2 (S i) (D.S_meas i) f) ≤ _ from hcs).trans ?_
  have hcell : ∀ i, ⟪bsMul D.Yc σ (indL2 (S i) (D.S_meas i) f), indL2 (S i) (D.S_meas i) f⟫ ≤
      ε * ‖f‖ ^ 2 := by
    intro i
    show qform (bsKernel D.Yc σ) _ ≤ _
    rw [D.qform_Yc_cell σ hσ i (D.ind_S_ae i f)]
    have hsuppZ : ∀ x y, (x ∉ S i ∨ y ∉ S i) → bsKernel (D.Z i) σ x y = 0 := by
      intro x y h
      rcases h with h | h <;> simp [bsKernel, Z, h]
    rw [← qform_restrict (D.isBK_Z σ hσ i) (D.S_meas i) hsuppZ f]
    have := D.qform_Z hσ hε i (hhs i) f
    rw [hint i] at this
    simpa using this
  calc (d : ℝ) * ∑ i, ⟪bsMul D.Yc σ (indL2 (S i) (D.S_meas i) f), indL2 (S i) (D.S_meas i) f⟫
      ≤ d * ∑ _i : Fin d, ε * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcell i) (Nat.cast_nonneg _)
    _ = (d * d * ε) * ‖f‖ ^ 2 := by simp; ring

theorem mixed_ge {σ κ : ℝ} (hσ : 0 < σ) {i k : Fin d} (hik : i ≠ k) (hκ : 0 ≤ κ)
    (hG : ∀ x ∈ S i, ∀ y ∈ S k, κ ≤ freeKernel σ (x - y)) :
    κ * √(D.μ i * D.μ k) ≤ ⟪bsMul D.Yc σ (D.w k), D.w i⟫ := by
  have hb := D.isBK_Yc σ hσ
  rw [real_inner_comm, bsMul, inner_kernelOp hb]
  have hint := integrable_kernel_prod hb (D.w i) (D.w k)
  have hp := integral_prod _ hint
  have hinner : (fun x => D.w i x * ∫ y, bsKernel D.Yc σ x y * D.w k y) =
      fun x => ∫ y, D.w i x * (bsKernel D.Yc σ x y * D.w k y) :=
    funext fun x => (integral_const_mul _ _).symm
  rw [hinner, ← hp]
  have hμi := D.mass_pos i
  have hμk := D.mass_pos k
  set c := κ / (√(D.μ i) * √(D.μ k))
  have hlow : (fun p : Plane × Plane => c * (D.Z i p.1 * D.Z k p.2)) ≤ᵐ[volume.prod volume]
      fun p => D.w i p.1 * (bsKernel D.Yc σ p.1 p.2 * D.w k p.2) := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae_eq_comp (D.coeFn_w i)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae_eq_comp (D.coeFn_w k)
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [Function.comp_apply] at hp1 hp2
    rw [hp1, hp2]
    simp only [bsKernel]
    have e : √(D.Z i p.1) / √(D.μ i) * (√(D.Yc p.1) * freeKernel σ (p.1 - p.2) * √(D.Yc p.2) *
        (√(D.Z k p.2) / √(D.μ k))) = (√(D.Yc p.1) * √(D.Z i p.1)) * freeKernel σ (p.1 - p.2) *
        (√(D.Yc p.2) * √(D.Z k p.2)) / (√(D.μ i) * √(D.μ k)) := by ring
    rw [e, D.sqrt_Yc_mul_sqrt_Z, D.sqrt_Yc_mul_sqrt_Z]
    have hden : 0 < √(D.μ i) * √(D.μ k) := mul_pos (Real.sqrt_pos.2 hμi) (Real.sqrt_pos.2 hμk)
    rw [le_div_iff₀ hden]
    have hcc : c * (D.Z i p.1 * D.Z k p.2) * (√(D.μ i) * √(D.μ k)) =
        κ * (D.Z i p.1 * D.Z k p.2) := by
      simp only [c]; field_simp
    rw [hcc]
    by_cases h1 : p.1 ∈ S i
    · by_cases h2 : p.2 ∈ S k
      · have := hG p.1 h1 p.2 h2
        have h0 := D.Z_nonneg i p.1
        have h0' := D.Z_nonneg k p.2
        calc κ * (D.Z i p.1 * D.Z k p.2) = D.Z i p.1 * κ * D.Z k p.2 := by ring
          _ ≤ D.Z i p.1 * freeKernel σ (p.1 - p.2) * D.Z k p.2 := by gcongr
      · simp [Z, h2]
    · simp [Z, h1]
  have hc0 : 0 ≤ c := div_nonneg hκ (by positivity)
  calc κ * √(D.μ i * D.μ k)
      = ∫ p : Plane × Plane, c * (D.Z i p.1 * D.Z k p.2) ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_prod_mul (f := D.Z i) (g := D.Z k)]
        simp only [c]
        rw [Real.sqrt_mul hμi.le]
        field_simp
        rw [Real.sq_sqrt hμi.le, Real.sq_sqrt hμk.le]
    _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun p =>
        mul_nonneg hc0 (mul_nonneg (D.Z_nonneg i _) (D.Z_nonneg k _))) hint hlow

/-- **The mixed charge entry is bounded through the two-by-two minor.** -/
theorem cells_mixed_le {σ ε κ C l : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (c : Fin d → ℝ)
    (hhs : ∀ i, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (D.Z i x * D.Z i y * (freeKernel σ (x - y) - c i) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2))
    (hC : ‖bsMul D.Yc σ‖ ≤ C) (hl : l < eig (bsMul D.Yc σ) d) (hηl : (d * d * ε) < l)
    {i k : Fin d} (hik : i ≠ k) (hκ : 0 ≤ κ)
    (hG : ∀ x ∈ S i, ∀ y ∈ S k, κ ≤ freeKernel σ (x - y)) :
    0 ≤ c i * D.μ i + ε - (l - C * (d * d * ε) / (l - d * d * ε)) ∧
    0 ≤ c k * D.μ k + ε - (l - C * (d * d * ε) / (l - d * d * ε)) ∧
    κ * √(D.μ i * D.μ k) ≤
      √((c i * D.μ i + ε - (l - C * (d * d * ε) / (l - d * d * ε))) *
        (c k * D.μ k + ε - (l - C * (d * d * ε) / (l - d * d * ε)))) := by
  have hpos := bsMul_isPositive' D.γ_pos D.hYcm D.hYc0 D.hYcp hσ
  set T := bsMul D.Yc σ
  set κ0 := l - C * (d * d * ε) / (l - d * d * ε)
  have hform := charge_form_lower hpos hC D.orthonormal_w (by positivity) hηl
    (fun f hf => D.neutral_le hσ hε c hhs f hf) hl
  have hsym : ⟪T (D.w i), D.w k⟫ = ⟪T (D.w k), D.w i⟫ := by
    have := hpos.isSymmetric (D.w i) (D.w k)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, real_inner_comm]
  have h2 : ∀ α β : ℝ, κ0 * (α ^ 2 + β ^ 2) ≤ α ^ 2 * ⟪T (D.w i), D.w i⟫ +
      2 * α * β * ⟪T (D.w k), D.w i⟫ + β ^ 2 * ⟪T (D.w k), D.w k⟫ := by
    intro α β
    have h := hform (Pi.single i α + Pi.single k β)
    have hs : ∑ j, (Pi.single i α + Pi.single k β : Fin d → ℝ) j • D.w j = α • D.w i + β • D.w k := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single k]
      · simp [Pi.single_apply]
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    have hc2 : ∑ j, (Pi.single i α + Pi.single k β : Fin d → ℝ) j ^ 2 = α ^ 2 + β ^ 2 := by
      have hpt : ∀ j, (Pi.single i α + Pi.single k β : Fin d → ℝ) j ^ 2 =
          (Pi.single i (α ^ 2) : Fin d → ℝ) j + (Pi.single k (β ^ 2) : Fin d → ℝ) j := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [Pi.single_apply, hik]
        · by_cases hj' : j = k
          · subst hj'; simp [Pi.single_apply, hj]
          · simp [Pi.single_apply, hj, hj']
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
    rw [hs, hc2] at h
    refine h.trans (le_of_eq ?_)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [hsym]
    ring
  have hmix := mixed_le_of_form h2
  have hdi := D.diag_le hσ hε i (hhs i)
  have hdk := D.diag_le hσ hε k (hhs k)
  have ha : 0 ≤ ⟪T (D.w i), D.w i⟫ - κ0 := by have := h2 1 0; nlinarith
  have hb : 0 ≤ ⟪T (D.w k), D.w k⟫ - κ0 := by have := h2 0 1; nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  calc κ * √(D.μ i * D.μ k) ≤ ⟪T (D.w k), D.w i⟫ := D.mixed_ge hσ hik hκ hG
    _ ≤ √((⟪T (D.w i), D.w i⟫ - κ0) * (⟪T (D.w k), D.w k⟫ - κ0)) := hmix
    _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) hb (by linarith))

end CellData

end Separation

end LTFixedRank
