import LTFixedRank.Screen.Component
import LTFixedRank.Screen.Component.CapEnergyH1

/-!
# The block algebra of a component on `L²` (interfaces)

Paper, Section 3.1. Instantiates `StarNorm.Setup` with `B = 1 - B_W(k)`, `S = S_k = bsInv W k`,
the charge space `C = span {√W_i}` and neutral coercivity `B ≥ 1/2` on `Cᗮ` (from `neutral`), and
states `(capenergy)` in the form `-⟪√W φ, S_k (√W φ)⟫ ≤ 2π 𝓔(φ)` with `d = 1/2`
(`-⟨vφ, S_k vφ⟩ ≤ 𝓔(φ)` for `v = √(W/2π)`, equivalent to the paper's `(capenergy)` by
`StarNorm.chargeSq_le`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

/-- The charge space `span {√W_i}` of a component. -/
def chargeSpace {h₀ : ℕ} (cell : Fin h₀ → Plane → ℝ) : Submodule ℝ L2 :=
  Submodule.span ℝ (Set.range fun i => sqrtL2 (cell i))

/-- `𝓔(φ) = (‖Δφ‖² + (d² + k²)‖∇φ‖² + d²k²‖φ‖²) / (2π(d² - k²))`. -/
def capEnergy (k d : ℝ) (φ : Plane → ℝ) : ℝ :=
  ((∫ x, (Δ φ x) ^ 2) + (d ^ 2 + k ^ 2) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) +
      d ^ 2 * k ^ 2 * ∫ x, φ x ^ 2) / (2 * Real.pi * (d ^ 2 - k ^ 2))

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

namespace ComponentHyp

variable (H : ComponentHyp γ W k S S' h₀)
include H

/-- The testing momentum is eventually below `1/2` (`γ T ≥ c` and `γ → 0`). -/
theorem eventually_k_lt_half : ∀ᶠ n in (𝔘 : Filter ℕ), k n < 1 / 2 := by
  obtain ⟨c, hc, hT⟩ := H.depth_large
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [H.γ_lim.eventually (gt_mem_nhds (div_pos hc hlog))] with n hn
  have hγ := H.γ_pos n
  have hk := H.k_pos n
  have h1 : Real.log 2 < Real.log (1 / k n) := by
    have := hT n
    rw [lt_div_iff₀ hlog] at hn
    nlinarith
  have h2 : 2 < 1 / k n := (Real.log_lt_log_iff (by norm_num) (by positivity)).1 h1
  rw [lt_div_iff₀ hk] at h2
  linarith

theorem one_lt_eig {n : ℕ} (hh : 1 ≤ h₀) (hk : k n < 1 / 2) : 1 < eig (bsMul (W n) (k n)) h₀ := by
  have hk0 := H.k_pos n
  refine (bs_count_lt (H.γ_pos n) (H.admissible n) hk0 hh).1 ?_
  refine lt_of_lt_of_le ?_ (H.count n).1
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  nlinarith

theorem eig_succ_lt_one {n : ℕ} : eig (bsMul (W n) (k n)) (h₀ + 1) < 1 := by
  have hk0 := H.k_pos n
  by_contra hc
  push Not at hc
  have := (bs_count (H.γ_pos n) (H.admissible n) hk0 (by omega : 1 ≤ h₀ + 1)).2 hc
  rw [(H.count n).2, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  nlinarith

/-- `1 - B_W(k)` is invertible for `k < 1/2`: `1` is not an eigenvalue of `B_W(k)`. -/
theorem isUnit_one_sub {n : ℕ} (hh : 1 ≤ h₀) (hk : k n < 1 / 2) :
    IsUnit (1 - bsMul (W n) (k n)) := by
  set A := bsMul (W n) (k n)
  have hk0 := H.k_pos n
  have hA := bsMul_isPositive (H.γ_pos n) (H.admissible n) hk0
  have hAc := bsMul_isCompact (H.γ_pos n) (H.admissible n) hk0
  have hres := hAc.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero
  rcases hres with hev | hres
  · exfalso
    obtain ⟨f, hf⟩ := hev.exists_hasEigenvector
    have hAf : A f = f := by
      have := Module.End.mem_eigenspace_iff.1 hf.1
      simpa using this
    have hpos : 0 < eig A h₀ := lt_trans one_pos (H.one_lt_eig hh hk)
    obtain ⟨e, -, he, hmax⟩ := exists_orthonormal_eigenvectors_of_pos hA hAc hpos
    have horth : ∀ i, ⟪e i, f⟫_ℝ = 0 := by
      intro i
      have hlam : 1 < eig A (i + 1) :=
        lt_of_lt_of_le (H.one_lt_eig hh hk) (eig_antitone hA (by omega) (by omega))
      have h1 : ⟪A (e i), f⟫_ℝ = ⟪e i, A f⟫_ℝ := hA.isSymmetric _ _
      rw [he i, hAf, inner_smul_left, RCLike.conj_to_real] at h1
      have : (eig A (↑i + 1) - 1) * ⟪e i, f⟫_ℝ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hle := hmax f horth
    rw [hAf, real_inner_self_eq_norm_sq] at hle
    have hlt := H.eig_succ_lt_one (n := n)
    have hf0 : 0 < ‖f‖ ^ 2 := by have := hf.2; positivity
    nlinarith
  · rw [spectrum.mem_resolventSet_iff, map_one] at hres
    exact hres

/-- The charge Schur complement of `1 - B_W(u)` is nonpositive for `0 < u ≤ 1/2` when the
neutral part of `B_W(u)` is at most `1/2`. -/
theorem schurNonpos_at (hh : 1 ≤ h₀) {n : ℕ} {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1 / 2)
    (hneu : ∀ f : L2, (∀ i, ⟪sqrtL2 (H.cell n i), f⟫_ℝ = 0) →
      ⟪bsMul (W n) u f, f⟫_ℝ ≤ 1 / 2 * ‖f‖ ^ 2) :
    StarNorm.SchurNonpos (1 - bsMul (W n) u) (chargeSpace (H.cell n)) := by
  set A := bsMul (W n) u
  set C := chargeSpace (H.cell n)
  have hA := bsMul_isPositive (H.γ_pos n) (H.admissible n) hu
  have hAc := bsMul_isCompact (H.γ_pos n) (H.admissible n) hu
  have h1 : 1 ≤ eig A h₀ := by
    refine (bs_count (H.γ_pos n) (H.admissible n) hu hh).1 ?_
    refine le_trans ?_ (H.count n).1
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hpos : 0 < eig A h₀ := lt_of_lt_of_le one_pos h1
  obtain ⟨N, hN, hNx⟩ := eig_attained hA hAc (exists_finrank_of_eig_pos hpos)
  have : FiniteDimensional ℝ N := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ C := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  refine StarNorm.schur_of_nonpos_subspace N ?_ (fun x hx => ?_) (fun q hq hq0 => ?_)
  · rw [hN]
    exact (finrank_range_le_card _).trans (by simp)
  · have h2 := hNx x hx
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  · have hq' : ∀ i, ⟪sqrtL2 (H.cell n i), q⟫_ℝ = 0 := fun i =>
      (Submodule.mem_orthogonal C q).1 hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have := hneu q hq'
    have : 0 < ‖q‖ := norm_pos_iff.2 hq0
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    nlinarith

end ComponentHyp

/-- The `L²` block algebra at the testing momentum: the neutral inverse exists, neutral
coercivity holds with `δ = 1/2`, and the charge Schur complement is nonpositive. -/
theorem component_setup (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∃ X : L2 →L[ℝ] L2,
      StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
        (1 / 2) ∧
      StarNorm.SchurNonpos (1 - bsMul (W n) (k n)) (chargeSpace (H.cell n)) := by
  filter_upwards [H.eventually_k_lt_half, H.neutral (1 / 2) (by norm_num)] with n hk hneu
  set A := bsMul (W n) (k n)
  set C := chargeSpace (H.cell n)
  have hk0 := H.k_pos n
  have hA := bsMul_isPositive (H.γ_pos n) (H.admissible n) hk0
  have hAc := bsMul_isCompact (H.γ_pos n) (H.admissible n) hk0
  have hsymm : ∀ x y, ⟪(1 - A) x, y⟫_ℝ = ⟪x, (1 - A) y⟫_ℝ := by
    intro x y
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      inner_sub_right]
    congr 1
    exact hA.isSymmetric x y
  have hcoer : ∀ q ∈ Cᗮ, 1 / 2 * ‖q‖ ^ 2 ≤ ⟪(1 - A) q, q⟫_ℝ := by
    intro q hq
    have hq' : ∀ i, ⟪sqrtL2 (H.cell n i), q⟫_ℝ = 0 := fun i =>
      (Submodule.mem_orthogonal C q).1 hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have := hneu (k n) hk0 q hq'
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨X, hXmem, hXeq⟩ := StarNorm.exists_neutralInv (1 - A) C (by norm_num) hcoer
  have hunit := H.isUnit_one_sub hh hk
  refine ⟨X, ⟨hsymm, fun g => ?_, hXmem, hXeq, by norm_num, hcoer⟩, ?_⟩
  · change (1 - A) (Ring.inverse (1 - A) g) = g
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hunit,
      ContinuousLinearMap.one_apply]
  · exact H.schurNonpos_at hh hk0 hk.le fun f hf => hneu (k n) hk0 f hf

theorem inner_toL2Fun {f : Plane → ℝ} (hf : MemLp f 2 volume) (g : L2) :
    ⟪toL2Fun f, g⟫_ℝ = ∫ x, f x * g x := by
  rw [toL2Fun, dif_pos hf, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx]
  simp [mul_comm]

theorem memLp_sqrt {V : Plane → ℝ} (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hV : Integrable V) : MemLp (fun x => Real.sqrt (V x)) 2 volume := by
  refine (memLp_two_iff_integrable_sq hVm.sqrt.aestronglyMeasurable).2 ?_
  refine hV.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.sq_sqrt (hV0 x)]

namespace ComponentHyp

variable (H : ComponentHyp γ W k S S' h₀)
include H

theorem eq_cell_of_ne_zero {n : ℕ} {i : Fin h₀} {x : Plane} (hx : H.cell n i x ≠ 0) :
    W n x = H.cell n i x := by
  rw [H.sum_cells n, Finset.sum_apply, Finset.sum_eq_single i]
  · intro j _ hji
    by_contra hj
    exact Set.disjoint_left.1 (H.cells_disjoint n hji) hj hx
  · simp

theorem sqrt_eq_sum (n : ℕ) (x : Plane) :
    Real.sqrt (W n x) = ∑ i, Real.sqrt (H.cell n i x) := by
  by_cases h : ∃ i, H.cell n i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [H.eq_cell_of_ne_zero hi, Finset.sum_eq_single i]
    · intro j _ hji
      by_contra hj
      have hj' : H.cell n j x ≠ 0 := fun h0 => hj (by simp [h0])
      exact Set.disjoint_left.1 (H.cells_disjoint n hji) hj' hi
    · simp
  · push Not at h
    rw [H.sum_cells n, Finset.sum_apply]
    simp [h]

theorem sqrt_mul_sqrt_cell (n : ℕ) (i : Fin h₀) (x : Plane) :
    Real.sqrt (W n x) * Real.sqrt (H.cell n i x) = H.cell n i x := by
  by_cases hx : H.cell n i x = 0
  · simp [hx]
  · rw [H.eq_cell_of_ne_zero hx, Real.mul_self_sqrt ((H.cell_admissible n i).2.1 x)]

theorem memLp_sqrt_cell (n : ℕ) (i : Fin h₀) :
    MemLp (fun x => Real.sqrt (H.cell n i x)) 2 volume :=
  memLp_sqrt (H.cell_admissible n i).1 (H.cell_admissible n i).2.1 (H.cell_integrable n i)

theorem memLp_sqrt_W (n : ℕ) : MemLp (fun x => Real.sqrt (W n x)) 2 volume :=
  memLp_sqrt (H.admissible n).1 (H.admissible n).2.1 (H.integrable n)

/-- `√W` is a charge: it is orthogonal to the neutral space. -/
theorem sqrtL2_orth (n : ℕ) :
    ∀ q ∈ (chargeSpace (H.cell n))ᗮ, ⟪sqrtL2 (W n), q⟫_ℝ = 0 := by
  intro q hq
  have hq' : ∀ i, ⟪sqrtL2 (H.cell n i), q⟫_ℝ = 0 := fun i =>
    (Submodule.mem_orthogonal _ q).1 hq _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [sqrtL2, inner_toL2Fun (H.memLp_sqrt_W n)]
  have hint : ∀ i, Integrable fun x => Real.sqrt (H.cell n i x) * q x := fun i =>
    (H.memLp_sqrt_cell n i).integrable_mul (Lp.memLp q)
  calc ∫ x, Real.sqrt (W n x) * q x = ∫ x, ∑ i, Real.sqrt (H.cell n i x) * q x := by
        congr 1; funext x; rw [H.sqrt_eq_sum, Finset.sum_mul]
    _ = ∑ i, ∫ x, Real.sqrt (H.cell n i x) * q x := integral_finsetSum _ fun i _ => hint i
    _ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [← inner_toL2Fun (H.memLp_sqrt_cell n i)]; exact hq' i

theorem inner_sqrtL2_cell (n : ℕ) (i : Fin h₀) :
    ⟪sqrtL2 (W n), sqrtL2 (H.cell n i)⟫_ℝ = mass (H.cell n i) Set.univ := by
  rw [sqrtL2, inner_toL2Fun (H.memLp_sqrt_W n), mass, Measure.restrict_univ]
  refine integral_congr_ae ?_
  have h := MemLp.coeFn_toLp (H.memLp_sqrt_cell n i)
  filter_upwards [h] with x hx
  rw [show (sqrtL2 (H.cell n i) : Plane → ℝ) x = Real.sqrt (H.cell n i x) by
    rw [sqrtL2, toL2Fun, dif_pos (H.memLp_sqrt_cell n i)]; exact hx]
  exact H.sqrt_mul_sqrt_cell n i x

theorem norm_sqrtL2_cell_sq (n : ℕ) (i : Fin h₀) :
    ‖sqrtL2 (H.cell n i)‖ ^ 2 = mass (H.cell n i) Set.univ := by
  rw [← real_inner_self_eq_norm_sq, sqrtL2, inner_toL2Fun (H.memLp_sqrt_cell n i), mass,
    Measure.restrict_univ]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (H.memLp_sqrt_cell n i)] with x hx
  rw [toL2Fun, dif_pos (H.memLp_sqrt_cell n i), hx,
    Real.mul_self_sqrt ((H.cell_admissible n i).2.1 x)]

end ComponentHyp

theorem toL2Fun_sqrt_mul {W : Plane → ℝ} (hW : SqrtMulOK W) (φ : testFunctions) :
    toL2Fun (fun x => Real.sqrt (W x) * (φ : Plane → ℝ) x) = sqrtMul W (ofTest φ) := by
  have hae : (fun x => Real.sqrt (W x) * toL2 (ofTest φ) x) =ᵐ[volume]
      fun x => Real.sqrt (W x) * (φ : Plane → ℝ) x := by
    filter_upwards [MemLp.coeFn_toLp (memLp_of_mem φ.2 2)] with x hx
    rw [toL2_ofTest, hx]
  have hm : MemLp (fun x => Real.sqrt (W x) * (φ : Plane → ℝ) x) 2 volume :=
    (memLp_sqrtMul hW (ofTest φ)).ae_eq hae
  rw [sqrtMul_apply hW, toL2Fun, dif_pos hm]
  exact MemLp.toLp_congr _ _ hae.symm

/-- `(capenergy)` on `L²`, `d = 1/2`. -/
theorem capenergy (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ φ ∈ testFunctions,
      -⟪toL2Fun (fun x => Real.sqrt (W n x) * φ x),
          bsInv (W n) (k n) (toL2Fun fun x => Real.sqrt (W n x) * φ x)⟫_ℝ ≤
        2 * Real.pi * capEnergy (k n) (1 / 2) φ := by
  filter_upwards [component_setup H hh, H.eventually_k_lt_half,
    H.neutral (1 / 2) (by norm_num)] with n hset hk hneu
  intro φ hφ
  obtain ⟨X, hS, -⟩ := hset
  have hγ := H.γ_pos n
  have hk0 := H.k_pos n
  have hBS := (H.admissible n).bsData
  have hOK := (H.admissible n).sqrtMulOK hγ
  set d : ℝ := 1 / 2
  have hd : 0 < d := by norm_num
  have hc : 0 < d ^ 2 - k n ^ 2 := by nlinarith
  rw [toL2Fun_sqrt_mul hOK ⟨φ, hφ⟩]
  set f := sqrtMul (W n) (ofTest ⟨φ, hφ⟩)
  have hs := H.schurNonpos_at hh (u := d) hd le_rfl fun g hg => hneu d hd g hg
  have hnum : 0 ≤ capNum (k n) d φ := by
    unfold capNum
    have := massSq_nonneg (Δ φ); have := gradSq_nonneg φ; have := massSq_nonneg φ
    positivity
  have key := StarNorm.neg_inner_le_of_schur (C := chargeSpace (H.cell n))
    (Bk := 1 - bsMul (W n) (k n)) (Bd := 1 - bsMul (W n) d) hS.symm
    (fun r hr => le_trans (by positivity) (hS.coercive r hr)) hs
    (fun y => by
      have := inner_bsMul_anti hγ hBS hk0 hk.le y
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left]
      linarith)
    (hS.right_inv f) (div_nonneg hnum hc.le)
    (fun y => by
      have := sq_inner_sqrtMul_le hγ hBS hk0 hk ⟨φ, hφ⟩ y
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left]
      convert this using 2
      ring)
  have e : 2 * Real.pi * capEnergy (k n) d φ = capNum (k n) d φ / (d ^ 2 - k n ^ 2) := by
    unfold capEnergy capNum massSq gradSq
    field_simp
  rw [e]
  exact key

end LTFixedRank
