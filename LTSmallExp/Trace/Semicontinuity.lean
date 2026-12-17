import LTSmallExp.Trace.MatrixFacts

/-!
# Lower semicontinuity of the positive index

For a continuous family `z ↦ M z` of real symmetric matrices, `z ↦ n₊(M z)` is lower
semicontinuous: a subspace on which the quadratic form of `M z₀` is positive definite stays positive
for `z` near `z₀` (compactness of its unit sphere). In particular `z ↦ n₊(M(e^z))` is measurable.
-/

open Matrix Filter Topology Set

noncomputable section

namespace LTSmallExp.Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the quadratic form of `M z₀` is positive on the nonzero vectors of `W`, so is that of `M z`
for `z` near `z₀`. -/
theorem eventually_formOn {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, Continuous fun z => M z i j) {z₀ : X} (W : Submodule ℝ (ι → ℝ))
    (hW : LTFixedRank.FormOn (Ioi 0) (toBilin' (M z₀)) W) :
    ∀ᶠ z in 𝓝 z₀, LTFixedRank.FormOn (Ioi 0) (toBilin' (M z)) W := by
  set S : Set (ι → ℝ) := (W : Set (ι → ℝ)) ∩ Metric.sphere 0 1 with hSdef
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left W.isClosed_of_finiteDimensional
  have hcont : Continuous fun p : X × (ι → ℝ) => p.2 ⬝ᵥ (M p.1 *ᵥ p.2) := by
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      (continuous_finsetSum _ fun j _ => ((hM i j).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd))
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ v ∈ S, 0 < v ⬝ᵥ (M z *ᵥ v) := by
    refine hS.eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := by
      intro h
      have h1 := hv.2
      rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
      norm_num at h1
    have hpos : 0 < v ⬝ᵥ (M z₀ *ᵥ v) := by
      have h1 := hW v hv.1 hv0
      simpa [Matrix.toBilin'_apply'] using h1
    exact continuousAt_const.eventually_lt hcont.continuousAt hpos
  filter_upwards [hev] with z hz
  intro w hw hw0
  simp only [Set.mem_Ioi, Matrix.toBilin'_apply']
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hc : 0 < ‖w‖⁻¹ := inv_pos.2 hn
  have hmem : ‖w‖⁻¹ • w ∈ S :=
    ⟨W.smul_mem _ hw, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']⟩
  have h := hz _ hmem
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left hc).1 ((mul_pos_iff_of_pos_left hc).1 h)

/-- `z ↦ n₊(M z)` is lower semicontinuous for a continuous family of symmetric matrices. -/
theorem lowerSemicontinuous_posIndex {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, Continuous fun z => M z i j) (hsym : ∀ z, (M z).IsHermitian) :
    LowerSemicontinuous fun z => ((posIndex (M z)).toNat : ℝ) := by
  intro z₀ y hy
  have hfin : posIndex (M z₀) < ⊤ := by
    rw [posIndex_eq_card (hsym z₀)]; exact ENat.natCast_lt_top _
  obtain ⟨⟨W, hWfd, hWform⟩, hWeq⟩ := ENat.exists_eq_iSup_of_lt_top
    (f := fun W : {W : Submodule ℝ (ι → ℝ) //
      FiniteDimensional ℝ W ∧ LTFixedRank.FormOn (Ioi 0) (toBilin' (M z₀)) W} =>
        (Module.finrank ℝ W.1 : ℕ∞)) hfin
  have := hWfd
  have h0 : posIndex (M z₀) = Module.finrank ℝ W := hWeq.symm
  filter_upwards [eventually_formOn hM W hWform] with z hz
  have h1 : (Module.finrank ℝ W : ℕ∞) ≤ posIndex (M z) := LTFixedRank.le_formIndex W hz
  have hne : posIndex (M z) ≠ ⊤ := by rw [posIndex_eq_card (hsym z)]; exact ENat.natCast_ne_top _
  have h2 := ENat.toNat_le_toNat h1 hne
  rw [ENat.toNat_natCast] at h2
  have hy' : y < ((posIndex (M z₀)).toNat : ℝ) := hy
  rw [h0, ENat.toNat_natCast] at hy'
  exact hy'.trans_le (by exact_mod_cast h2)

end LTSmallExp.Trace
