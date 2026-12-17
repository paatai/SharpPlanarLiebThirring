import LTFixedRank.Shallow.FieldRep
import LTFixedRank.Shallow.Blocks.FreeGram
import LTFixedRank.Shallow.Blocks.Mixed
import LTFixedRank.Tree.Termination.Match

/-!
# Cross blocks of the top matrix

Paper, Section 6.6: for distinct tiny cores at distance `D_{lk} > 4ρ` (`ρ` the core radius), the
top block `A_{lk}(log u) = √Y_l Γ^𝒲_u √Y_k` satisfies, from `0 ≤ Γ^𝒲_u ≤ 2 G_u` on `Ω²`,
`‖A_{lk}(log u)‖ ≤ 2 G_u(D_{lk} - 4ρ) √(m_l m_k)` with `m_i = ∫ Y_i` (`topBlock_cross_le`,
Hilbert–Schmidt).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

lemma ShallowCells.rad_pos' (C : ShallowCells F) (n : ℕ) : 0 < C.rad n := by
  obtain ⟨ε, -, h⟩ := C.rad_eq; rw [h n]; positivity

/-- **Cross-block bound.** -/
theorem topBlock_cross_le (C : ShallowCells F) (n : ℕ) {u : ℝ} (hu : 0 < u)
    (hΓ : IsBoundedKernel volume (resolventKernel (C.bg n) u))
    (hbd : ∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      0 ≤ resolventKernel (C.bg n) u p.1 p.2 ∧
        resolventKernel (C.bg n) u p.1 p.2 ≤ 2 * freeKernel u (p.1 - p.2))
    {l k : Fin F.q} (hD : 4 * C.rad n < C.D n l k) :
    ‖C.topBlock n l k (Real.log u)‖ ≤
      2 * ((2 * Real.pi)⁻¹ * besselK0 (u * (C.D n l k - 4 * C.rad n))) *
        (Real.sqrt (∫ x, C.Y n l x) * Real.sqrt (∫ x, C.Y n k x)) := by
  set Γ := resolventKernel (C.bg n) u
  set Gm := (2 * Real.pi)⁻¹ * besselK0 (u * (C.D n l k - 4 * C.rad n))
  have hrad := C.rad_pos' n
  have hGm : 0 ≤ Gm := mul_nonneg (by positivity) (besselK0_nonneg _)
  set kk : Plane → Plane → ℝ := fun x y =>
    Real.sqrt (C.Y n l x) * Γ x y * Real.sqrt (C.Y n k y)
  have htop : C.topBlock n l k (Real.log u) = kernelOp volume kk := by
    simp only [ShallowCells.topBlock, Real.exp_log hu, kk, Γ]
  have hm : AEStronglyMeasurable (Function.uncurry kk) (volume.prod volume) :=
    (((C.Y_measurable n l).sqrt.comp measurable_fst).aestronglyMeasurable.mul
      hΓ.aestronglyMeasurable).mul ((C.Y_measurable n k).sqrt.comp measurable_snd).aestronglyMeasurable
  -- pointwise bound on the product
  have hpt : ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      ENNReal.ofReal (kk p.1 p.2 ^ 2) ≤
        ENNReal.ofReal ((2 * Gm) ^ 2) * (ENNReal.ofReal (C.Y n l p.1) * ENNReal.ofReal (C.Y n k p.2)) := by
    filter_upwards [hbd] with p hp
    rw [← ENNReal.ofReal_mul (C.Y_nonneg n l _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hY1 := C.Y_nonneg n l p.1
    have hY2 := C.Y_nonneg n k p.2
    have hsq : kk p.1 p.2 ^ 2 = C.Y n l p.1 * Γ p.1 p.2 ^ 2 * C.Y n k p.2 := by
      simp only [kk, mul_pow, Real.sq_sqrt hY1, Real.sq_sqrt hY2]
    rw [hsq]
    by_cases h1 : C.Y n l p.1 = 0
    · rw [h1]; simp
    by_cases h2 : C.Y n k p.2 = 0
    · rw [h2]; simp
    obtain ⟨hx1, hx1Ω⟩ := C.mem_of_Y_ne_zero h1
    obtain ⟨hx2, hx2Ω⟩ := C.mem_of_Y_ne_zero h2
    obtain ⟨hΓ0, hΓ1⟩ := hp hx1Ω hx2Ω
    have hdist : C.D n l k - 4 * C.rad n ≤ ‖p.1 - p.2‖ := by
      have h1' : ‖p.1 - C.x n l‖ ≤ 2 * C.rad n := by rw [← dist_eq_norm]; exact hx1
      have h2' : ‖p.2 - C.x n k‖ ≤ 2 * C.rad n := by rw [← dist_eq_norm]; exact hx2
      have : C.D n l k ≤ ‖p.1 - C.x n l‖ + ‖p.1 - p.2‖ + ‖p.2 - C.x n k‖ := by
        unfold ShallowCells.D
        calc ‖C.x n l - C.x n k‖ = ‖(C.x n l - p.1) + (p.1 - p.2) + (p.2 - C.x n k)‖ := by
              congr 1; abel
          _ ≤ ‖C.x n l - p.1‖ + ‖p.1 - p.2‖ + ‖p.2 - C.x n k‖ := norm_add₃_le
          _ = _ := by rw [norm_sub_rev (C.x n l)]
      linarith
    have hpos : 0 < u * (C.D n l k - 4 * C.rad n) := mul_pos hu (by linarith)
    have hG : freeKernel u (p.1 - p.2) ≤ Gm := by
      unfold freeKernel
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact besselK0_antitoneOn hpos (lt_of_lt_of_le hpos (mul_le_mul_of_nonneg_left hdist hu.le))
        (mul_le_mul_of_nonneg_left hdist hu.le)
    have hΓ2 : Γ p.1 p.2 ≤ 2 * Gm := hΓ1.trans (by linarith)
    have : Γ p.1 p.2 ^ 2 ≤ (2 * Gm) ^ 2 := pow_le_pow_left₀ hΓ0 hΓ2 2
    calc C.Y n l p.1 * Γ p.1 p.2 ^ 2 * C.Y n k p.2
        ≤ C.Y n l p.1 * (2 * Gm) ^ 2 * C.Y n k p.2 := by gcongr
      _ = (2 * Gm) ^ 2 * (C.Y n l p.1 * C.Y n k p.2) := by ring
  have hmeas2 : AEMeasurable (fun p : Plane × Plane => ENNReal.ofReal (Function.uncurry kk p ^ 2))
      (volume.prod volume) := (hm.aemeasurable.pow_const 2).ennreal_ofReal
  have hYi : ∀ i, ∫⁻ x, ENNReal.ofReal (C.Y n i x) = ENNReal.ofReal (∫ x, C.Y n i x) := fun i =>
    (ofReal_integral_eq_lintegral_ofReal (C.Y_int n i)
      (Filter.Eventually.of_forall fun x => C.Y_nonneg n i x)).symm
  have hHS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (kk x y ^ 2) ≤
      ENNReal.ofReal ((2 * Gm * (Real.sqrt (∫ x, C.Y n l x) * Real.sqrt (∫ x, C.Y n k x))) ^ 2) := by
    have h1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (kk x y ^ 2) =
        ∫⁻ p, ENNReal.ofReal (Function.uncurry kk p ^ 2) ∂(volume.prod volume) :=
      (lintegral_prod _ hmeas2).symm
    rw [h1]
    calc ∫⁻ p, ENNReal.ofReal (Function.uncurry kk p ^ 2) ∂(volume.prod volume)
        ≤ ∫⁻ p : Plane × Plane, ENNReal.ofReal ((2 * Gm) ^ 2) *
            (ENNReal.ofReal (C.Y n l p.1) * ENNReal.ofReal (C.Y n k p.2)) ∂(volume.prod volume) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal ((2 * Gm) ^ 2) *
            ((∫⁻ x, ENNReal.ofReal (C.Y n l x)) * ∫⁻ y, ENNReal.ofReal (C.Y n k y)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_prod_mul (C.Y_measurable n l).ennreal_ofReal.aemeasurable
            (C.Y_measurable n k).ennreal_ofReal.aemeasurable
      _ = _ := by
          have hl0 : 0 ≤ ∫ x, C.Y n l x := integral_nonneg fun x => C.Y_nonneg n l x
          have hk0 : 0 ≤ ∫ x, C.Y n k x := integral_nonneg fun x => C.Y_nonneg n k x
          rw [hYi, hYi, ← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow (2 * Gm), mul_pow (Real.sqrt _), Real.sq_sqrt hl0, Real.sq_sqrt hk0]
  rw [htop]
  exact (hs_kernel_bound hm (by positivity) hHS).2

/-- The cross-block bound on the whole shallow window, eventually. -/
theorem topBlock_cross_le_window (C : ShallowCells F) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ l k : Fin F.q, 4 * C.rad n < C.D n l k →
      ‖C.topBlock n l k (Real.log u)‖ ≤
        2 * ((2 * Real.pi)⁻¹ * besselK0 (u * (C.D n l k - 4 * C.rad n))) *
          (Real.sqrt (∫ x, C.Y n l x) * Real.sqrt (∫ x, C.Y n k x)) := by
  filter_upwards [bg_kernel_bounds C] with n hn u hu l k hD
  have hu0 : 0 < u := by
    have h := hu.1
    have hh := F.h_pos n
    exact lt_of_lt_of_le (by positivity) h
  obtain ⟨hne, hbd⟩ := hn u hu
  exact topBlock_cross_le C n hu0 (C.bg_isBoundedKernel n hu0 hne) hbd hD

end LTFixedRank
