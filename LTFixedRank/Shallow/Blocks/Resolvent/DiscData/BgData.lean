import LTFixedRank.Shallow.BgFacts
import LTFixedRank.Shallow.Budget.Stage

/-!
# The background data of the disc bound

`ShallowCells.eventually_bg_data_proof`: eventually, uniformly on the window, the full background
`𝒲 = C.bg n` and the cells are `BSData` and integrable, `-u²` is not an eigenvalue of `-Δ - 𝒲`,
the cells lie off the component discs, and `|Γ_u^𝒲(x, y)| ≤ 2 G_u(x - y)` for
`A_c < |x - X_c| < 4A_c` and `y` in a cell.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

namespace BgData

private theorem U_nonneg_bd (n : ℕ) (x : Plane) : 0 ≤ F.U n x := by
  have h : F.Z n x ≤ F.U₀ n x := by
    unfold FinalStage.Z FinalStage.U₀
    by_cases hx : x ∈ F.Ω n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact min_le_left _ _
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  simp only [FinalStage.U, Pi.sub_apply]; linarith

private theorem Y_le_V'_bd (C : ShallowCells F) (n : ℕ) (i : Fin F.q) (x : Plane) :
    C.Y n i x ≤ F.V' n x := by
  refine le_trans ?_ (Budget.U_le F n x)
  rw [C.Y_eq]; exact Set.indicator_le_self' (fun y _ => U_nonneg_bd n y) x

/-- Eventually the component centres are more than `5 max(A_c, A_c')` apart. -/
theorem eventually_sep (F : FinalStage T) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c c' : Fin F.components.nc,
    c ≠ c' → 5 * max (F.components.A n c) (F.components.A n c') <
      ‖F.components.centre n c - F.components.centre n c'‖ := by
  rw [Filter.eventually_all]; intro c
  rw [Filter.eventually_all]; intro c'
  by_cases hcc : c = c'
  · exact Filter.Eventually.of_forall fun _ h => absurd hcc h
  filter_upwards [(F.components.sep c c' hcc).eventually_gt_atTop 5] with n hn _
  have hA : 0 < max (F.components.A n c) (F.components.A n c') :=
    lt_max_of_lt_left (F.components.A_pos n c)
  rwa [lt_div_iff₀ hA] at hn

end BgData

theorem ShallowCells.eventually_bg_data_proof (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      BSData (T.γ n) (C.bg n) ∧ Integrable (C.bg n) ∧ NoEigenAt (C.bg n) u ∧
      (∀ i, BSData (T.γ n) (C.Y n i) ∧ Integrable (C.Y n i)) ∧
      (∀ c i x, C.Y n i x ≠ 0 → F.components.A n c < ‖x - F.components.centre n c‖) ∧
      ∀ c i, ∀ᵐ p ∂(volume.prod volume),
        F.components.A n c < ‖p.1 - F.components.centre n c‖ →
        ‖p.1 - F.components.centre n c‖ < 4 * F.components.A n c → C.Y n i p.2 ≠ 0 →
        |resolventKernel (C.bg n) u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2) := by
  have hYΩ : ∀ n i x, C.Y n i x ≠ 0 → x ∈ F.Ω n := by
    intro n i x hx
    by_contra h
    exact hx (by
      rw [C.Y_eq]
      exact Set.indicator_of_notMem (s := closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n)
        (fun hm => h hm.2) _)
  filter_upwards [bg_kernel_bounds C, F.components.disc_sub, BgData.eventually_sep F]
    with n hker hdisc hsep u hu
  obtain ⟨hne, hae⟩ := hker u hu
  have hoff : ∀ c i x, C.Y n i x ≠ 0 → F.components.A n c < ‖x - F.components.centre n c‖ := by
    intro c i x hx
    by_contra h
    exact hdisc c (mem_closedBall.2 (by rw [dist_eq_norm]; exact not_lt.1 h)) (hYΩ n i x hx)
  refine ⟨⟨C.bg_measurable n, C.bg_nonneg n, C.bg_memLp n⟩, C.bg_integrable n, hne,
    fun i => ?_, hoff, fun c i => ?_⟩
  · have hle : ∀ x, C.Y n i x ≤ F.V' n x := fun x => BgData.Y_le_V'_bd C n i x
    have h0 : ∀ x, 0 ≤ C.Y n i x := fun x => by
      rw [C.Y_eq]; exact Set.indicator_nonneg (fun y _ => BgData.U_nonneg_bd n y) x
    exact ⟨⟨C.Y_meas n i, h0, (F.dominated_V' n (C.Y_meas n i) h0 hle).2.2.2⟩, C.Y_int n i⟩
  · filter_upwards [hae] with p hp h1 h2 hY
    have hp1 : p.1 ∈ F.Ω n := by
      by_contra hn
      obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 (F.components.cut_sub n hn)
      rw [mem_closedBall, dist_eq_norm] at hc'
      have hcc : c ≠ c' := by
        rintro rfl; exact absurd hc' (not_le.2 h1)
      have := hsep c c' hcc
      have htri : ‖F.components.centre n c - F.components.centre n c'‖ ≤
          ‖p.1 - F.components.centre n c‖ + ‖p.1 - F.components.centre n c'‖ := by
        calc _ = ‖(p.1 - F.components.centre n c') - (p.1 - F.components.centre n c)‖ := by
                congr 1; abel
          _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
      have := le_max_left (F.components.A n c) (F.components.A n c')
      have := le_max_right (F.components.A n c) (F.components.A n c')
      linarith
    obtain ⟨hk0, hk⟩ := hp hp1 (hYΩ n i p.2 hY)
    rwa [abs_of_nonneg hk0]

end LTFixedRank
