import LTSmallExp.Disks.LocDefs
import LTSmallExp.Disks.LamCrude

/-!
# The set `K` is nonempty (paper, lines 324–330)

Averaging the restrictions `Z 1_{B(y,g⁴)}` over the centers loses `O(g log(1/g))` in the norm at
momentum one (the remainder of the averaging lemma, with unit-disk mass `O(g)`). Since
`‖B_Z(1)‖ = 1` and `g log(1/g) = o(α)`, some center has `‖B_{Z 1_{B(y,g⁴)}}(1)‖ ≥ 1 - α`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul)

/-- `log(1/g) ≤ 4 g^{-1/4}` for `g > 0`. -/
theorem log_one_div_le {g : ℝ} (hg : 0 < g) : Real.log (1 / g) ≤ 4 * g ^ (-(1 / 4 : ℝ)) := by
  have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 / g) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Real.div_rpow zero_le_one hg.le, Real.one_rpow] at h
  have he : 1 / g ^ (1 / 4 : ℝ) / (1 / 4) = 4 * g ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hg.le]
    field_simp
  linarith

/-- `g log(1/g) (1 + 4 log(1/g)) ≤ 68 g^{1/2}` for `0 < g ≤ 1`. -/
theorem mul_log_mul_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    g * Real.log (1 / g) * (1 + 4 * Real.log (1 / g)) ≤ 68 * g ^ (1 / 2 : ℝ) := by
  have hL0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg]; linarith)
  have hL := log_one_div_le hg
  set u : ℝ := g ^ (-(1 / 4 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hg _
  have hgu : g * u = g ^ (3 / 4 : ℝ) := by
    rw [hu, ← Real.rpow_one_add' hg.le (by norm_num)]
    norm_num
  have hguu : g * u * u = g ^ (1 / 2 : ℝ) := by
    rw [hgu, hu, ← Real.rpow_add hg]
    norm_num
  have h34 : g ^ (3 / 4 : ℝ) ≤ g ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  calc g * Real.log (1 / g) * (1 + 4 * Real.log (1 / g))
      ≤ g * (4 * u) * (1 + 4 * (4 * u)) := by gcongr
    _ = 4 * (g * u) + 64 * (g * u * u) := by ring
    _ ≤ 68 * g ^ (1 / 2 : ℝ) := by rw [hguu, hgu]; linarith

/-- **`K ≠ ∅`** (paper, lines 324–330). -/
theorem wellSet_nonempty : ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ 1 / 8 → (wellSet g Z).Nonempty := by
  obtain ⟨Cu, hCu, hdisk⟩ := unit_disk
  obtain ⟨C₂, hC₂, hrem⟩ := integral_freeKernel_one_sub_overlap_le
  set g₀ : ℝ := min (1 / 2) ((1 / (68 * C₂ * Cu)) ^ 2) with hg₀
  have hg₀0 : 0 < g₀ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hg₀0] with g hg n Cs lam ε Z hZ hε
  obtain ⟨hg0, hgg₀⟩ := hg
  have hg2 : g ≤ 1 / 2 := hgg₀.le.trans (min_le_left _ _)
  have hg1 : g ≤ 1 := by linarith
  have hZp : IsPot g Z := hZ.admissible.isPot
  obtain ⟨-, hmass⟩ := hdisk hg0 hg1 hZ hε
  by_contra hK
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hK
  set L : ℝ := Real.log (1 / g) with hLdef
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hg0]; linarith)
  have hρ0 : 0 < g ^ 4 := by positivity
  have hρ : g ^ 4 ≤ 1 / 2 := by
    have : g ^ 4 ≤ g := pow_le_of_le_one hg0.le hg1 (by norm_num)
    linarith
  have hS : ∀ y, ‖bsMul ((ball y (g ^ 4)).indicator Z) 1‖ ≤ 1 - alpha g := fun y => by
    have := hK y
    simp only [wellSet, Set.mem_setOf_eq, not_le] at this
    exact this.le
  have hB := norm_bsMul_le_sup_add hg0 hZp one_pos hρ0 hS (hrem hg0 hZp hρ0 hρ hmass)
  rw [norm_bsMul_one_of_pole hg0 hZ.admissible hZ.pole_eq] at hB
  have hlog4 : Real.log (1 / g ^ 4) = 4 * L := by
    rw [hLdef, ← one_div_pow, Real.log_pow]
    norm_num
  rw [hlog4] at hB
  have hα : alpha g = 1 / L := rfl
  rw [hα] at hB
  have hsmall : C₂ * Cu * (g * L * (1 + 4 * L)) < 1 := by
    have h1 := mul_log_mul_le hg0 hg1
    have h2 : g ^ (1 / 2 : ℝ) < 1 / (68 * C₂ * Cu) := by
      have hlt : g < (1 / (68 * C₂ * Cu)) ^ 2 := hgg₀.trans_le (min_le_right _ _)
      calc g ^ (1 / 2 : ℝ) < ((1 / (68 * C₂ * Cu)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow hg0.le hlt (by norm_num)
        _ = 1 / (68 * C₂ * Cu) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hCC : 0 < C₂ * Cu := mul_pos hC₂ hCu
    calc C₂ * Cu * (g * L * (1 + 4 * L)) ≤ C₂ * Cu * (68 * g ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hCC.le
      _ < C₂ * Cu * (68 * (1 / (68 * C₂ * Cu))) := by gcongr
      _ = 1 := by field_simp
  have hE : C₂ * (Cu * g) * (1 + 4 * L) < 1 / L := by
    rw [lt_div_iff₀ hL]
    nlinarith
  linarith

end LTSmallExp.Disks
