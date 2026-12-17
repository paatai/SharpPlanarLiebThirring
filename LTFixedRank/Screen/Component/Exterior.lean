import LTFixedRank.Screen.Component.Setup
import LTFixedRank.Screen.Component.Exterior.Bound
import LTFixedRank.Scalar.RankOne
import LTFixedRank.Optimizer.FirstVariation
import LTFixedRank.Optimizer.Existence.Dichotomy.IMS
import LTFixedRank.Spectral.Resolvent.Extensions.Compose

/-!
# The exterior bound for the star norm (interface)

Paper, Section 3.1: for `f` supported outside `B(0, S'/8)`, `⟪f, S_k f⟫ ≥ (1 - C/S'²) ‖f‖²`
(cutoff argument with the `h₀` negative eigenfunctions and the small far part), hence
`‖f‖_* ≤ C ‖f‖` by `StarNorm.Setup.starSq_le_of_inner_S_ge`. The proof is
`ExteriorBound.exterior_bound_aux` (`Screen/Component/Exterior/Bound.lean`) with the outer cutoff
at `R = S'/16`, the eigenfunctions of `minmax_attained`, the count `kSq W (h₀ + 1) = 0`, and the
relative form bound `‖W_f‖_p L₁^{1/p} ≤ 1/8` of the far part from `(farinputs)`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

/-- The exterior bound `⟪g, S_k g⟫ ≥ (1 - C/S'²) ‖g‖²` for `g` vanishing on `B(0, S'/8)`. -/
theorem exterior_bound (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ g : L2, (∀ᵐ x ∂volume, ‖x‖ < S' n / 8 → g x = 0) →
      (1 - C / S' n ^ 2) * ‖g‖ ^ 2 ≤ ⟪g, bsInv (W n) (k n) g⟫_ℝ := by
  open ExteriorBound in
  obtain ⟨K₀, hK₀, hcut⟩ := exists_cutoffOut
  obtain ⟨C₁, hC₁, hL1⟩ := L1_upper
  obtain ⟨c, hc, hdepth⟩ := H.depth_large
  refine ⟨2048 * h₀ * K₀, ?_⟩
  set δ : ℝ := c / (8 * (1 + C₁))
  have hδ : 0 < δ := by positivity
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), γ n < min (c / 2) 1 :=
    H.γ_lim.eventually (gt_mem_nhds (by positivity))
  have hfar := H.far.eventually (gt_mem_nhds hδ)
  filter_upwards [component_setup H hh, hγ1, hfar] with n hset hγn han
  obtain ⟨X, hX, -⟩ := hset
  intro g hg
  have hγ0 := H.γ_pos n
  have hW := H.admissible n
  have hk := H.k_pos n
  have hγc : γ n < c / 2 := lt_of_lt_of_le hγn (min_le_left _ _)
  have hγ1' : γ n ≤ 1 := (lt_of_lt_of_le hγn (min_le_right _ _)).le
  set T := Real.log (1 / k n) with hT_def
  have hTc : c / γ n ≤ T := by rw [div_le_iff₀ hγ0]; linarith [hdepth n]
  have hT2 : 2 < T := by
    have : 2 < c / γ n := by rw [lt_div_iff₀ hγ0]; linarith
    linarith
  have hT0 : 0 < T := by linarith
  have hk2 : k n ^ 2 ≤ 1 / 8 := by
    have h1 : Real.exp 2 < 1 / k n := by
      rw [← Real.exp_log (one_div_pos.2 hk)]; exact Real.exp_lt_exp.2 hT2
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 : k n < 1 / 3 := by
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3)]
      have := lt_of_le_of_lt h3 h1
      rw [lt_div_iff₀ hk] at this; linarith
    nlinarith
  have hS'1 := (H.radii n).1
  have hS1 : 1 ≤ S n := le_trans hS'1 (H.radii n).2.le
  set R : ℝ := S' n / 16
  have hR : 0 < R := by positivity
  set Wf := {x | S' n / 16 ≤ ‖x‖}.indicator (W n)
  have hS : MeasurableSet {x : Plane | S' n / 16 ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hWfm : Measurable Wf := hW.1.indicator hS
  have hWf0 : ∀ x, 0 ≤ Wf x := fun x => Set.indicator_nonneg (fun x _ => hW.2.1 x) x
  have hWfp : MemLp Wf (ENNReal.ofReal (1 + γ n)) := hW.2.2.1.indicator hS.nullMeasurableSet
  set ε := lpNorm (γ n) Wf * L1 (γ n) ^ (1 / Exps.p (γ n))
  have hform : ∀ g : H1, formV Wf g g ≤ ε * ‖g‖ ^ 2 := formV_le_lpNorm hγ0 hWfm hWf0 hWfp
  have hlp0 := lpNorm_nonneg (γ n) Wf hWf0
  have hε0 : 0 ≤ ε := mul_nonneg hlp0 (Real.rpow_nonneg (L1_nonneg _) _)
  -- the far part is small
  have hε : ε ≤ 1 / 8 := by
    have hSQ : 1 ≤ S n ^ (2 / Exps.Q (γ n)) :=
      Real.one_le_rpow hS1 (div_nonneg zero_le_two (Exps.Q_pos hγ0).le)
    have ha : T * S n ^ (2 / Exps.Q (γ n)) * lpNorm (γ n) Wf < δ := han
    have hlp : lpNorm (γ n) Wf ≤ δ * γ n / c := by
      have h1 : T * lpNorm (γ n) Wf < δ := by
        refine lt_of_le_of_lt ?_ ha
        have := mul_le_mul_of_nonneg_left hSQ hT0.le
        nlinarith
      have h2 : c / γ n * lpNorm (γ n) Wf ≤ δ := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ0] at h2
      rw [le_div_iff₀ hc]; linarith
    have hL : L1 (γ n) ^ (1 / Exps.p (γ n)) ≤ 1 + C₁ / γ n := by
      have hp1 : 1 / Exps.p (γ n) ≤ 1 := by
        rw [div_le_one (Exps.p_pos hγ0)]; exact (Exps.one_lt_p hγ0).le
      have hp0 : 0 ≤ 1 / Exps.p (γ n) := (one_div_pos.2 (Exps.p_pos hγ0)).le
      rcases le_or_gt (L1 (γ n)) 1 with h | h
      · have := Real.rpow_le_one (L1_nonneg _) h hp0
        have : 0 ≤ C₁ / γ n := by positivity
        linarith
      · have h1 := Real.rpow_le_rpow_of_exponent_le h.le hp1
        rw [Real.rpow_one] at h1
        linarith [hL1 (γ n) hγ0 hγ1']
    calc ε ≤ δ * γ n / c * (1 + C₁ / γ n) :=
          mul_le_mul hlp hL (Real.rpow_nonneg (L1_nonneg _) _) (by positivity)
      _ = δ * (γ n + C₁) / c := by field_simp
      _ ≤ δ * (1 + C₁) / c := by gcongr
      _ = 1 / 8 := by simp only [δ]; field_simp
  -- eigenfunctions of the `h₀` negative levels
  have hcount := H.count n
  have hkpos : 0 < kSq (W n) h₀ := lt_of_lt_of_le (by simp) hcount.1
  obtain ⟨e, he, heig⟩ := minmax_attained hγ0 hW hkpos
  set κ : Fin h₀ → ℝ := fun i => (kSq (W n) ((i : ℕ) + 1)).toReal.sqrt
  have hκ4 : ∀ i, 1 / 4 ≤ κ i ^ 2 := fun i => by
    simp only [κ]
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    have h1 : ENNReal.ofReal (1 / 4) ≤ kSq (W n) ((i : ℕ) + 1) :=
      hcount.1.trans (kSq_antitone (W n) (by omega))
    exact (ENNReal.ofReal_le_iff_le_toReal (kSq_ne_top hγ0 hW (by omega))).1 h1
  have hpos := energy_nonneg_of_orth hγ0 hW hcount.2 e he κ heig
    (fun i => lt_of_lt_of_le (by norm_num) (hκ4 i))
  have hg' : ∀ᵐ x ∂volume, ‖x‖ < 2 * R → g x = 0 := by
    filter_upwards [hg] with x hx h
    exact hx (by simp only [R] at h; linarith)
  have key := exterior_bound_aux hγ0 hW hk hk2 hR hK₀ (hcut R hR) hX.right_inv e he κ heig hκ4
    hpos hε0 hε hform g hg'
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) key
  have hS'0 : 0 < S' n := by linarith
  have e1 : 64 * (h₀ : ℝ) * ε * K₀ / R ^ 2 = 64 * 256 * h₀ * ε * K₀ / S' n ^ 2 := by
    simp only [R]; field_simp; ring
  rw [e1]
  have : 64 * 256 * (h₀ : ℝ) * ε * K₀ ≤ 2048 * h₀ * K₀ := by
    have : (0 : ℝ) ≤ h₀ * K₀ := by positivity
    nlinarith
  have hS2 : 0 < S' n ^ 2 := by positivity
  rw [sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_right this hS2.le

end LTFixedRank
