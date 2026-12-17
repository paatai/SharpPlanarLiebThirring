import LTFixedRank.Tree.Terminal.PointBounds
import LTFixedRank.Tree.Terminal.Kernel

/-!
# Supporting facts for the assembly of `bounded_margin`

* `sqrt_marginSum_le`: `√S ≤ 12 n e^{-d}` when all scaled distances are `≥ d ≥ 1`.
* `exists_threshold`: `d^k e^{-d/4} ≤ ε'` for `d` large.
* `nullity_eq_zero_of_det_ne_zero`, `det_neg_eq_zero_of_nullity_pos`.
* `openThin`: the open thin strip, and the orders of the separate scalars there
  (`analyticOrderNatAt_site`).
-/

open Complex Set Filter Matrix
open scoped Topology

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

lemma sqrt_marginSum_le {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ} {d : ℝ} (hd : 1 ≤ d)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hdD : ∀ i j, i ≠ j → d ≤ D i j) :
    √(marginSum ℓ D) ≤ 12 * n * Real.exp (-d) := by
  have hterm : ∀ i j, i ≠ j → besselK0 (Real.exp (ℓ i) * D i j) ^ 2 ≤ (12 * Real.exp (-d)) ^ 2 := by
    intro i j hij
    have hx : d ≤ Real.exp (ℓ i) * D i j :=
      (hdD i j hij).trans (le_mul_of_one_le_left (by linarith [hdD i j hij]) (Real.one_le_exp (hℓ i)))
    have h1 := (besselK0_antitoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) hx).trans
      (besselK0_le_twelve_exp hd)
    exact pow_le_pow_left₀ (besselK0_nonneg _) h1 2
  have hS : marginSum ℓ D ≤ (12 * n * Real.exp (-d)) ^ 2 := by
    calc marginSum ℓ D ≤ ∑ _i : Fin n, ∑ _j : Fin n, (12 * Real.exp (-d)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ∑ j ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i j) ^ 2
              ≤ ∑ j ∈ Finset.univ.erase i, (12 * Real.exp (-d)) ^ 2 :=
                Finset.sum_le_sum fun j hj => hterm i j (Finset.mem_erase.1 hj).1.symm
            _ ≤ ∑ _j : Fin n, (12 * Real.exp (-d)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => sq_nonneg _)
      _ = (12 * n * Real.exp (-d)) ^ 2 := by simp; ring
  rw [Real.sqrt_le_left (by positivity)]
  exact hS

lemma exists_threshold (k : ℕ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ D₀ : ℝ, ∀ d, D₀ ≤ d → d ^ k * Real.exp (-(d / 4)) ≤ ε' := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have h2 : Tendsto (fun d : ℝ => (4 : ℝ) ^ k * ((d / 4) ^ k * Real.exp (-(d / 4)))) atTop
      (𝓝 ((4 : ℝ) ^ k * 0)) := h.const_mul _
  rw [mul_zero] at h2
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (h2.eventually (ge_mem_nhds hε'))
  refine ⟨D₀, fun d hd => ?_⟩
  have := hD₀ d hd
  calc d ^ k * Real.exp (-(d / 4)) = (4 : ℝ) ^ k * ((d / 4) ^ k * Real.exp (-(d / 4))) := by
        rw [div_pow]; field_simp
    _ ≤ ε' := this

lemma nullity_eq_zero_of_det_ne_zero {A : Matrix (Fin n) (Fin n) ℂ} (h : A.det ≠ 0) :
    nullity A = 0 := by
  rw [nullity, Submodule.finrank_eq_zero, eq_bot_iff]
  intro v hv
  by_contra hv0
  apply h
  exact exists_mulVec_eq_zero_iff.1 ⟨v, hv0, by simpa using hv⟩

lemma det_neg_eq_zero_of_nullity_pos {A : Matrix (Fin n) (Fin n) ℂ} (h : 1 ≤ nullity A) :
    (-A).det = 0 := by
  by_contra h0
  rw [det_neg] at h0
  have : A.det ≠ 0 := fun h' => h0 (by rw [h', mul_zero])
  rw [nullity_eq_zero_of_det_ne_zero this] at h
  omega

/-- The open thin strip `{-β < re z < B + β, |im z| < y₁}`. -/
def openThin (B β y₁ : ℝ) : Set ℂ := {z | -β < z.re ∧ z.re < B + β ∧ |z.im| < y₁}

lemma isOpen_openThin (B β y₁ : ℝ) : IsOpen (openThin B β y₁) := by
  have h1 : IsOpen {z : ℂ | -β < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < B + β} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | |z.im| < y₁} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  exact h1.inter (h2.inter h3)

lemma openThin_subset_thin (B β y₁ : ℝ) : openThin B β y₁ ⊆ thinStrip B β y₁ :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩

lemma openThin_subset_strip {B β y₁ : ℝ} (hy₁ : y₁ ≤ β) : openThin B β y₁ ⊆ termStrip B β :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, lt_of_lt_of_le h3 hy₁⟩

/-- Orders of a separate scalar on the open thin strip (in `ℕ∞`). -/
lemma analyticOrderAt_site {B β C ε : ℝ} {f : ℂ → ℂ} {ℓ : ℝ} (h : SiteHyp B β C ε f ℓ)
    (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4) {s : ℂ}
    (hs : s ∈ openThin B β (min (β / 4) (1 / (8 * C)))) :
    analyticOrderAt f s = if s = ℓ then 1 else 0 := by
  have hy : min (β / 4) (1 / (8 * C)) ≤ β := (min_le_left _ _).trans (by linarith)
  have hsS := openThin_subset_strip hy hs
  have han : AnalyticAt ℂ f s :=
    h.an.analyticOnNhd (isOpen_termStrip B β) s hsS
  split_ifs with hsl
  · subst hsl
    have hα : deriv f ℓ ≠ 0 := by
      rw [← h.alpha_ell]
      intro h0
      have := h.norm_alpha_ge hβ hC hε (openThin_subset_thin _ _ _ hs)
      rw [h0] at this; simp at this; linarith
    exact han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h.zero hα
  · have hne : f s ≠ 0 := by
      rw [h.eq_mul_alpha s]
      refine mul_ne_zero (sub_ne_zero.2 hsl) fun h0 => ?_
      have := h.norm_alpha_ge hβ hC hε (openThin_subset_thin _ _ _ hs)
      rw [h0] at this; simp at this; linarith
    exact analyticOrderAt_eq_zero.2 (Or.inr hne)

/-- Orders of a separate scalar on the open thin strip. -/
lemma analyticOrderNatAt_site {B β C ε : ℝ} {f : ℂ → ℂ} {ℓ : ℝ} (h : SiteHyp B β C ε f ℓ)
    (hβ : 0 < β) (hC : 0 < C) (hε : ε ≤ 1 / 4) {s : ℂ}
    (hs : s ∈ openThin B β (min (β / 4) (1 / (8 * C)))) :
    analyticOrderNatAt f s = if s = ℓ then 1 else 0 := by
  have hy : min (β / 4) (1 / (8 * C)) ≤ β := (min_le_left _ _).trans (by linarith)
  have hsS := openThin_subset_strip hy hs
  have han : AnalyticAt ℂ f s :=
    h.an.analyticOnNhd (isOpen_termStrip B β) s hsS
  split_ifs with hsl
  · subst hsl
    have hα : deriv f ℓ ≠ 0 := by
      rw [← h.alpha_ell]
      intro h0
      have := h.norm_alpha_ge hβ hC hε (openThin_subset_thin _ _ _ hs)
      rw [h0] at this; simp at this; linarith
    have := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h.zero hα
    simp [analyticOrderNatAt, this]
  · have hne : f s ≠ 0 := by
      rw [h.eq_mul_alpha s]
      refine mul_ne_zero (sub_ne_zero.2 hsl) fun h0 => ?_
      have := h.norm_alpha_ge hβ hC hε (openThin_subset_thin _ _ _ hs)
      rw [h0] at this; simp at this; linarith
    have : analyticOrderAt f s = 0 := analyticOrderAt_eq_zero.2 (Or.inr hne)
    simp [analyticOrderNatAt, this]

end LTFixedRank
