import LTFixedRank.Cut.NextExterior.StepCells
import LTFixedRank.Cut.NextExterior.StepComponents
import LTFixedRank.Cut.NextExterior.TransitionR
import LTFixedRank.Cut.NextExterior.ScreenStage
import LTFixedRank.Cut.Fields.Group

/-!
# Background and screen of the pre-final stage at the last positive gap

Paper §4.3, "How the next exterior is produced", the final positive gap: the testing momenta are
`k₊ u` with `u` in the shallow window, `|log u| = o(1/γ)` (`γ log(k_{m+1}/k_j) → 0` after the last
strict gap), while `γ log(k_m/k₊) ≥ c > 0` at the strict gap `m`. The background count is the
global count of the components of the next cut (`k_m²/2` below), and the screen is
`screen_of_stage` on the window `k₊ · shallowWindow`.

`posGap_background_of` and `posGap_screen_of` take the component outputs (global counts, slowest
depths, the conclusion of `screen_of_stage` at the momentum `k₊`) as hypotheses.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

namespace PosGapFields

/-- `γ^{-1/2} = o(1/γ)`: `γ · γ^{-1/2} → 0`. -/
lemma tendsto_gamma_mul_rpow_neg_half (T : OptSeq j) :
    Tendsto (fun n => T.γ n * T.γ n ^ (-(1 / 2 : ℝ))) (𝔘 : Filter ℕ) (𝓝 0) := by
  have h : Tendsto (fun n => Real.sqrt (T.γ n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp T.γ_lim
    rwa [Real.sqrt_zero] at this
  refine h.congr fun n => ?_
  have hγ := T.γ_pos n
  rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, mul_comm, ← div_eq_inv_mul,
    Real.div_sqrt]

/-- The shallow window, in units of `k₊`, has `|log u| ≤ w` with `γ w → 0`. -/
lemma abs_log_le_of_mem_shallowWindow {γ h u : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hu : u ∈ shallowWindow γ h) :
    0 < u ∧ |Real.log u| ≤ Real.log 2 + γ ^ (-(1 / 2 : ℝ)) + 2 * Real.log (1 / h) := by
  obtain ⟨hlo, hhi⟩ := hu
  have he := Real.exp_pos (γ ^ (-(1 / 2 : ℝ)))
  have hl0 : 0 < h ^ 2 * Real.exp (-(γ ^ (-(1 / 2 : ℝ)))) / 2 := by positivity
  have hu0 : 0 < u := hl0.trans_le hlo
  have hlh : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
  have hlh0 : Real.log h ≤ 0 := Real.log_nonpos hh.le hh1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hu0, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.log_le_log hl0 hlo
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  · have := Real.log_le_log hu0 hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_inv, Real.log_exp] at this
    linarith

variable {S : GroupStage T} {m : ℕ}

/-- The window bound behind the background count: eventually `4 (k₊ u)² ≤ k_m²/2` on the shallow
window. -/
lemma eventually_window_le (hj : 2 ≤ j) (S : GroupStage T) (ham : S.a ≤ m) (hmj : m < j)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
      0 < u ∧ 4 * (T.k n (m + 1) * u) ^ 2 ≤ T.k n m ^ 2 / 2 := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  obtain ⟨c, hc, hcev⟩ := hgap
  have hflat := tendsto_gamma_log_flat_tail T hmj hnostrict
  have hhalf := tendsto_gamma_mul_rpow_neg_half T
  have h6 : Tendsto (fun n => T.γ n * Real.log 6) (𝔘 : Filter ℕ) (𝓝 0) := by
    simpa using T.γ_lim.mul_const (Real.log 6)
  have hsum := (h6.add hflat).add hhalf
  rw [add_zero, add_zero] at hsum
  filter_upwards [hcev, hsum.eventually (gt_mem_nhds hc)] with n hcn hsn u hu
  have hγ := T.γ_pos n
  have hkj := stepK_pos T hj1 n hj1 le_rfl
  have hkp := stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hkm := stepK_pos T hj1 n (show 1 ≤ m by omega) hmj.le
  have hjp : T.k n j ≤ T.k n (m + 1) := stepK_antitone T n (by omega) (by omega)
  have hh : 0 < T.k n j / T.k n (m + 1) := div_pos hkj hkp
  have hh1 : T.k n j / T.k n (m + 1) ≤ 1 := (div_le_one hkp).2 hjp
  obtain ⟨hu0, -⟩ := abs_log_le_of_mem_shallowWindow hγ hh hh1 hu
  refine ⟨hu0, ?_⟩
  -- `log(6 k₊ u) ≤ log k_m`
  have hhi := hu.2
  have hlog : Real.log 6 + Real.log (T.k n (m + 1) / T.k n j) + T.γ n ^ (-(1 / 2 : ℝ)) ≤
      Real.log (T.k n m / T.k n (m + 1)) := by
    have : T.γ n * (Real.log 6 + Real.log (T.k n (m + 1) / T.k n j) +
        T.γ n ^ (-(1 / 2 : ℝ))) ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hγ
  have hexp := Real.exp_le_exp.2 hlog
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (div_pos hkp hkj),
    Real.exp_log (div_pos hkm hkp)] at hexp
  have hu' : u ≤ 2 * (T.k n (m + 1) / T.k n j) * Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := by
    rw [inv_div] at hhi; exact hhi
  have h3 : 3 * (T.k n (m + 1) * u) ≤ T.k n m := by
    have e1 : 6 * (T.k n (m + 1) / T.k n j) * Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) * T.k n (m + 1) ≤
        T.k n m := by
      rw [le_div_iff₀ hkp] at hexp; linarith
    have : 3 * (T.k n (m + 1) * u) ≤
        3 * (T.k n (m + 1) * (2 * (T.k n (m + 1) / T.k n j) *
          Real.exp (T.γ n ^ (-(1 / 2 : ℝ))))) := by gcongr
    linarith
  have hpos : 0 < T.k n (m + 1) * u := mul_pos hkp hu0
  nlinarith

/-- **`background` of the pre-final stage** from the global count of the components of the next
cut. -/
theorem posGap_background_of (hj : 2 ≤ j) (S : GroupStage T) (ham : S.a ≤ m) (hmj : m < j)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') {Ω' : ℕ → Set Plane}
    (hcnt : ∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a) + 1) = 0 ∧
        ENNReal.ofReal (T.k n m ^ 2 / 2) ≤ kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a))) :
    ∀ᶠ n in (𝔘 : Filter ℕ), kSq ((Ω' n)ᶜ.indicator (T.V n)) (m + 1) = 0 ∧
      ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
        ENNReal.ofReal (4 * (T.k n (m + 1) * u) ^ 2) ≤ kSq ((Ω' n)ᶜ.indicator (T.V n)) m := by
  have hnp : S.npole + (m + 1 - S.a) = m := by have := S.npole_eq; have := S.one_le_a; omega
  rw [hnp] at hcnt
  filter_upwards [hcnt, eventually_window_le hj S ham hmj hgap hnostrict] with n hn hw
  exact ⟨hn.1, fun u hu => le_trans (ENNReal.ofReal_le_ofReal (hw u hu).2) hn.2⟩

/-- **`screen` of the pre-final stage** from `screen_of_stage` at the momentum `k₊` (its conclusion
`hscr`), the slowest component depths `hdeepC` and the global count. -/
theorem posGap_screen_of (hj : 2 ≤ j) (S : GroupStage T) (ham : S.a ≤ m) (hmj : m < j)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m') {Ω' : ℕ → Set Plane}
    {X : ℕ → Fin (S.npole + (m + 1 - S.a)) → Plane} {s : ℕ → Fin (S.npole + (m + 1 - S.a)) → ℝ}
    {nc : ℕ} {sC : ℕ → Fin nc → ℝ}
    (hdeepC : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      c / T.γ n ≤ Real.log (sC n i / T.k n (m + 1)))
    (hcnt : ∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a) + 1) = 0 ∧
        ENNReal.ofReal (T.k n m ^ 2 / 2) ≤ kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a)))
    (hscr : ∃ c C : ℝ, 0 < c ∧ ∀ Win : ℕ → Set ℝ,
      (∀ n, ∀ u ∈ Win n, 0 < u) →
      (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n, ∀ i,
        |Real.log (u / T.k n (m + 1))| ≤ ε * Real.log (sC n i / T.k n (m + 1))) →
      (∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n,
        kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a) + 1) = 0 ∧
          (1 ≤ S.npole + (m + 1 - S.a) → ENNReal.ofReal (4 * u ^ 2) ≤
            kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a)))) →
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n,
        ScreenOut (resolventKernel ((Ω' n)ᶜ.indicator (T.V n)) u) u (Ω' n) (X n)
          (fun l => Real.log (s n l / u)) c C) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
      ScreenOut (resolventKernel ((Ω' n)ᶜ.indicator (T.V n)) (T.k n (m + 1) * u))
        (T.k n (m + 1) * u) (Ω' n) (X n)
        (fun l => Real.log (s n l / (T.k n (m + 1) * u))) c C := by
  have ha1 := S.one_le_a
  have hj1 : 1 ≤ j := by omega
  obtain ⟨cs, Cs, hcs, hW⟩ := hscr
  set Win : ℕ → Set ℝ := fun n =>
    (fun u => T.k n (m + 1) * u) '' {u | 0 < u ∧ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1))}
    with hWin
  have hkp : ∀ n, 0 < T.k n (m + 1) := fun n => stepK_pos T hj1 n (show 1 ≤ m + 1 by omega) hmj
  have hpos : ∀ n, ∀ u ∈ Win n, 0 < u := by
    rintro n _ ⟨u, ⟨hu0, -⟩, rfl⟩
    exact mul_pos (hkp n) hu0
  have huw : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n, ∀ i,
      |Real.log (u / T.k n (m + 1))| ≤ ε * Real.log (sC n i / T.k n (m + 1)) := by
    intro ε hε
    obtain ⟨cd, hcd, hdev⟩ := hdeepC
    have hflat := tendsto_gamma_log_flat_tail T hmj hnostrict
    have hhalf := tendsto_gamma_mul_rpow_neg_half T
    have h2 : Tendsto (fun n => T.γ n * Real.log 2) (𝔘 : Filter ℕ) (𝓝 0) := by
      simpa using T.γ_lim.mul_const (Real.log 2)
    have hsum := (h2.add hhalf).add (hflat.const_mul 2)
    rw [add_zero, mul_zero, add_zero] at hsum
    filter_upwards [hdev, hsum.eventually (gt_mem_nhds (mul_pos hε hcd))] with n hdn hsn
    rintro _ ⟨u, ⟨hu0, hu⟩, rfl⟩ i
    have hγ := T.γ_pos n
    have hkj := stepK_pos T hj1 n hj1 le_rfl
    have hjp : T.k n j ≤ T.k n (m + 1) := stepK_antitone T n (by omega) (by omega)
    have hh : 0 < T.k n j / T.k n (m + 1) := div_pos hkj (hkp n)
    have hh1 : T.k n j / T.k n (m + 1) ≤ 1 := (div_le_one (hkp n)).2 hjp
    obtain ⟨-, hlog⟩ := abs_log_le_of_mem_shallowWindow hγ hh hh1 hu
    rw [mul_div_cancel_left₀ _ (hkp n).ne']
    have e : Real.log (1 / (T.k n j / T.k n (m + 1))) = Real.log (T.k n (m + 1) / T.k n j) := by
      rw [one_div, inv_div]
    rw [e] at hlog
    have hb : T.γ n * (Real.log 2 + T.γ n ^ (-(1 / 2 : ℝ)) +
        2 * Real.log (T.k n (m + 1) / T.k n j)) ≤ ε * cd := by nlinarith
    have hd := hdn i
    have : Real.log 2 + T.γ n ^ (-(1 / 2 : ℝ)) + 2 * Real.log (T.k n (m + 1) / T.k n j) ≤
        ε * (cd / T.γ n) := by
      rw [mul_div_assoc', le_div_iff₀ hγ]; linarith
    calc |Real.log u| ≤ _ := hlog
      _ ≤ ε * (cd / T.γ n) := this
      _ ≤ ε * Real.log (sC n i / T.k n (m + 1)) := mul_le_mul_of_nonneg_left hd hε.le
  have hcW : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ Win n,
      kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a) + 1) = 0 ∧
        (1 ≤ S.npole + (m + 1 - S.a) → ENNReal.ofReal (4 * u ^ 2) ≤
          kSq ((Ω' n)ᶜ.indicator (T.V n)) (S.npole + (m + 1 - S.a))) := by
    filter_upwards [hcnt, eventually_window_le hj S ham hmj hgap hnostrict] with n hn hw
    rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
    exact ⟨hn.1, fun _ => le_trans (ENNReal.ofReal_le_ofReal (hw u hu).2) hn.2⟩
  refine ⟨cs, Cs, hcs, ?_⟩
  filter_upwards [hW Win hpos huw hcW, eventually_window_le hj S ham hmj hgap hnostrict]
    with n hn hw u hu
  exact hn _ ⟨u, ⟨(hw u hu).1, hu⟩, rfl⟩

/-- **`PreFinal.background` at the last positive gap** (`a = m + 1`, `Ω' = stepΩR …`). -/
theorem background (hj : 2 ≤ j) (S : GroupStage T) (ham : S.a ≤ m) (hm : m ≤ j) (hmj : m < j)
    (Sel : GroupSeeds T S j) (F : GroupFieldsR S j m hm Sel)
    (hnz : ∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m')
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n) :
    ∀ᶠ n in (𝔘 : Filter ℕ),
      kSq ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)) (m + 1) = 0 ∧
      ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
        ENNReal.ofReal (4 * (T.k n (m + 1) * u) ^ 2) ≤
          kSq ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n)) m :=
  by
  have hwin := window_of_no_zeroGap hj S.one_le_a le_rfl hnz
  obtain ⟨Pc, hPc, -⟩ := step_cellsR hj S ham hm hmj le_rfl Sel F hwin h G hP
  obtain ⟨Cc, hcomp⟩ := step_componentsR hj S ham hm hmj le_rfl Sel F hwin h G hP Pc hPc
  -- the conjuncts in order; the last one is the global count
  repeat obtain ⟨_, hcomp⟩ := hcomp
  exact posGap_background_of hj S ham hmj hgap hnostrict hcomp

/-- **`PreFinal.screen` at the last positive gap**: `screen_of_stage` with the cells of
`step_cellsR` and the components of `step_componentsR` (pending), at the momentum `k₊`, on the window
`k₊ · shallowWindow` (`posGap_screen_of`). -/
theorem screen (hj : 2 ≤ j) (S : GroupStage T) (ham : S.a ≤ m) (hm : m ≤ j) (hmj : m < j)
    (Sel : GroupSeeds T S j) (F : GroupFieldsR S j m hm Sel)
    (hnz : ∀ b, S.a ≤ b → b < j → ¬ T.ZeroGap b)
    (hgap : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.γ n * Real.log (T.k n m / T.k n (m + 1)))
    (hnostrict : ∀ m', m < m' → m' < j → ¬ T.StrictGap m')
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (T.k n j / T.k n (m + 1)),
      ScreenOut (resolventKernel
          ((stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
          (T.k n (m + 1) * u)) (T.k n (m + 1) * u)
        (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)
        (stepXR Sel hm n) (fun l => Real.log (stepSR Sel hm n l / (T.k n (m + 1) * u))) c C := by
  have hwin := window_of_no_zeroGap hj S.one_le_a le_rfl hnz
  obtain ⟨Pc, hPc, -⟩ := step_cellsR hj S ham hm hmj le_rfl Sel F hwin h G hP
  obtain ⟨Cc, hcomp⟩ := step_componentsR hj S ham hm hmj le_rfl Sel F hwin h G hP Pc hPc
  -- the conjuncts in order; the last one is the global count
  repeat obtain ⟨_, hcomp⟩ := hcomp
  have hbdd : ∀ n, ∃ M, ∀ᵐ x ∂(volume : Measure Plane), T.V n x ≤ M := fun n => by
    obtain ⟨c, C, hc, hC⟩ := optimizer_bounded_decay (T.γ_pos n) (by omega) (T.opt n)
    refine ⟨max C 0, hC.mono fun x hx => hx.trans ?_⟩
    rcases le_total 0 C with h0 | h0
    · exact (mul_le_of_le_one_right h0 (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg x))))).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le).trans (le_max_right _ _)
  have hS := screen_of_stage (P := Pc) (Cc := Cc)
    (hΩ := measurableSet_stepΩR Sel hm θ σ _) (hbdd := hbdd) (k := fun n => T.k n (m + 1))
    (hk := fun n => stepK_pos T (by omega) n (by omega) hmj)
  refine posGap_screen_of hj S ham hmj hgap hnostrict (sC := Cc.sC) ‹_› hcomp ?_
  apply hS <;> assumption

end PosGapFields

end LTFixedRank
