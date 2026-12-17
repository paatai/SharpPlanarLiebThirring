import LTFixedRank.Final.PayErrors.FarCore
import LTFixedRank.Final.PayErrors.FarData

/-!
# The far-cell comparison `convert_far` and the physical roots

Paper, Section 7, l.962–981 (step 4 of the plan). With `A(t) = √Y_i R^{W+T_i}_{p e^t} √Y_i`,
`τ = log(q/p) ∈ [0, 1]`:

* `far_crossings`: `eig A(0) 1 = 1` and `1 ≤ eig (√Y_i R^{W+T_i+T'}_q √Y_i) 1`;
* `far_slope` and `eig_one_le_sub_mul_of_slope`: `eig A(τ) 1 ≤ 1 - c γ τ`;
* `norm_bsBg_add_sub_le` and `far_kernel_bound`: the block change from `W + T_i` to
  `W + T_i + T'` at `q` is at most `C² (∫ Y_i) K e^{-a/(2γ)} Σ_{k≠i} J(c_{ik} p D_{ik})`, with
  `∫ Y_i ≤ 8πγ`.

Hence `c γ τ ≤ C² 8π γ K e^{-a/(2γ)} Σ J`, which is `FarBound` (`convert_far`), and
`exists_payCells` follows from `exists_payCells_of_far`. The analytic data of the backgrounds
`W + T_i`, `W + T_i + T'` at `q` (gaps, kernel bounds `|Γ| ≤ C G_q` on `Ω²`, integrability,
the Hilbert–Schmidt finiteness of the core) are collected in `far_data`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

/-- The analytic data of the two backgrounds at the intermediate root. Route: `NoEigenAt` from
`background_gap_add` (the far additions are bounded by `e^{-b/γ}`, `rest_bounds`, and
`q ∈ [p, e p]` lies in the window); the kernel bounds from the screened bound
`0 ≤ Γ^W ≤ G_u` on `Ω²` (`ScreenOut`, `absorbed_screen_ae.2`) and two applications of
`resolventKernel_add_le`; integrability from `F.W₀_integrable`, `F.Z_integrable` and
`T_k, T' ≤ U - Σ Y_k` (`residual_ae`); the core bounds from `Y_i ≤ U ≤ V'` on a ball and
`ShallowCells.eventually_mass_le`. -/
theorem far_data (hq : 2 ≤ F.q) : ∃ Ck > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    MemLp (F.W n + A.Tk n i) (ENNReal.ofReal (1 + T.γ n)) ∧ Integrable (F.W n + A.Tk n i) ∧
    Integrable (A.farT n i) ∧
    NoEigenAt (F.W n + A.Tk n i) (A.midRoot n i) ∧
    NoEigenAt (F.W n + A.Tk n i + A.farT n i) (A.midRoot n i) ∧
    (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W n + A.Tk n i) (A.midRoot n i) p.1 p.2| ≤
        Ck * freeKernel (A.midRoot n i) (p.1 - p.2)) ∧
    (∀ᵐ p : Plane × Plane ∂(volume.prod volume), p.1 ∈ F.Ω n → p.2 ∈ F.Ω n →
      |resolventKernel (F.W n + A.Tk n i + A.farT n i) (A.midRoot n i) p.1 p.2| ≤
        Ck * freeKernel (A.midRoot n i) (p.1 - p.2)) ∧
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y *
      freeKernel (A.midRoot n i) (x - y) ^ 2) < ⊤ ∧
    ∫⁻ x, ENNReal.ofReal (C.Y n i x) ≤ ENNReal.ofReal (8 * Real.pi * T.γ n) :=
  A.far_data_proof hq

theorem farT_nonneg {n : ℕ} {i : Fin F.q} (hrest : ∀ x, 0 ≤ A.rest n i x) (x : Plane) :
    0 ≤ A.farT n i x :=
  Set.indicator_nonneg (fun x _ => hrest x) x

theorem farSet_subset (n : ℕ) (i : Fin F.q) : A.farSet n i ⊆ F.Ω n :=
  Set.iUnion₂_subset fun k _ => A.cell_subset n k

/-- Step 4: the far-cell comparison. -/
theorem convert_far (hq : 2 ≤ F.q) : A.FarBound := by
  obtain ⟨Ck, hCk, hdata⟩ := A.far_data hq
  obtain ⟨Kf, hKf, hkern⟩ := A.far_kernel_bound hq
  obtain ⟨c, hc, η, hη, hslope⟩ := A.far_slope hq
  obtain ⟨b, hb, hrest⟩ := A.rest_bounds hq
  obtain ⟨b', hb', hprops⟩ := A.root_props hq
  refine ⟨Ck ^ 2 * (8 * Real.pi) * Kf / c, by positivity, ?_⟩
  filter_upwards [hdata, hkern, hslope, A.far_crossings hq, hrest, hprops] with
    n hdata hkern hslope hcross hrest hprops i
  obtain ⟨hWp, hW1, hT1, hgap, hgapT, hK, hKT, hYY, hmass⟩ := hdata i
  obtain ⟨he0, he1, hpq, hqe⟩ := hcross i
  obtain ⟨A', hder, hcont, hsl⟩ := hslope i
  obtain ⟨-, -, hp0, -⟩ := hprops i
  have hγ := T.γ_pos n
  set p := A.root n i with hp_def
  set q := A.midRoot n i with hq_def
  set E := Real.exp (-(A.a / (2 * T.γ n)))
  set S := ∑ k ∈ Finset.univ.erase i, besselJ (A.cfac n p k * p * C.D n i k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  -- `τ = log(q/p) ∈ [0, 1]`
  set τ := Real.log (q / p)
  have hτ0 : 0 ≤ τ := Real.log_nonneg ((one_le_div hp0).2 hpq)
  have hτ1 : τ ≤ 1 := by
    rw [Real.log_le_iff_le_exp (div_pos hq0 hp0), div_le_iff₀ hp0]; linarith
  have hqτ : p * Real.exp τ = q := by
    rw [Real.exp_log (div_pos hq0 hp0)]; field_simp
  -- the slope bound along `[0, τ]`
  set Af : ℝ → L2 →L[ℝ] L2 := fun t => bsBg (F.W n + A.Tk n i) (C.Y n i) (p * Real.exp t)
  have hnt : Nontrivial L2 := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hE : IsEmpty {V : Submodule ℝ L2 // Module.finrank ℝ V = 1} := ⟨fun V => by
      have : Subsingleton V.1 := inferInstance
      have := V.2
      rw [Module.finrank_zero_of_subsingleton] at this
      exact zero_ne_one this⟩
    have : eig (bsBg (F.W n + A.Tk n i) (C.Y n i) p) 1 = 0 := by
      unfold eig; exact Real.iSup_of_isEmpty _
    rw [he0] at this; exact one_ne_zero this
  have hsub : Set.Icc (0 : ℝ) τ ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl hτ1
  have hdec := eig_one_le_sub_mul_of_slope Af A' (κ := c * T.γ n) hτ0 hη
    (fun t ht => (hder t (hsub ht)).mono hsub) (hcont.mono hsub)
    (fun t ht x hx h => hsl t (hsub ht) x hx h) τ ⟨hτ0, le_rfl⟩
  have hA0 : Af 0 = bsBg (F.W n + A.Tk n i) (C.Y n i) p := by
    simp only [Af, Real.exp_zero, mul_one]
  have hAτ : Af τ = bsBg (F.W n + A.Tk n i) (C.Y n i) q := by
    simp only [Af, hqτ]
  rw [hA0, he0, hAτ] at hdec
  -- the block change at `q`
  have hW'm : Measurable (F.W n + A.Tk n i) :=
    ((F.W₀_measurable n).add (F.Z_measurable n)).add (A.Tk_measurable n i)
  have hW'0 : ∀ x, 0 ≤ (F.W n + A.Tk n i) x := fun x =>
    add_nonneg (add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)) (A.Tk_nonneg n i x)
  have hT'm : Measurable (A.farT n i) := (A.rest_measurable n i).indicator (A.farSet_meas n i)
  have hT'0 : ∀ x, 0 ≤ A.farT n i x := A.farT_nonneg (fun x => (hrest i x).1)
  have hT'M : ∀ x, A.farT n i x ≤ Real.exp (-(b / T.γ n)) := fun x => by
    unfold farT
    by_cases hx : x ∈ A.farSet n i
    · rw [Set.indicator_of_mem hx]; exact (hrest i x).2
    · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
  have hT'Ω : ∀ x, x ∉ F.Ω n → A.farT n i x = 0 := fun x hx => by
    unfold farT; exact Set.indicator_of_notMem (fun h => hx (A.farSet_subset n i h)) _
  have hYΩ : ∀ x, x ∉ F.Ω n → C.Y n i x = 0 := fun x hx => by
    rw [C.Y_eq]
    exact Set.indicator_of_notMem
      (fun (h : x ∈ closedBall (C.x n i) (2 * C.rad n) ∩ F.Ω n) => hx h.2) _
  have hBC := norm_bsBg_add_sub_le hγ hWp hW1 hW'm hW'0 hT'm hT'0 hT1 hT'M
    (C.Y_measurable n i) (C.Y_nonneg n i) (F.Ω_meas n) hT'Ω hYΩ hq0 hgap hgapT hCk.le hK hKT hYY
  have hkq := hkern i q hpq
  have hchain : ENNReal.ofReal ‖bsBg (F.W n + A.Tk n i + A.farT n i) (C.Y n i) q -
      bsBg (F.W n + A.Tk n i) (C.Y n i) q‖ ≤
      ENNReal.ofReal (Ck ^ 2 * (8 * Real.pi * T.γ n) * (Kf * E * S)) := by
    refine hBC.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left (hkq.trans ?_) bot_le
    exact mul_le_mul_of_nonneg_right hmass bot_le
  have hnorm : ‖bsBg (F.W n + A.Tk n i + A.farT n i) (C.Y n i) q -
      bsBg (F.W n + A.Tk n i) (C.Y n i) q‖ ≤ Ck ^ 2 * (8 * Real.pi * T.γ n) * (Kf * E * S) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain
  have hlip := abs_eig_one_sub_le (bsBg (F.W n + A.Tk n i + A.farT n i) (C.Y n i) q)
    (bsBg (F.W n + A.Tk n i) (C.Y n i) q)
  have hfin : c * T.γ n * τ ≤ Ck ^ 2 * (8 * Real.pi * T.γ n) * (Kf * E * S) := by
    have := (le_abs_self _).trans hlip
    linarith
  -- divide by `c γ`
  have hcγ : 0 < c * T.γ n := by positivity
  have : τ ≤ Ck ^ 2 * (8 * Real.pi) * Kf / c * E * S := by
    rw [← mul_le_mul_iff_of_pos_left hcγ]
    calc c * T.γ n * τ ≤ Ck ^ 2 * (8 * Real.pi * T.γ n) * (Kf * E * S) := hfin
      _ = c * T.γ n * (Ck ^ 2 * (8 * Real.pi) * Kf / c * E * S) := by field_simp
  exact this

end TreeAccount

theorem exists_payCells (hj : 2 ≤ j) (hq : 2 ≤ F.q) (A : TreeAccount C) :
    Nonempty (PayCells A) :=
  exists_payCells_of_far hj hq A (A.convert_far hq)

end LTFixedRank
