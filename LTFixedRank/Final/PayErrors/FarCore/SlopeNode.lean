import LTFixedRank.Final.PayErrors.FarKernel
import LTFixedRank.Final.PayErrors.FarCore.Slope
import LTFixedRank.Shallow.BackgroundGap

/-!
# `far_slope` from the one-cell inputs

`TreeAccount.far_slope_of` derives the conclusion of `TreeAccount.far_slope` (with `c = 1/2`,
`η = 1/20`) from: the crossing `eig A(0) 1 = 1` at the root, `BaseHyp` on the window
`[log p, log p + 1]`, the diagonal-derivative estimate `‖-A'(t) - (μ_i/2π) P_{w_i}‖ ≤ ε γ`, the
neutral estimate `A(t) = a(t) P_{w_i} + o(1)`, unit charge vectors and `μ_i = (4π + o(1)) γ`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace FarSlope

/-- `u ‖R_u √Y‖ ≤ 1` from the diagonal estimate (`‖-A'‖ = 2 u² ‖R_u √Y‖²`). -/
theorem mul_norm_bOp_le {W Y : Plane → ℝ} {u m ε : ℝ} (hu : 0 < u) {w : L2} (hw : ‖w‖ = 1)
    (hm0 : 0 ≤ m) (hs : m + ε ≤ 1 / 4) (hd : ‖-slopeOp W Y u - m • projW w‖ ≤ ε) :
    u * ‖bOp W Y u‖ ≤ 1 := by
  have hP : ‖m • projW w‖ ≤ m := by
    rw [norm_smul, Real.norm_of_nonneg hm0]
    exact mul_le_of_le_one_right hm0 (norm_projW_le hw)
  have hS : ‖-slopeOp W Y u‖ = 2 * (u * ‖bOp W Y u‖) ^ 2 := by
    rw [norm_neg, slopeOp, norm_smul, ContinuousLinearMap.norm_adjoint_comp_self, norm_neg,
      Real.norm_of_nonneg (by positivity)]
    ring
  have h1 := norm_le_insert' (-slopeOp W Y u) (m • projW w)
  have h2 : (u * ‖bOp W Y u‖) ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 ≤ u * ‖bOp W Y u‖ := by positivity
  nlinarith

/-- `BaseHyp` at `t` with `Yi = Yk = Y` from the gap, the resolvent bound and `u ‖R_u √Y‖ ≤ K`. -/
theorem baseHyp_of {γ : ℝ} (hγ : 0 < γ) {W Y : Plane → ℝ} {t C₀ K M : ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYM : ∀ᵐ x ∂volume, Y x ≤ M) (hgap : NoEigenAt W (Real.exp t))
    (hres : Real.exp t ^ 2 * ‖resolvent W (Real.exp t)‖ ≤ C₀) (hC₀ : 0 < C₀)
    (hK : Real.exp t * ‖bOp W Y (Real.exp t)‖ ≤ K) :
    BaseHyp γ W Y Y t C₀ K := by
  have hkb := (kernelOp_resolventKernel hγ hW hW1 hWm hW0 (Real.exp_pos t) hgap).1
  have hsqY : ∀ᵐ x ∂volume, |Real.sqrt (Y x)| ≤ Real.sqrt M := by
    filter_upwards [hYM] with x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hx
  have hsqm : Measurable fun x => Real.sqrt (Y x) := hYm.sqrt
  have hrs : IsBoundedKernel volume
      fun x y => resolventKernel W (Real.exp t) x y * Real.sqrt (Y y) := by
    have h := hkb.mul_mul measurable_const hsqm
      (Eventually.of_forall fun _ => le_refl |(1 : ℝ)|) hsqY
    simpa only [one_mul] using h
  exact
    { memLp := hW
      integrable := hW1
      meas := hWm
      nonneg := hW0
      gap := hgap
      bi := hrs
      bk := hrs
      ba := hkb.mul_mul hsqm hsqm hsqY hsqY
      C₀_pos := hC₀
      res := hres
      ki := hK
      kk := hK }

end FarSlope

namespace TreeAccount

open FarSlope

variable (A : TreeAccount C)

theorem Tk_le_V' (n : ℕ) (i : Fin F.q) (x : Plane) : A.Tk n i x ≤ F.V' n x := by
  unfold Tk
  by_cases hx : x ∈ A.cell n i
  · rw [Set.indicator_of_mem hx]
    linarith [C.Y_nonneg n i x, F.U_le_V' n x]
  · rw [Set.indicator_of_notMem hx]; exact F.V'_nonneg n x

theorem Tk_memLp (n : ℕ) (i : Fin F.q) : MemLp (A.Tk n i) (ENNReal.ofReal (1 + T.γ n)) :=
  F.memLp_of_le_V' n (A.Tk_measurable n i) (A.Tk_nonneg n i) (A.Tk_le_V' n i)

omit A in
theorem W_measurable' (n : ℕ) : Measurable (F.W n) :=
  (F.W₀_measurable n).add (F.Z_measurable n)

omit A in
theorem W_nonneg' (n : ℕ) (x : Plane) : 0 ≤ F.W n x :=
  add_nonneg (F.W₀_nonneg n x) (F.Z_nonneg n x)

theorem W_Tk_memLp (n : ℕ) (i : Fin F.q) :
    MemLp (F.W n + A.Tk n i) (ENNReal.ofReal (1 + T.γ n)) :=
  (F.memLp_of_le_V' n (W_measurable' n) (W_nonneg' n) (F.W_le_V' n)).add (A.Tk_memLp n i)

theorem W_Tk_integrable (n : ℕ) (i : Fin F.q) : Integrable (F.W n + A.Tk n i) :=
  (F.dominated_V' n (W_measurable' n) (W_nonneg' n) (F.W_le_V' n)).1.add
    (F.dominated_V' n (A.Tk_measurable n i) (A.Tk_nonneg n i) (A.Tk_le_V' n i)).1

theorem W_Tk_measurable (n : ℕ) (i : Fin F.q) : Measurable (F.W n + A.Tk n i) :=
  (W_measurable' n).add (A.Tk_measurable n i)

theorem W_Tk_nonneg (n : ℕ) (i : Fin F.q) (x : Plane) : 0 ≤ (F.W n + A.Tk n i) x :=
  add_nonneg (W_nonneg' n x) (A.Tk_nonneg n i x)

omit A in
theorem Y_bdd (n : ℕ) (i : Fin F.q) : ∃ M : ℝ, ∀ᵐ x ∂volume, C.Y n i x ≤ M := by
  obtain ⟨M, -, hM⟩ := (F.dominated_V' n (C.Y_meas n i) (C.Y_nonneg n i)
    fun x => (C.Y_le_U n i x).trans (F.U_le_V' n x)).2.1
  exact ⟨M, hM⟩

/-- `[p_i, e p_i]` lies in the shallow window. -/
theorem window_mem (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    A.root n i * Real.exp t ∈ shallowWindow (T.γ n) (F.h n) := by
  obtain ⟨b, -, hroot⟩ := A.root_props hq
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 := T.γ_lim.eventually (Iio_mem_nhds one_pos)
  filter_upwards [hroot, sepRoot_mem C, hγ1] with n hr hs hγ1 i t ht
  obtain ⟨hwin, -, hp, hps, -⟩ := hr i
  have hγ := T.γ_pos n
  have hh := F.h_pos n
  have hh1 := F.h_le_one n
  have het1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1
  have hete : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht.2
  refine ⟨hwin.1.trans (le_mul_of_one_le_right hp.le het1), ?_⟩
  have hg : 1 ≤ T.γ n ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1.le (by norm_num)
  have he : Real.exp 1 ≤ Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := Real.exp_le_exp.2 hg
  have h2 : 2 ≤ 2 * (F.h n)⁻¹ := by
    have : 1 ≤ (F.h n)⁻¹ := one_le_inv₀ hh |>.2 hh1
    linarith
  have hp1 : A.root n i ≤ 1 := hps.trans (hs i).2
  calc A.root n i * Real.exp t ≤ 1 * Real.exp 1 :=
        mul_le_mul hp1 hete (Real.exp_pos t).le zero_le_one
    _ ≤ 2 * (F.h n)⁻¹ * Real.exp (T.γ n ^ (-(1 / 2 : ℝ))) := by
        rw [one_mul]
        nlinarith [Real.exp_pos 1]

/-- The gap and `u² ‖R_u^{W'}‖ ≤ 2` for `W' = W + T_i` on `[p_i, e p_i]`, by `background_gap_add`
applied to the truncation `min T_i e^{-a/γ}` (equal to `T_i` a.e., eventually). -/
theorem gap_W_Tk (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    NoEigenAt (F.W n + A.Tk n i) (A.root n i * Real.exp t) ∧
      (A.root n i * Real.exp t) ^ 2 * ‖resolvent (F.W n + A.Tk n i) (A.root n i * Real.exp t)‖
        ≤ 2 := by
  set Ta : Fin F.q → ℕ → Plane → ℝ := fun i n z => min (A.Tk n i z) (Real.exp (-(A.a / T.γ n)))
  have hadd : ∀ i, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      NoEigenAt (F.W n + Ta i n) u ∧ u ^ 2 * ‖resolvent (F.W n + Ta i n) u‖ ≤ 2 := fun i =>
    F.background_gap_add A.a_pos (Ta i)
      (fun n => (A.Tk_measurable n i).min measurable_const)
      (fun n z => le_min (A.Tk_nonneg n i z) (Real.exp_pos _).le)
      (fun n => F.memLp_of_le_V' n ((A.Tk_measurable n i).min measurable_const)
        (fun z => le_min (A.Tk_nonneg n i z) (Real.exp_pos _).le)
        fun z => (min_le_left _ _).trans (A.Tk_le_V' n i z))
      (fun n => Eventually.of_forall fun z => min_le_right _ _)
  filter_upwards [Filter.eventually_all.2 hadd, A.Tk_le hq, A.window_mem hq] with n hadd hT hwin i
    t ht
  have hγ := T.γ_pos n
  have hae : F.W n + A.Tk n i =ᵐ[volume] F.W n + Ta i n := by
    filter_upwards [hT] with z hz
    have hv := A.v_pos n i
    have h1 : Real.exp (-(A.a * A.v n i / T.γ n) * ‖z - C.x n i‖) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ A.a * A.v n i / T.γ n := by have := A.a_pos; positivity
      nlinarith [norm_nonneg (z - C.x n i)]
    have h2 : A.Tk n i z ≤ Real.exp (-(A.a / T.γ n)) :=
      (hz i).trans (mul_le_of_le_one_right (Real.exp_pos _).le h1)
    simp only [Pi.add_apply, Ta, min_eq_left h2]
  rw [noEigenAt_congr_ae hae, resolvent_congr_ae hae]
  exact hadd i _ (hwin i t ht)

theorem far_slope_of (hq : 2 ≤ F.q) (w : ℕ → Fin F.q → L2) (μ : ℕ → Fin F.q → ℝ)
    (hw : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ‖w n i‖ = 1)
    (hmass : ∀ i, IsO1 fun n => μ n i / (4 * Real.pi * T.γ n) - 1)
    (hcross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i)) 1 = 1)
    (hdiag : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-slopeOp (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t) -
        (μ n i / (2 * Real.pi)) • projW (w n i)‖ ≤ ε * T.γ n)
    (hneut : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ,
      ‖bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t) - a • projW (w n i)‖ ≤ ε) :
    ∃ c > 0, ∃ η > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    ∃ A' : ℝ → L2 →L[ℝ] L2,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t => bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) (A' t)
        (Set.Icc 0 1) t) ∧
      ContinuousOn A' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : L2, x ≠ 0 →
        eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) 1 - η ≤
          rayleigh (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) x →
        c * T.γ n ≤ -rayleigh (A' t) x := by
  have hmass' : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      |μ n i / (4 * Real.pi * T.γ n) - 1| < 1 / 4 :=
    Filter.eventually_all.2 fun i => (isO1_iff.1 (hmass i)) (1 / 4) (by norm_num)
  have hγ12 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n < 1 / 16 :=
    T.γ_lim.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨b, -, hroot⟩ := A.root_props hq
  refine ⟨1 / 2, by norm_num, 1 / 20, by norm_num, ?_⟩
  filter_upwards [hw, hmass', hroot, hcross, A.gap_W_Tk hq, hdiag (1 / 4) (by norm_num),
    hneut (1 / 20) (by norm_num), hγ12] with n hw hm hr hc hg hd hne hγ i
  have hγ0 := T.γ_pos n
  have hp : 0 < A.root n i := (hr i).2.2.1
  set m := μ n i / (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmγ : m = 2 * T.γ n * (μ n i / (4 * Real.pi * T.γ n)) := by
    simp only [m]; field_simp; ring
  have hq' := hm i
  rw [abs_lt] at hq'
  have hm0 : 0 ≤ m := by rw [hmγ]; nlinarith
  have hmlo : 3 / 2 * T.γ n ≤ m := by rw [hmγ]; nlinarith
  have hmhi : m ≤ 5 / 2 * T.γ n := by rw [hmγ]; nlinarith
  have hsmall : m + 1 / 4 * T.γ n ≤ 1 / 4 := by nlinarith
  obtain ⟨M, hM⟩ := Y_bdd (C := C) n i
  have hexp : ∀ t, Real.exp (Real.log (A.root n i) + t) = A.root n i * Real.exp t := fun t => by
    rw [Real.exp_add, Real.exp_log hp]
  have hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, BaseHyp (T.γ n) (F.W n + A.Tk n i) (C.Y n i) (C.Y n i)
      (Real.log (A.root n i) + t) 2 1 := by
    intro t ht
    obtain ⟨hne, hres⟩ := hg i t ht
    rw [← hexp] at hne hres
    refine baseHyp_of hγ0 (A.W_Tk_memLp n i) (A.W_Tk_integrable n i) (A.W_Tk_measurable n i)
      (A.W_Tk_nonneg n i) (C.Y_meas n i) (C.Y_nonneg n i) hM hne hres two_pos ?_
    rw [hexp]
    exact mul_norm_bOp_le (by positivity) (hw i) hm0 hsmall (hd i t ht)
  obtain ⟨hderiv, hcont, hslope⟩ := slope_of (η := 1 / 20) hγ0 hp (hw i) hm0 hsmall (by norm_num)
    (by norm_num) hbase (hc i) (hd i) (hne i)
  refine ⟨_, hderiv, hcont, fun t ht x hx hnear => ?_⟩
  have := hslope t ht x hx hnear
  linarith

end TreeAccount

end LTFixedRank
