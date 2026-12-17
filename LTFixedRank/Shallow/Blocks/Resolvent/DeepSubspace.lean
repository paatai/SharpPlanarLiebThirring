import LTFixedRank.Shallow.Blocks.Resolvent.DirichletGap
import LTFixedRank.Optimizer.Existence.Dichotomy.IMS

/-!
# The deep states of a compact component on its Dirichlet disc

Paper, Section 5.4 (lower count): localizing the full-plane states of component `c` (energy below
`-s_C²/4`, `FinalComponents.count`) by an IMS cutoff equal to one on its disc and supported in
`B(X_C, 2A)` costs `O(1/A²) = o(s_C²)` (`s_C A → ∞`), so `H¹₀(B(X_C, 4A))` contains an
`N_c`-dimensional subspace on which `‖∇f‖² - ∫ W_C f² ≤ -(s_C²/8) ‖f‖²`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

/-- `energyH1 = energy` on test functions for a measurable `Lᵖ` potential. -/
theorem energyH1_ofTest_of_memLp {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV : MemLp V (ENNReal.ofReal (1 + γ))) (f : testFunctions) :
    energyH1 V (ofTest f) = energy V f := by
  have hFB := formBounded_of_memLp hγ hVm hV
  have e : ∫ x, V x * toL2 (ofTest f) x * toL2 (ofTest f) x =
      ∫ x, V x * (f : Plane → ℝ) x ^ 2 := by
    rw [toL2_ofTest]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_of_mem f.2 2)] with x hx
    rw [hx]; ring
  rw [energyH1, formV_apply hFB, norm_grad_ofTest_sq, e]
  rfl

/-- The IMS partition centred at `X`. -/
theorem isPartition_cutoff_at : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ R : ℝ, 0 < R → ∀ X : Plane,
    IsPartition (fun x => cutoffIn R (x - X)) (fun x => cutoffOut R (x - X)) (K₀ / R ^ 2) := by
  obtain ⟨K₀, hK₀, hP⟩ := isPartition_cutoff
  refine ⟨K₀, hK₀, fun R hR X => ?_⟩
  have h := hP R hR
  have hsub : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => x - X := contDiff_id.sub contDiff_const
  have hfd : ∀ {g : Plane → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ x,
      ‖fderiv ℝ (fun y => g (y - X)) x‖ = ‖fderiv ℝ g (x - X)‖ := by
    intro g hg x
    have hd : HasFDerivAt (fun y => g (y - X))
        ((fderiv ℝ g (x - X)).comp (ContinuousLinearMap.id ℝ Plane)) x :=
      ((hg.differentiable (by simp)) (x - X)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const X)
    rw [hd.fderiv, ContinuousLinearMap.comp_id]
  refine ⟨h.smooth_in.comp hsub, h.smooth_out.comp hsub, fun x => h.sum_sq (x - X), fun x => ?_⟩
  rw [hfd h.smooth_in x, hfd h.smooth_out x]
  exact h.grad_le (x - X)

namespace FinalComponents

variable {j : ℕ} {T : OptSeq j} {m : ℕ} {V' : ℕ → Plane → ℝ} {Ω : ℕ → Set Plane} {npole : ℕ}
  {X : ℕ → Fin npole → Plane} {s : ℕ → Fin npole → ℝ}
  (Cm : FinalComponents T m V' Ω npole X s)

theorem compPot_measurable_memLp (n : ℕ) (c : Fin Cm.nc) :
    Measurable (Cm.compPot n c) ∧ MemLp (Cm.compPot n c) (ENNReal.ofReal (1 + T.γ n)) ∧
      ∀ x, 0 ≤ Cm.compPot n c x := by
  have hsum : (Ω n)ᶜ.indicator (V' n) = ∑ l, Cm.cell n l := Cm.cells_sum n
  have hfun : (∑ l, Cm.cell n l) = fun x => ∑ l, Cm.cell n l x := by
    ext x; simp [Finset.sum_apply]
  have hm : Measurable ((Ω n)ᶜ.indicator (V' n)) := by
    rw [hsum, hfun]; exact Finset.measurable_sum _ fun l _ => Cm.cell_measurable n l
  have hp : MemLp ((Ω n)ᶜ.indicator (V' n)) (ENNReal.ofReal (1 + T.γ n)) := by
    rw [hsum]; exact memLp_finsetSum' _ fun l _ => Cm.cell_memLp n l
  have h0 : ∀ x, 0 ≤ (Ω n)ᶜ.indicator (V' n) x := by
    intro x; rw [hsum, Finset.sum_apply]
    exact Finset.sum_nonneg fun l _ => Cm.cell_nonneg n l x
  have hB : MeasurableSet (closedBall (Cm.centre n c) (Cm.A n c)) := measurableSet_closedBall
  exact ⟨hm.indicator hB, hp.indicator hB.nullMeasurableSet, fun x => Set.indicator_nonneg (fun y _ => h0 y) x⟩

set_option maxHeartbeats 800000 in
/-- The deep subspace of component `c` on its Dirichlet disc `B(X_C, 4A)`. -/
theorem eventually_deep_subspace (c : Fin Cm.nc) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∃ N : Submodule ℝ H1, N ≤ H10 (Cm.centre n c) (4 * Cm.A n c) ∧
      Module.finrank ℝ N = Cm.npc c ∧
      ∀ f ∈ N, ‖grad f‖ ^ 2 - formV (Cm.compPot n c) f f ≤
        -(Cm.sC n c ^ 2 / 8) * ‖toL2 f‖ ^ 2 := by
  obtain ⟨K₀, hK₀, hP⟩ := isPartition_cutoff_at
  -- `K₀/A² ≤ s_C²/16` eventually
  have hsA : ∀ᶠ n in (𝔘 : Filter ℕ), K₀ / Cm.A n c ^ 2 ≤ Cm.sC n c ^ 2 / 16 := by
    filter_upwards [(Cm.sA_large c).eventually_ge_atTop (Real.sqrt (16 * K₀))] with n hn
    have hA := Cm.A_pos n c
    have hs := Cm.sC_pos n c
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 16 * K₀ ≤ (Cm.sC n c * Cm.A n c) ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 16 * K₀ by positivity)
      have h0 := Real.sqrt_nonneg (16 * K₀)
      nlinarith
    nlinarith
  filter_upwards [(Cm.count c), hsA] with n hcount hsAn
  set N₀ := Cm.npc c
  set W := Cm.compPot n c
  set Xc := Cm.centre n c
  set A := Cm.A n c
  set sC := Cm.sC n c
  have hA := Cm.A_pos n c
  have hs := Cm.sC_pos n c
  obtain ⟨hWm, hWp, hW0⟩ := Cm.compPot_measurable_memLp n c
  have hγ := T.γ_pos n
  set χ : Plane → ℝ := fun x => cutoffIn A (x - Xc)
  set ζ : Plane → ℝ := fun x => cutoffOut A (x - Xc)
  have hPa := hP A hA Xc
  have hχm : ∀ f ∈ testFunctions, (fun x => χ x * f x) ∈ testFunctions :=
    fun f hf => mul_mem_testFunctions hPa.smooth_in hf
  -- a near-optimal `N₀`-dimensional space of test functions
  rcases Nat.eq_zero_or_pos N₀ with hN0 | hNpos
  · refine ⟨⊥, bot_le, by rw [finrank_bot, hN0], fun f hf => ?_⟩
    rw [Submodule.mem_bot] at hf
    subst hf
    simp
  have hk := hcount.1
  have hlt : ENNReal.ofReal (3 * sC ^ 2 / 16) < kSq W N₀ :=
    lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by nlinarith, by positivity⟩) hk
  obtain ⟨F, hF⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hFt, hF⟩ := lt_iSup_iff.1 hF
  obtain ⟨hFd, hF⟩ := lt_iSup_iff.1 hF
  have hFe : ∀ f ∈ F, f ≠ 0 → energy W f < -(3 * sC ^ 2 / 16) * massSq f := by
    intro f hf hf0
    have h := lt_of_lt_of_le hF (iInf₂_le f hf |>.trans (iInf_le _ hf0))
    have hm := massSq_pos (hFt hf) hf0
    have h' : 3 * sC ^ 2 / 16 < -(energy W f / massSq f) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h
    rw [neg_div', lt_div_iff₀ hm] at h'
    linarith
  -- the localized energy
  have hloc : ∀ f ∈ F, energy W (fun x => χ x * f x) ≤ -(sC ^ 2 / 8) * massSq f := by
    intro f hf
    have hft := hFt hf
    have hWsplit : ∀ x, W x = W x * χ x ^ 2 + 0 * ζ x ^ 2 := by
      intro x
      by_cases hx : x ∈ closedBall Xc A
      · have hz : ζ x = 0 := cutoffOut_of_norm_le hA (by rw [mem_closedBall, dist_eq_norm] at hx; exact hx)
        have h1 : χ x ^ 2 + ζ x ^ 2 = 1 := hPa.sum_sq x
        rw [hz] at h1
        have h2 : χ x ^ 2 = 1 := by linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
        rw [zero_mul, add_zero, h2, mul_one]
      · have : W x = 0 := Set.indicator_of_notMem hx _
        rw [this]; ring
    have hW₁ : LocallyIntegrable W := (hWp.locallyIntegrable (by simp; linarith))
    have hims := energy_ge_ims (W₂ := 0) hPa hW₁ (locallyIntegrable_zero) hWsplit hft
    have hE0 : 0 ≤ energy 0 (fun x => ζ x * f x) := by
      simp only [energy, Pi.zero_apply, zero_mul, integral_zero, sub_zero]
      exact integral_nonneg fun _ => sq_nonneg _
    by_cases hf0 : f = 0
    · subst hf0; simp [energy, massSq]
    have hfe := hFe f hf hf0
    have hm := massSq_nonneg f
    have : K₀ / A ^ 2 * massSq f ≤ sC ^ 2 / 16 * massSq f := mul_le_mul_of_nonneg_right hsAn hm
    nlinarith
  have hmass : ∀ f : Plane → ℝ, f ∈ testFunctions → massSq (fun x => χ x * f x) ≤ massSq f := by
    intro f hf
    have hχf := hχm f hf
    unfold massSq
    refine integral_mono (by
      have := (memLp_of_mem hχf 2).integrable_sq; simpa using this)
      (by have := (memLp_of_mem hf 2).integrable_sq; simpa using this) fun x => ?_
    have h1 := hPa.sum_sq x
    have : χ x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ζ x)]
    calc (χ x * f x) ^ 2 = χ x ^ 2 * f x ^ 2 := by ring
      _ ≤ 1 * f x ^ 2 := by gcongr
      _ = f x ^ 2 := one_mul _
  -- the linear map `f ↦ χ f` into `H¹`
  let L : F →ₗ[ℝ] H1 :=
    { toFun := fun f => ofTest ⟨fun x => χ x * (f : Plane → ℝ) x, hχm _ (hFt f.2)⟩
      map_add' := fun f g => by
        rw [← map_add]; congr 1; ext x
        simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun a f => by
        rw [← map_smul]; congr 1; ext x
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 : (⟨fun x => χ x * (f : Plane → ℝ) x, hχm _ (hFt f.2)⟩ : testFunctions) = 0 :=
      ofTest_injective (by rw [map_zero]; exact hf)
    have hfun : (fun x => χ x * (f : Plane → ℝ) x) = 0 := congrArg Subtype.val h0
    have hle := hloc f f.2
    rw [hfun] at hle
    have hE : energy W (0 : Plane → ℝ) = 0 := by simp [energy]
    rw [hE] at hle
    have hm := massSq_nonneg (f : Plane → ℝ)
    have hm0 : massSq (f : Plane → ℝ) = 0 := by
      have : 0 < sC ^ 2 / 8 := by positivity
      nlinarith
    by_contra hne
    have hne' : (f : Plane → ℝ) ≠ 0 := fun h => hne (Subtype.ext h)
    exact absurd hm0 (massSq_pos (hFt f.2) hne').ne'
  refine ⟨LinearMap.range L, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ofTest_mem_H10 ?_
    rw [mem_testIn]
    refine (tsupport_mul_subset_left).trans ?_
    have hsupp : Function.support χ ⊆ ball Xc (2 * A) := by
      intro x hx
      by_contra hxb
      rw [mem_ball, dist_eq_norm, not_lt] at hxb
      exact hx (cutoffIn_of_le_norm hA hxb)
    refine (closure_mono hsupp).trans ((closure_ball_subset_closedBall).trans ?_)
    exact closedBall_subset_ball (by linarith)
  · rw [LinearMap.finrank_range_of_inj hL, hFd]
  · rintro _ ⟨f, rfl⟩
    have hft := hFt f.2
    set φ : testFunctions := ⟨fun x => χ x * (f : Plane → ℝ) x, hχm _ hft⟩
    change ‖grad (ofTest φ)‖ ^ 2 - formV W (ofTest φ) (ofTest φ) ≤
      -(sC ^ 2 / 8) * ‖toL2 (ofTest φ)‖ ^ 2
    have he := energyH1_ofTest_of_memLp hγ hWm hWp φ
    rw [energyH1] at he
    rw [he, norm_toL2_ofTest_sq]
    have h1 := hloc f f.2
    have h2 := hmass _ hft
    have : 0 ≤ sC ^ 2 / 8 := by positivity
    nlinarith

end FinalComponents

end LTFixedRank
