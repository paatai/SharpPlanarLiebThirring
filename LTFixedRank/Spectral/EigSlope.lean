import LTFixedRank.Spectral.CompactMinMax

/-!
# Slope bound for the top max–min value of a `C¹` family

`eig T 1` is the supremum of the Rayleigh quotient (`rayleigh_le_eig_one_of_ne`,
`exists_lt_rayleigh`), and is `1`-Lipschitz in operator norm (`abs_eig_one_sub_le`).

`eig_one_le_sub_mul_of_slope`: if on `[0, τ]` every vector `η`-close to the top value of `A t`
has `⟪-A' t x, x⟫ ≥ κ ‖x‖²`, then `eig (A t) 1 ≤ eig (A 0) 1 - κ t`. No compactness or
self-adjointness is needed. Proof: for `z > t` close to `t`, an `h²`-almost maximizer `x` of
`A z` (`h = z - t`) stays `η`-near-top on `[t, z]` by continuity, and the mean value theorem for
`r ↦ rayleigh (A r) x` gives `eig (A z) 1 ≤ eig (A t) 1 - κ h + h²`; conclude with
`image_le_of_liminf_slope_right_lt_deriv_boundary'`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace LTFixedRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma rayleigh_smul_eq (T : H →L[ℝ] H) {c : ℝ} (hc : c ≠ 0) (x : H) :
    rayleigh T (c • x) = rayleigh T x := by
  unfold rayleigh
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp

theorem rayleigh_le_eig_one_of_ne (T : H →L[ℝ] H) {x : H} (hx : x ≠ 0) : rayleigh T x ≤ eig T 1 := by
  have hV : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := finrank_span_singleton hx
  refine le_trans ?_ (minRayleigh_le_eig T hV)
  refine le_minRayleigh ⟨x, Submodule.mem_span_singleton_self x, hx⟩ fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy0
  rw [rayleigh_smul_eq T hc]

theorem exists_lt_rayleigh [Nontrivial H] (T : H →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, x ≠ 0 ∧ eig T 1 - ε < rayleigh T x := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = 1} :=
    ⟨⟨Submodule.span ℝ {x₀}, finrank_span_singleton hx₀⟩⟩
  obtain ⟨⟨V, hV⟩, hVlt⟩ := exists_lt_of_lt_ciSup (f := fun V : {V : Submodule ℝ H //
    Module.finrank ℝ V = 1} => minRayleigh T V) (b := eig T 1 - ε) (by unfold eig; linarith)
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_finrank hV le_rfl
  exact ⟨v, hv0, hVlt.trans_le (minRayleigh_le hv hv0)⟩

lemma rayleigh_sub_eq (B B' : H →L[ℝ] H) (x : H) :
    rayleigh B x - rayleigh B' x = rayleigh (B - B') x := by
  unfold rayleigh
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, sub_div]

lemma abs_rayleigh_sub_le (B B' : H →L[ℝ] H) (x : H) :
    |rayleigh B x - rayleigh B' x| ≤ ‖B - B'‖ := by
  rw [rayleigh_sub_eq, abs_le]
  exact ⟨neg_norm_le_rayleigh _ _, rayleigh_le_norm _ _⟩

lemma abs_eig_one_sub_le (B B' : H →L[ℝ] H) : |eig B 1 - eig B' 1| ≤ ‖B - B'‖ := by
  have := abs_eig_add_sub_le B' (B - B') 1
  rwa [add_sub_cancel] at this

lemma lipschitzWith_eig_one : LipschitzWith 1 fun B : H →L[ℝ] H => eig B 1 :=
  LipschitzWith.of_dist_le_mul fun B B' => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact abs_eig_one_sub_le B B'

/-- Slope bound for the top max–min value of a C¹ family. If on `[0, τ]` every vector that is
`η`-close to the top value of `A t` has `⟪-A' t x, x⟫ ≥ κ ‖x‖²`, then
`eig (A t) 1 ≤ eig (A 0) 1 - κ t`. -/
theorem eig_one_le_sub_mul_of_slope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] (A A' : ℝ → H →L[ℝ] H) {τ κ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η)
    (hderiv : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt A (A' t) (Set.Icc 0 τ) t)
    (hcont : ContinuousOn A' (Set.Icc 0 τ))
    (hslope : ∀ t ∈ Set.Icc 0 τ, ∀ x : H, x ≠ 0 →
      eig (A t) 1 - η ≤ rayleigh (A t) x → κ ≤ -rayleigh (A' t) x) :
    ∀ t ∈ Set.Icc 0 τ, eig (A t) 1 ≤ eig (A 0) 1 - κ * t := by
  set lam : ℝ → ℝ := fun t => eig (A t) 1
  have hAc : ContinuousOn A (Icc 0 τ) := fun t ht => (hderiv t ht).continuousWithinAt
  have hlc : ContinuousOn lam (Icc 0 τ) := lipschitzWith_eig_one.continuous.comp_continuousOn hAc
  -- the local slope bound
  have hloc : ∀ t ∈ Ico 0 τ, ∀ r, -κ < r → ∃ᶠ z in 𝓝[>] t, slope lam t z < r := by
    intro t ht r hr
    have htI : t ∈ Icc 0 τ := Ico_subset_Icc_self ht
    obtain ⟨ρ, hρ, hcA⟩ := Metric.continuousWithinAt_iff.1 (hAc t htI) (η / 8) (by positivity)
    set δ := r + κ
    have hδ : 0 < δ := by simp only [δ]; linarith
    set b := min (min (t + ρ) τ) (min (t + δ) (t + min 1 (η / 4)))
    have htb : t < b := by
      simp only [b, lt_min_iff]
      refine ⟨⟨by linarith, ht.2⟩, by linarith, by
        have : 0 < min 1 (η / 4) := lt_min one_pos (by positivity)
        linarith⟩
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT htb] with z hz
    obtain ⟨hz1, hz2⟩ := hz
    have hzb := hz2
    simp only [b, lt_min_iff] at hz2
    obtain ⟨⟨hzρ, hzτ⟩, hzδ, hzη⟩ := hz2
    set h := z - t
    have hh : 0 < h := by simp only [h]; linarith
    have hh1 : h < min 1 (η / 4) := by simp only [h]; linarith
    have hh2 : h ^ 2 ≤ η / 4 := by
      have h1 : h < 1 := hh1.trans_le (min_le_left _ _)
      have h2 : h ≤ η / 4 := hh1.le.trans (min_le_right _ _)
      nlinarith
    have hzI : z ∈ Icc 0 τ := ⟨by linarith [ht.1], hzτ.le⟩
    obtain ⟨x, hx0, hx⟩ := exists_lt_rayleigh (A z) (pow_pos hh 2)
    -- the Rayleigh quotient along `[t, z]`
    set φ : ℝ → ℝ := fun s => rayleigh (A s) x
    set L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)
    have hL : ∀ B : H →L[ℝ] H, L B = ⟪B x, x⟫ := fun B => by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply, real_inner_comm]
    have hφeq : φ = fun s => L (A s) / ‖x‖ ^ 2 := by
      funext s; simp only [φ, rayleigh, hL]
    have hsub : Icc t z ⊆ Icc 0 τ := Icc_subset_Icc ht.1 hzτ.le
    have hφc : ContinuousOn φ (Icc t z) := by
      rw [hφeq]
      exact ((L.continuous.comp_continuousOn (hAc.mono hsub))).div_const _
    have hφd : ∀ s ∈ Ioo t z, HasDerivAt φ (rayleigh (A' s) x) s := by
      intro s hs
      have hs0 : 0 < s := lt_of_le_of_lt ht.1 hs.1
      have hsτ : s < τ := hs.2.trans_le hzτ.le
      have hA : HasDerivAt A (A' s) s :=
        (hderiv s ⟨hs0.le, hsτ.le⟩).hasDerivAt (Icc_mem_nhds hs0 hsτ)
      have := (L.hasFDerivAt.comp_hasDerivAt s hA).div_const (‖x‖ ^ 2)
      have e : rayleigh (A' s) x = L (A' s) / ‖x‖ ^ 2 := by simp only [rayleigh, hL]
      rw [hφeq, e]
      exact this
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (fun s => rayleigh (A' s) x) hz1 hφc hφd
    have hξI : ξ ∈ Icc 0 τ := hsub (Ioo_subset_Icc_self hξ)
    -- `x` is `η`-near-top at `ξ`
    have hdξ : ‖A ξ - A z‖ < η / 4 := by
      have h1 : dist (A ξ) (A t) < η / 8 := hcA hξI (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2])
      have h2 : dist (A z) (A t) < η / 8 := hcA hzI (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [dist_eq_norm] at h1 h2
      calc ‖A ξ - A z‖ = ‖(A ξ - A t) - (A z - A t)‖ := by congr 1; abel
        _ ≤ ‖A ξ - A t‖ + ‖A z - A t‖ := norm_sub_le _ _
        _ < η / 8 + η / 8 := add_lt_add h1 h2
        _ = η / 4 := by ring
    have hr1 := abs_rayleigh_sub_le (A ξ) (A z) x
    have he1 := abs_eig_one_sub_le (A ξ) (A z)
    have hnear : eig (A ξ) 1 - η ≤ rayleigh (A ξ) x := by
      rw [abs_le] at hr1 he1
      linarith [hr1.1, he1.2]
    have hκ := hslope ξ hξI x hx0 hnear
    -- the mean value bound
    have hφzt : φ z - φ t ≤ -κ * h := by
      have : rayleigh (A' ξ) x = (φ z - φ t) / h := hξeq
      have h' : (φ z - φ t) / h ≤ -κ := by rw [← this]; linarith
      rw [div_le_iff₀ hh] at h'
      linarith
    have hφt : φ t ≤ lam t := rayleigh_le_eig_one_of_ne (A t) hx0
    have hlz : lam z < φ z + h ^ 2 := by simp only [lam, φ]; linarith
    rw [slope_def_field, div_lt_iff₀ (by simpa [h] using hh)]
    have : lam z - lam t < -κ * h + h ^ 2 := by linarith
    calc lam z - lam t < -κ * h + h ^ 2 := this
      _ = (-κ + h) * (z - t) := by simp only [h]; ring
      _ ≤ r * (z - t) := by
          gcongr
          simp only [δ] at hzδ
          linarith
  -- comparison with `lam 0 + (-κ + ε) t + ε`
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := ε / (t + 1)
  have hε' : 0 < ε' := by have := ht.1; positivity
  have hcmp := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := lam)
    (f' := fun _ => -κ) hlc hloc (B := fun s => lam 0 + (-κ + ε') * s + ε')
    (B' := fun _ => -κ + ε') (by simp only [mul_zero, add_zero]; linarith)
    (by fun_prop) (fun s _ => by
      have := ((hasDerivAt_id s).const_mul (-κ + ε')).const_add (lam 0) |>.add_const ε'
      simpa using this.hasDerivWithinAt)
    (fun _ _ _ => by linarith) ht
  have : ε' * t + ε' = ε := by
    have ht1 : t + 1 ≠ 0 := by have := ht.1; positivity
    simp only [ε']; field_simp
  simp only [lam] at hcmp ⊢
  nlinarith

end LTFixedRank
