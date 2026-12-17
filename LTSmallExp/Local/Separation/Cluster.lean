import LTSmallExp.Local.Separation.Static
import LTSmallExp.Local.Separation.Cluster.Excess
import LTSmallExp.Local.Separation.Cluster.Numeric

/-!
# The cluster at two momenta (paper, lines 843–881)

Plan: `docs/blueprint/local-separation.md` §1, step 3. For a configuration (`Config`: a deficient
pair `i, j` and a site `c` near `j` surrounded by an empty annulus of ratio `𝔑` with inner radius
`r₀`), let `J` be the sites of the closed disk of radius `r₀` about `c`, `B_t = M_J(t/r₀)` and
`A₀ = A_J + (log r₀) 𝟙𝟙ᵀ`. Rescaling the disk to the unit disk, with `μ = Σ v_l δ_{y_l}`,
`q = μ̂(0)` and `N = ∫ |μ̂|² (1 + |ξ|²)^{-2}`:

1. (static) on `v - q e_i`: `A₀[v] ≥ .4𝔡 q² - C e^{-𝔡/4} N - e^{-20T'} ‖v‖²`;
2. `F_t = A₀[v] - q² log t - B_t[v] = (2π)⁻¹ ∫ t² (|μ̂|² - q²) / (|ξ|² (|ξ|² + t²)) dξ`;
3. `|F_ε| ≤ C ε² log T' N` and `F₁ ≥ c N - C q²` (`ε = T'^{-40}`);
4. hence `B_ε ≥ T'^{-60} B₁ - 2e^{-20T'}`, and `tr(B₁)₋ ≤ C T'^{20}` by (hlocal) (on `[1, 2]` the
   diagonals of `B_t` are positive and `B_t` decreases), so `tr(B_ε)₋ ≤ C T'^{-40}`.

`cluster` collects the outputs used later (`ClusterBounds`): `|J| ≤ C e^{2T'}`, the singleton
tests `σ_l + log r₀ ≥ .4𝔡 - C`, and `tr(B_ε)₋ ≤ C T'^{-40}`.

The proof is assembled from:
* `Cluster/Euler.lean`: Frullani's integral and the heat-kernel formula
  `log(c_B/(tρ)) - K₀(tρ) = ½ ∫₀^∞ u⁻¹ (1 - e^{-t²u}) (e^{-ρ²/(4u)} - 1) du`;
* `Cluster/Testing.lean`, `Cluster/Spectral.lean`, `Cluster/Heat.lean`: in place of the Fourier
  transform of `μ`, the heat form `G(u) = Σ v_l v_m e^{-|y_l - y_m|²/(4u)}` with
  `∫ e^{-u} G = N` (the Bessel form), `|G(u) - q²| ≤ C N/u` for `u ≥ 1`, and the bounds for
  `F_t = ½ ∫ u⁻¹ (1 - e^{-t²u}) (G(u) - q²) du`;
* `Cluster/Quadratic.lean`: `B_t[v] = A₀[v] - q² log t - F_t`, monotonicity in `t ≥ 1`, and the
  algebra of the lower bound `B_ε ⪰ θ B₁ - δ`;
* `Cluster/NegTrace.lean`: `tr(B)₋ ≤ θ tr(A)₋ + δ n` for `B ⪰ θ A - δ`;
* `Cluster/Config.lean`, `Cluster/Excess.lean`, `Cluster/Numeric.lean`: the geometry of a
  configuration, (static) on `v - q e_i`, `tr(B₁)₋ ≤ (2/log 2) P(I)`, and the bookkeeping in `T'`.
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

/-- **The cluster at two momenta** (lines 843–881). -/
theorem cluster : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C₀ C : ℝ, 0 < ν₀ ∧ 0 < C₀ ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ (i j c : Fin m) (r₀ : ℝ),
          Config g b C₀ Z x i j c r₀ → ClusterBounds g b C Z x i j c r₀ := by
  intro b csep hb hcsep
  obtain ⟨ν₁, hν₁, hst⟩ := static b csep hb hcsep
  obtain ⟨ν₂, hν₂, hpair⟩ := pair_static b csep hb hcsep
  obtain ⟨ν₃, Ch, hν₃, hCh, hloc⟩ := hlocal b csep hb hcsep
  obtain ⟨KH, hKH, hheat⟩ := Cluster.exists_heatData.{0}
  obtain ⟨KL, hKL, hlog⟩ := Cluster.exists_testing_log.{0}
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ := Cluster.diagConst with hC₁
  set CA := Cluster.staticConst with hCA
  set K₁ : ℝ := 2 / Real.log 2 * Ch * 1000 ^ 14 with hK₁
  set K₂ : ℝ := (2 / csep + 1) ^ 2 with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  set Kbig : ℝ := max (max 8 (|C₁| + 1)) (4 * (4 * KL + Real.exp 1 + 41 * KH)) with hKbig
  set Klog : ℝ := |CA| + 3 + (max 1 (4 * KH) + 1) / 2 + 1 with hKlog
  refine ⟨min ν₁ (min ν₂ ν₃), 2 * |C₁| + 2, K₁ + K₂ + |C₁| + 1, lt_min hν₁ (lt_min hν₂ hν₃),
    by positivity, by positivity, fun ν hν hνν₀ => ?_⟩
  have hsepT : Tendsto sepT (𝓝[>] 0) atTop := Scales.tendsto_T.atTop_div_const (by norm_num)
  filter_upwards [hst ν hν (hνν₀.trans (min_le_left _ _)),
    hpair ν hν (hνν₀.trans ((min_le_right _ _).trans (min_le_left _ _))),
    hloc ν hν (hνν₀.trans ((min_le_right _ _).trans (min_le_right _ _))),
    self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)) :
      ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ 1),
    hsepT.eventually_ge_atTop Kbig, (Real.tendsto_log_atTop.comp hsepT).eventually_ge_atTop Klog,
    ((Real.tendsto_exp_div_pow_atTop 40).comp hsepT).eventually_ge_atTop 1]
    with g hstg hpairg hlocg (hg : 0 < g) hg1 hbig hlogbig hexpbig
  intro n Cs lam ε Z m x hH i j c r₀ hcfg
  set X := sepT g with hXdef
  have hX8 : 8 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hbig)
  have hXC₁ : |C₁| + 1 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hbig)
  have hXK : 4 * (4 * KL + Real.exp 1 + 41 * KH) ≤ X := (le_max_right _ _).trans hbig
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : Klog ≤ Real.log X := hlogbig
  have hlogX1 : 1 ≤ Real.log X := by
    have := abs_nonneg CA
    have := le_max_left 1 (4 * KH)
    linarith
  have hXe : X ^ 40 ≤ Real.exp X := by
    have h : 1 ≤ Real.exp X / X ^ 40 := hexpbig
    rwa [le_div_iff₀ (by positivity), one_mul] at h
  have hT : Scales.T g = 1000 * X := by rw [hXdef, sepT]; ring
  have hTpos : 0 < Scales.T g := by rw [hT]; positivity
  have hsep := hH.cores.sep
  have hx : Function.Injective x := fun l k h => by
    by_contra hlk
    have := hsep l k hlk
    rw [h, dist_self] at this
    linarith
  have hd : 0 < dist (x i) (x j) := hcsep.trans_le (hsep i j hcfg.ne.symm)
  have hp : 0 < poleAt g b Z x i := hH.cores.pole_pos i
  have h𝔑 : 8 ≤ annRatio g := by
    have : X ≤ X ^ 80 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 80 := pow_le_pow_right₀ hX1 (by norm_num)
    unfold annRatio
    linarith
  set 𝔡 := deficit g b Z x i j with h𝔡def
  have h𝔡big : 2 * |C₁| + 2 < 𝔡 := by
    have h1 := hcfg.deficit_gt
    have h2 : 1 ≤ Real.log X ^ 2 := one_le_pow₀ hlogX1
    have h3 : 0 ≤ 2 * |C₁| + 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have h𝔡 : 0 ≤ 𝔡 := by have := abs_nonneg C₁; linarith
  have hG := Cluster.geom_of_config hcfg hd hp h𝔑 h𝔡
  have hclose := hcfg.close
  have hfar : 3 * dist (x i) (x j) ≤ Real.exp X := by
    have : Real.exp (8 * X / 10) ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
    linarith
  have hr₀ := hG.r₀_pos
  have hr₀le : r₀ ≤ Real.exp (8 * X / 10) := by
    have := hG.eight_mul_le
    have := Real.exp_pos (8 * X / 10)
    linarith
  have hlogr₀ : Real.log r₀ ≤ 8 * X / 10 := by
    have := Real.log_le_log hr₀ hr₀le
    rwa [Real.log_exp] at this
  have hst' : ∀ v : Fin m → ℝ, ∑ l, v l = 0 →
      (∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp X) →
      -(Real.exp (-(20 * X)) * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v) := by
    intro v hv hsupp
    have h := hstg n Cs lam ε Z m x hH i v hv hsupp
    have hT50 : Scales.T g / 50 = 20 * X := by rw [hT]; ring
    rwa [hT50] at h
  have hpair' := hpairg n Cs lam ε Z m x hH
  have hdiag : ∀ l ∈ sitesNear x (x c) r₀, 𝔡 / 2 - C₁ ≤ markAt g b Z x l + Real.log r₀ :=
    fun l hl => hG.diag_ge hx hX0.le hfar hpair' hl
  have hcard := Cluster.card_sitesNear_le hcsep hsep (x c) hr₀.le
    (hr₀le.trans (Real.exp_le_exp.2 (by linarith))) hX0.le
  refine ⟨?_, ?_, ?_⟩
  · have h : K₂ * Real.exp (2 * X) ≤ (K₁ + K₂ + |C₁| + 1) * Real.exp (2 * X) :=
      mul_le_mul_of_nonneg_right (by have := abs_nonneg C₁; linarith) (Real.exp_pos _).le
    exact hcard.trans h
  · intro l hl
    have h := hdiag l hl
    have := le_abs_self C₁
    linarith
  · set J := sitesNear x (x c) r₀ with hJ
    set I := sitesNear x (x c) (Real.exp (8 * Scales.T g / 10000)) with hI
    have hRI : r₀ ≤ Real.exp (8 * Scales.T g / 10000) := by
      have : 8 * Scales.T g / 10000 = 8 * X / 10 := by rw [hT]; ring
      rw [this]
      exact hr₀le
    have hN₁ : Real.log 2 / 2 * Trace.negTrace (clusterMat g b Z x J r₀ 1) ≤
        excessInt g b Z x I := by
      refine Cluster.negTrace_le_excessInt hx (x c) hTpos hr₀ hRI ?_ ?_ ?_ ?_
      · rw [hT]; linarith
      · intro z hz
        have hgT := Cluster.mul_T_le_one hg hg1
        rw [hT] at hgT
        have h1 : 0 ≤ g * (z + 8 * X / 10) := mul_nonneg hg.le (by linarith)
        have h2 : -(1 / 4 : ℝ) ≤ LTFixedRank.Exps.r g * z := by
          rw [show LTFixedRank.Exps.r g = 2 * g from rfl]
          nlinarith
        have := Real.add_one_le_exp (LTFixedRank.Exps.r g * z)
        linarith
      · intro l hl
        have h := hdiag l hl
        have := le_abs_self C₁
        rw [hT]
        linarith
      · intro l hl
        have h := hdiag l hl
        have := le_abs_self C₁
        have h2 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
          linarith
        linarith
    have hN₁' : Trace.negTrace (clusterMat g b Z x J r₀ 1) ≤
        2 / Real.log 2 * (Ch * Scales.T g / g) := by
      have h := hN₁.trans (hlocg n Cs lam ε Z m x hH c).1
      calc Trace.negTrace (clusterMat g b Z x J r₀ 1) =
            2 / Real.log 2 * (Real.log 2 / 2 * Trace.negTrace (clusterMat g b Z x J r₀ 1)) := by
            field_simp
        _ ≤ 2 / Real.log 2 * (Ch * Scales.T g / g) :=
            mul_le_mul_of_nonneg_left h (by positivity)
    set P : Plane := r₀⁻¹ • (x i - x c) with hP
    have hPnorm : ‖P‖ = dist (x i) (x c) / r₀ := by
      rw [hP, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀), dist_eq_norm,
        inv_mul_eq_div]
    have hP𝔑 : X ^ 80 / 2 ≤ ‖P‖ := by
      rw [hPnorm]
      exact hG.ratio
    have hP4 : 4 ≤ ‖P‖ := by
      have : 8 ≤ X ^ 80 := h𝔑
      linarith
    have hPinv : ‖P‖⁻¹ ^ 2 ≤ 4 * (X ^ 160)⁻¹ := by
      have h1 : ‖P‖⁻¹ ≤ (X ^ 80 / 2)⁻¹ := inv_anti₀ (by positivity) hP𝔑
      have h2 : ‖P‖⁻¹ ^ 2 ≤ ((X ^ 80 / 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) h1 2
      have h3 : ((X ^ 80 / 2)⁻¹) ^ 2 = 4 * (X ^ 160)⁻¹ := by
        rw [inv_div, div_pow, ← pow_mul]
        norm_num
        ring
      rw [h3] at h2
      exact h2
    have hc1 : |CA| + 3 + (max 1 (4 * KH) + 1) / 2 ≤ Real.log ((X ^ 40)⁻¹)⁻¹ := by
      rw [inv_inv, Real.log_pow]
      have h0 : 0 ≤ Real.log X := Real.log_nonneg hX1
      push_cast
      linarith
    have hc2 : KL * ‖P‖⁻¹ ^ 2 ≤ (X ^ 60)⁻¹ / 4 - ((X ^ 40)⁻¹) ^ 2 * Real.exp 1 / 2 -
        KH * ((X ^ 40)⁻¹) ^ 2 * (Real.log (((X ^ 40)⁻¹) ^ 2)⁻¹ + 1) / 2 :=
      (mul_le_mul_of_nonneg_left hPinv hKL.le).trans
        (Cluster.numeric_lower hKL.le hKH.le hX1 hXK)
    have hmain := Cluster.negTrace_eps_le (markAt g b Z x ∘ Subtype.val)
      (hx.comp Subtype.val_injective) (x c) P hr₀
      (fun v => hheat _ (Cluster.norm_rescale_le (c := x c) hr₀) v)
      (fun v => hlog _ (Cluster.norm_rescale_le (c := x c) hr₀) v P hP4)
      (fun v => hG.static_lower hx hfar hst' v)
      (θ := (X ^ 60)⁻¹) (ε := (X ^ 40)⁻¹) (δ := Real.exp (-(20 * X)))
      (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hX1)) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hX1)) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)) h𝔡 hc1 hc2
    rw [Fintype.card_coe] at hmain
    have hmain' : Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g)) ≤
        (X ^ 60)⁻¹ * Trace.negTrace (clusterMat g b Z x J r₀ 1) +
          Real.exp (-(20 * X)) * (J.card : ℝ) := by
      rw [Cluster.clusterMat_eq, Cluster.clusterMat_eq]
      exact hmain
    have hfin := Cluster.numeric_final hg hg1 (hXdef.trans rfl) hX1 hXe hCh.le hK₂0 hN₁' hcard
    calc Trace.negTrace (clusterMat g b Z x J r₀ (clusterEps g))
        ≤ (K₁ + K₂) * (X ^ 40)⁻¹ := hmain'.trans hfin
      _ ≤ (K₁ + K₂ + |C₁| + 1) * clusterEps g :=
          mul_le_mul_of_nonneg_right (by have := abs_nonneg C₁; linarith) (by positivity)

end LTSmallExp.Local
