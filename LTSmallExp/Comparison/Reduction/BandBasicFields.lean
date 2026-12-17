import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# The band data: scales, geometry and potentials (paper, lines 1201–1207, 1419, 1603–1606)

The basic fields of the band data `cfg.bandData g c₀ CZ β M κc n` hold for small `γ`, uniformly
in the configuration, the band and the constants of the construction.

* The scales: `d = γ^{.03}`, `T = γ^{-.058}`, `K = γ^{-.039}`, `α = √(1 + τ/10)`, and
  `T ≥ 10/d` once `γ^{.028} ≤ 1/10`.
* The geometry: active sites have `t_i ≤ 2κ` (`Config.t_le_two_mul_of_active`), so the
  separation (i) of Section 7, `K/t_j ≤ |x_i - x_j|` for `t_i ≤ t_j`, gives
  `K/2 ≤ κ|x_i - x_j|`, and (ii), `R = 0` on `B(x_i, K/t_i)`, gives `R = 0` on the band-unit
  disks `B(κx_i, K/2)`.
* The potentials: `R = 1_{(⋃ cores ∪ inner)ᶜ} W` with `0 ≤ W ≤ V`, `Z_κ` is a finite sum of
  multiples of indicators of the disks `V_j`, and `θ ≤ 1/2` by the bound on `W_R`
  (`Config.θ_le`, `eventually_theta_small`). Band scaling `κ^{-2} X(·/κ)` preserves all the
  properties used.
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Comparison

namespace Config

/-! ### Band scaling -/

section BandScale

variable {κ : ℝ} {X : Plane → ℝ}

theorem bandScale_nonneg (hX : ∀ y, 0 ≤ X y) (y : Plane) : 0 ≤ bandScale κ X y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg κ)) (hX _)

theorem measurable_bandScale (hX : Measurable X) : Measurable (bandScale κ X) :=
  measurable_const.mul (hX.comp (continuous_const_smul κ⁻¹).measurable)

theorem bddAbove_bandScale (hX : BddAbove (range X)) : BddAbove (range (bandScale κ X)) := by
  obtain ⟨M, hM⟩ := hX
  refine ⟨(κ ^ 2)⁻¹ * M, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) (inv_nonneg.2 (sq_nonneg κ))

theorem hasCompactSupport_bandScale (hκ : κ ≠ 0) (hX : HasCompactSupport X) :
    HasCompactSupport (bandScale κ X) := by
  refine HasCompactSupport.intro (hX.isCompact.image (continuous_const_smul κ)) fun y hy => ?_
  have hy' : κ⁻¹ • y ∉ tsupport X := fun h => hy ⟨κ⁻¹ • y, h, smul_inv_smul₀ hκ y⟩
  simp only [bandScale, image_eq_zero_of_notMem_tsupport hy', mul_zero]

end BandScale

/-! ### The band potential `Z_κ` -/

section Zsum

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

theorem measurable_Zsum (CZ : ℝ) (s : Finset ι) :
    Measurable fun y => ∑ j ∈ s, cfg.Zj g CZ j y :=
  Finset.measurable_sum s fun _ _ => measurable_const.indicator measurableSet_ball

theorem Zsum_nonneg {CZ : ℝ} (hCZ : 0 ≤ CZ) (s : Finset ι) (y : Plane) :
    0 ≤ ∑ j ∈ s, cfg.Zj g CZ j y :=
  Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j y

theorem bddAbove_Zsum (CZ : ℝ) (s : Finset ι) :
    BddAbove (range fun y => ∑ j ∈ s, cfg.Zj g CZ j y) := by
  have h : ∀ j, ∃ M, ∀ y, cfg.Zj g CZ j y ≤ M := fun j =>
    ⟨_, fun y => indicator_const_le_abs (cfg.Vd j) _ y⟩
  choose M hM using h
  exact ⟨∑ j ∈ s, M j, by rintro _ ⟨y, rfl⟩; exact Finset.sum_le_sum fun j _ => hM j y⟩

theorem hasCompactSupport_Zsum [Finite ι] (CZ : ℝ) (s : Finset ι) :
    HasCompactSupport fun y => ∑ j ∈ s, cfg.Zj g CZ j y := by
  refine HasCompactSupport.intro
    (isCompact_iUnion fun j => isCompact_closedBall (cfg.x j) (cfg.aper j / cfg.t j)) ?_
  intro y hy
  simp only [mem_iUnion, not_exists] at hy
  exact Finset.sum_eq_zero fun j _ =>
    Set.indicator_of_notMem (fun hj => hy j (ball_subset_closedBall hj)) _

end Zsum

/-! ### The basic fields -/

/-- **The basic fields of the band data** (lines 1201–1207, 1419, 1603–1606): for small `γ`,
uniformly in the configuration, `M`, the constants `κc` and the band `n`, the band data has the
scales `d = γ^{.03} ≤ 1`, `T = γ^{-.058} ≥ 10/d`, `K = γ^{-.039} ≥ 1`, `α ∈ [1, 2]`, active
centers `K/2`-separated in band units with `R = 0` on the disks `B(κx_i, K/2)`, and potentials
`R`, `Z_κ`, `θ` that are measurable, nonnegative and bounded, `R` and `Z_κ` compactly supported
and `θ ≤ 1/2`. The threshold depends only on `c` and `c₀`. -/
theorem eventually_bandData_basicFields : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ (M : ℝ) (κc : BandConsts) (n : ℤ), (cfg.bandData g c₀ CZ β M κc n).BasicFields := by
  intro c β ν c₀ CZ hc _ _ _ hc₀ hCZ
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ 1 / 10 :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 30 / 1000)).eventually
      (ge_mem_nhds (by norm_num))
  have hε : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(c * Scales.J g)) ≤ 1 / 10 := by
    have h := tendsto_rpow_mul_exp_neg_rpow 0 (a := 50 / 1000) (b := c) (by norm_num) hc
    refine (h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))).mono fun g hg => ?_
    rwa [Real.rpow_zero, one_mul] at hg
  have hT : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (28 / 1000 : ℝ) ≤ 1 / 10 :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 28 / 1000)).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hd, hε, hT, eventually_theta_small hc₀, Ioo_mem_nhdsGT one_pos] with
    g hd hε hT hθ hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb hh M κc n
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hdpos := Scales.d₀'_pos hg0
  have hK := Scales.K_pos hg0
  have hsm : 3 * Scales.d₀' g + Real.exp (-(c * Scales.J g)) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hk : bandMom g n * Real.exp (-Scales.d₀' g) ≤ bandMom g n :=
    mul_le_of_le_one_right hκ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hdpos.le))
  have htl : ∀ j ∈ cfg.active g (bandMom g n), cfg.t j ≤ 2 * bandMom g n := fun j hj =>
    cfg.t_le_two_mul_of_active hg0 hb hh hκ hk hsm hj
  have hτ : Scales.τ g ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_pos_of_pos hg0 _).le)
  have hRbdd : BddAbove (range (cfg.R g)) := by
    obtain ⟨MV, hMV⟩ := hb.V_bdd
    exact ⟨MV, by
      rintro _ ⟨y, rfl⟩
      exact (cfg.R_le_V g hb.V_nonneg y).trans (hMV ⟨y, rfl⟩)⟩
  have hRcs : HasCompactSupport (cfg.R g) :=
    hb.V_compact.mono fun y hy => Function.mem_support.2 fun hV =>
      (Function.mem_support.1 hy) (le_antisymm ((cfg.R_le_V g hb.V_nonneg y).trans hV.le)
        (cfg.R_nonneg g y))
  have hZcs : HasCompactSupport (bandScale (bandMom g n) fun y =>
      ∑ j ∈ Finset.univ.filter (fun j => g ^ 3 ≤ cfg.pl g j / bandMom g n), cfg.Zj g CZ j y) :=
    hasCompactSupport_bandScale hκ.ne' (cfg.hasCompactSupport_Zsum CZ _)
  set S := cfg.bandSites g c₀ CZ β n with hS
  have hact : ∀ k, (S.enum k).1 ∈ cfg.active g (bandMom g n) := fun k => (S.enum k).2
  refine
    { g_pos := hg0
      g_le := hg1.le
      d_pos := hdpos
      d_le := Real.rpow_le_one hg0.le hg1.le (by norm_num)
      T_ge := ?_
      K_ge := (Scales.one_lt_K hg0 hg1).le
      α_ge := ?_
      α_le := ?_
      sep := ?_
      R_zero := ?_
      R_meas := measurable_bandScale (cfg.measurable_R g hb)
      R_nonneg := bandScale_nonneg (cfg.R_nonneg g)
      R_bdd := bddAbove_bandScale hRbdd
      R_compact := hasCompactSupport_bandScale hκ.ne' hRcs
      Z_meas := measurable_bandScale (cfg.measurable_Zsum CZ _)
      Z_nonneg := bandScale_nonneg (cfg.Zsum_nonneg hCZ _)
      Z_bdd := bddAbove_bandScale (cfg.bddAbove_Zsum CZ _)
      Z_compact := hZcs
      θ_meas := (cfg.measurable_θ hb c₀).comp (continuous_const_smul _).measurable
      θ_nonneg := fun y => cfg.θ_nonneg c₀ _
      θ_le := fun y => (cfg.θ_le hg0 hg1.le hb hh _).trans hθ }
  · -- `10/d ≤ T`: `γ^{-.058} = γ^{-.03} γ^{-.028}` and `γ^{-.028} ≥ 10`
    show 10 / Scales.d₀' g ≤ Scales.T₀ g
    have h28 : 0 < g ^ (28 / 1000 : ℝ) := Real.rpow_pos_of_pos hg0 _
    have e : Scales.T₀ g * g ^ (28 / 1000 : ℝ) * Scales.d₀' g = 1 := by
      rw [Scales.T₀, Scales.d₀', ← Real.rpow_add hg0, ← Real.rpow_add hg0]
      norm_num
    rw [div_le_iff₀ hdpos]
    have hT0 : 0 ≤ Scales.T₀ g * Scales.d₀' g := (mul_pos (Scales.T₀_pos hg0) hdpos).le
    nlinarith
  · show 1 ≤ Real.sqrt (αsq g)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by unfold αsq; linarith [Scales.τ_pos g])
  · show Real.sqrt (αsq g) ≤ 2
    calc Real.sqrt (αsq g) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by unfold αsq; linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  · -- separation: `K/2 ≤ κ K/t_j ≤ κ|x_i - x_j|` for active `i, j` with `t_i ≤ t_j`
    have key : ∀ i j, j ∈ cfg.active g (bandMom g n) → i ≠ j → cfg.t i ≤ cfg.t j →
        Scales.K g / 2 ≤ dist (bandMom g n • cfg.x i) (bandMom g n • cfg.x j) := by
      intro i j hj hij hle
      rw [dist_smul₀, Real.norm_of_nonneg hκ.le]
      have h1 := hh.sep_center i j hij hle
      have htj := hb.t_pos j
      have h2 : Scales.K g / (2 * bandMom g n) ≤ Scales.K g / cfg.t j :=
        div_le_div_of_nonneg_left hK.le htj (htl j hj)
      calc Scales.K g / 2 = bandMom g n * (Scales.K g / (2 * bandMom g n)) := by
            field_simp
        _ ≤ bandMom g n * dist (cfg.x i) (cfg.x j) :=
            mul_le_mul_of_nonneg_left (h2.trans h1) hκ.le
    intro k l hkl
    show Scales.K g / 2 ≤ dist (bandMom g n • cfg.x (S.enum k).1)
      (bandMom g n • cfg.x (S.enum l).1)
    have hne : (S.enum k).1 ≠ (S.enum l).1 := fun h => hkl (S.enum.injective (Subtype.ext h))
    rcases le_total (cfg.t (S.enum k).1) (cfg.t (S.enum l).1) with h | h
    · exact key _ _ (hact l) hne h
    · rw [dist_comm]
      exact key _ _ (hact k) hne.symm h
  · -- `R = 0` on `B(κx_i, K/2)`: its preimage lies in `U_i = B(x_i, K/t_i)` as `t_i ≤ 2κ`
    intro k y hy
    show (bandMom g n ^ 2)⁻¹ * cfg.R g ((bandMom g n)⁻¹ • y) = 0
    have hy' : dist y (bandMom g n • cfg.x (S.enum k).1) < Scales.K g / 2 := hy
    have htk := hb.t_pos (S.enum k).1
    have hmem : (bandMom g n)⁻¹ • y ∈ cfg.U g (S.enum k).1 := by
      rw [U, mem_ball]
      have e : dist ((bandMom g n)⁻¹ • y) (cfg.x (S.enum k).1) =
          (bandMom g n)⁻¹ * dist y (bandMom g n • cfg.x (S.enum k).1) := by
        conv_lhs => rw [← inv_smul_smul₀ hκ.ne' (cfg.x (S.enum k).1)]
        rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
      rw [e]
      have h2 : Scales.K g / (2 * bandMom g n) ≤ Scales.K g / cfg.t (S.enum k).1 :=
        div_le_div_of_nonneg_left hK.le htk (htl _ (hact k))
      calc (bandMom g n)⁻¹ * dist y (bandMom g n • cfg.x (S.enum k).1)
          < (bandMom g n)⁻¹ * (Scales.K g / 2) :=
            mul_lt_mul_of_pos_left hy' (inv_pos.2 hκ)
        _ = Scales.K g / (2 * bandMom g n) := by field_simp
        _ ≤ _ := h2
    rw [hh.R_zero _ _ hmem, mul_zero]

end Config

end LTSmallExp.Comparison
