import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# The band data of a compact configuration: scales, geometry and potentials (line 1712)

The basic fields of `cc.bandData g M κc n` hold for small `γ`, uniformly in the compact
configuration, `M`, the constants `κc` and the band.

* The scales are those of the configurations: `d = γ^{.03}`, `T = γ^{-.058} ≥ 10/d`,
  `K = γ^{-.039}`; here `α = 1`.
* The potentials vanish: no residual, `Z_κ = 0`, `θ = 0`, so `R = 0` near the centers trivially.
* The separation of the active centers comes from the packing (pack): it holds on the closed
  supports, which contain the centers, so `A/2 ≤ max(t_i, t_j)|x_i − x_j|`; active sites have
  `t_i ≤ e^{2d}κ ≤ 2κ`, hence `κ|x_i − x_j| ≥ A/4 ≥ K/2` once `γ^{.012} ≤ 1/2`.
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace LTSmallExp.Comparison

/-! ### No bad squares without residual and smeared potential -/

theorem sqLpNorm_zero {q : ℝ} (hq : q ≠ 0) (n : Fin 2 → ℤ) : sqLpNorm q 0 n = 0 := by
  simp only [sqLpNorm, Pi.zero_apply, abs_zero, Real.zero_rpow hq, integral_zero]
  exact Real.zero_rpow (one_div_ne_zero hq)

/-- Exterior data with `R = Z_κ = 0` have no bad squares. -/
theorem ExtData.bad_eq_empty_of_zero {ι : Type*} (E : ExtData ι) (hg : 0 < E.g) (hR : E.R = 0)
    (hZ : E.Z = 0) : E.bad = ∅ := by
  have hq : 1 + E.g / 2 ≠ 0 := by positivity
  have hg20 : 0 < E.g ^ 20 := by positivity
  refine Set.eq_empty_of_forall_notMem fun n hn => ?_
  rcases hn with h | h
  · rw [hR, sqLpNorm_zero hq] at h
    linarith
  · rw [hZ, sqLpNorm_zero hq] at h
    linarith

theorem ExtData.farBad_eq_empty_of_zero {ι : Type*} (E : ExtData ι) (hg : 0 < E.g)
    (hR : E.R = 0) (hZ : E.Z = 0) : E.farBad = ∅ :=
  Set.eq_empty_of_forall_notMem fun n hn => by
    have h := hn.1
    rw [E.bad_eq_empty_of_zero hg hR hZ] at h
    exact h

/-- A closed relation that holds on `s × t` holds on `closure s × closure t`. -/
theorem forall_closure_of_isClosed {X : Type*} [TopologicalSpace X] {s t : Set X}
    {P : X → X → Prop} (hP : IsClosed {p : X × X | P p.1 p.2})
    (h : ∀ y ∈ s, ∀ y' ∈ t, P y y') : ∀ y ∈ closure s, ∀ y' ∈ closure t, P y y' := by
  intro y hy y' hy'
  have hsub : s ×ˢ t ⊆ {p : X × X | P p.1 p.2} := fun p hp => h p.1 hp.1 p.2 hp.2
  have h2 := closure_minimal hsub hP
  rw [closure_prod_eq] at h2
  exact h2 (Set.mk_mem_prod hy hy')

namespace CompactConfig

variable {ι : Type*} [Fintype ι] {cc : CompactConfig ι} {g β ν : ℝ}

/-- **(pack) on the closed supports**: the packing of the actual supports passes to their
closures. -/
theorem Hyp.pack_tsupport (h : cc.Hyp g β ν) {i j : ι} (hij : i ≠ j) {y y' : Plane}
    (hy : y ∈ tsupport (cc.C i)) (hy' : y' ∈ tsupport (cc.C j)) :
    Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y' ∧
      (2 * Scales.J g / g ≤ |Real.log (cc.t i / cc.t j)| →
        Scales.A g / 2 ≤ min (cc.t i) (cc.t j) * dist y y') := by
  have hcl : ∀ m : ℝ, IsClosed {p : Plane × Plane | Scales.A g / 2 ≤ m * dist p.1 p.2} :=
    fun m => isClosed_le continuous_const (continuous_const.mul continuous_dist)
  refine ⟨forall_closure_of_isClosed (P := fun y y' =>
      Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y') (hcl _)
      (fun y hy y' hy' => (h.pack i j hij y y' hy hy').1) y hy y' hy', fun hJ => ?_⟩
  exact forall_closure_of_isClosed (P := fun y y' =>
      Scales.A g / 2 ≤ min (cc.t i) (cc.t j) * dist y y') (hcl _)
      (fun y hy y' hy' => (h.pack i j hij y y' hy hy').2 hJ) y hy y' hy'

/-- **(pack) at the centers**: `A/2 ≤ max(t_i, t_j)|x_i − x_j|`. -/
theorem Hyp.pack_center (h : cc.Hyp g β ν) {i j : ι} (hij : i ≠ j) :
    Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) :=
  (h.pack_tsupport hij (h.center_mem i) (h.center_mem j)).1

/-- Active sites of the band `κ` have `t_i ≤ 2κ` once `2d ≤ log 2`. -/
theorem t_le_two_mul_of_active {κ : ℝ} (hκ : 0 < κ)
    (hd : 2 * Scales.d₀' g ≤ Real.log 2)
    {i : ι} (ht : 0 < cc.t i) (hi : i ∈ cc.active g κ) : cc.t i ≤ 2 * κ := by
  classical
  have hi' : |Real.log (cc.t i / κ)| ≤ 2 * Scales.d₀' g := by
    simpa [CompactConfig.active] using hi
  have h1 : Real.log (cc.t i / κ) ≤ Real.log 2 := (le_abs_self _).trans (hi'.trans hd)
  have h2 : cc.t i / κ ≤ 2 := (Real.log_le_log_iff (div_pos ht hκ) two_pos).1 h1
  rw [div_le_iff₀ hκ] at h2
  linarith

/-- Sites with `t_i ≤ 2κ` and `t_j ≤ 2κ` have centers `A/4`-separated in band units. -/
theorem Hyp.quarter_A_le_dist (h : cc.Hyp g β ν) {κ : ℝ} (hκ : 0 < κ) {i j : ι} (hij : i ≠ j)
    (hi : cc.t i ≤ 2 * κ) (hj : cc.t j ≤ 2 * κ) :
    Scales.A g / 4 ≤ dist (κ • cc.x i) (κ • cc.x j) := by
  rw [dist_smul₀, Real.norm_of_nonneg hκ.le]
  have h1 := h.pack_center hij
  have h2 : max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) ≤
      2 * κ * dist (cc.x i) (cc.x j) :=
    mul_le_mul_of_nonneg_right (max_le hi hj) dist_nonneg
  linarith

/-- `2K ≤ A` once `γ^{.012} ≤ 1/2`. -/
theorem two_mul_K_le_A (hg : 0 < g) (h : g ^ (12 / 1000 : ℝ) ≤ 1 / 2) :
    2 * Scales.K g ≤ Scales.A g := by
  have h12 : 0 < g ^ (12 / 1000 : ℝ) := Real.rpow_pos_of_pos hg _
  have e : Scales.A g * g ^ (12 / 1000 : ℝ) = Scales.K g := by
    rw [Scales.A, Scales.K, ← Real.rpow_add hg]
    norm_num
  have hK := Scales.K_pos hg
  nlinarith

/-- **The basic fields of the band data of a compact configuration** (line 1712): for small `γ`,
uniformly in the compact configuration, `M`, the constants `κc` and the band `n`, the band data
has the scales `d = γ^{.03} ≤ 1`, `T = γ^{-.058} ≥ 10/d`, `K = γ^{-.039} ≥ 1`, `α = 1`, active
centers `K/2`-separated in band units (by (pack)), and vanishing potentials `R = Z_κ = θ = 0`. -/
theorem eventually_bandData_basicFields : ∀ β ν : ℝ, ∀ᶠ g in 𝓝[>] 0,
    ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      ∀ (M : ℝ) (κc : BandConsts) (n : ℤ), (cc.bandData g M κc n).BasicFields := by
  intro β ν
  have hd : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ 1 / 10 :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 30 / 1000)).eventually
      (ge_mem_nhds (by norm_num))
  have hT : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (28 / 1000 : ℝ) ≤ 1 / 10 :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 28 / 1000)).eventually
      (ge_mem_nhds (by norm_num))
  have hA : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (12 / 1000 : ℝ) ≤ 1 / 2 :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 12 / 1000)).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [hd, hT, hA, Ioo_mem_nhdsGT one_pos] with g hd hT hA hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cc hh M κc n
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hdpos := Scales.d₀'_pos hg0
  have hd2 : 2 * Scales.d₀' g ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set S := cc.bandSites g n with hS
  have hact : ∀ k, (S.enum k).1 ∈ cc.active g (bandMom g n) := fun k => (S.enum k).2
  refine
    { g_pos := hg0
      g_le := hg1.le
      d_pos := hdpos
      d_le := Real.rpow_le_one hg0.le hg1.le (by norm_num)
      T_ge := ?_
      K_ge := (Scales.one_lt_K hg0 hg1).le
      α_ge := le_rfl
      α_le := one_le_two
      sep := ?_
      R_zero := fun _ _ _ => rfl
      R_meas := measurable_zero
      R_nonneg := fun _ => le_rfl
      R_bdd := ⟨0, by rintro _ ⟨y, rfl⟩; exact le_rfl⟩
      R_compact := HasCompactSupport.zero
      Z_meas := measurable_zero
      Z_nonneg := fun _ => le_rfl
      Z_bdd := ⟨0, by rintro _ ⟨y, rfl⟩; exact le_rfl⟩
      Z_compact := HasCompactSupport.zero
      θ_meas := measurable_zero
      θ_nonneg := fun _ => le_rfl
      θ_le := fun _ => by show (0 : ℝ) ≤ 1 / 2; norm_num }
  · -- `10/d ≤ T`: `γ^{-.058} = γ^{-.03} γ^{-.028}` and `γ^{-.028} ≥ 10`
    show 10 / Scales.d₀' g ≤ Scales.T₀ g
    have h28 : 0 < g ^ (28 / 1000 : ℝ) := Real.rpow_pos_of_pos hg0 _
    have e : Scales.T₀ g * g ^ (28 / 1000 : ℝ) * Scales.d₀' g = 1 := by
      rw [Scales.T₀, Scales.d₀', ← Real.rpow_add hg0, ← Real.rpow_add hg0]
      norm_num
    rw [div_le_iff₀ hdpos]
    have hT0 : 0 ≤ Scales.T₀ g * Scales.d₀' g := (mul_pos (Scales.T₀_pos hg0) hdpos).le
    nlinarith
  · -- separation: `K/2 ≤ A/4 ≤ κ|x_i − x_j|` for distinct active `i, j`
    intro k l hkl
    show Scales.K g / 2 ≤ dist (bandMom g n • cc.x (S.enum k).1)
      (bandMom g n • cc.x (S.enum l).1)
    have hne : (S.enum k).1 ≠ (S.enum l).1 := fun h => hkl (S.enum.injective (Subtype.ext h))
    have h1 := hh.quarter_A_le_dist hκ hne
      (t_le_two_mul_of_active hκ hd2 (hh.t_pos _) (hact k))
      (t_le_two_mul_of_active hκ hd2 (hh.t_pos _) (hact l))
    have h2 := two_mul_K_le_A hg0 hA
    linarith

/-! ### The sources near the far bad squares -/

/-- The band data of a compact configuration have no far bad squares. -/
theorem bandData_farBad (cc : CompactConfig ι) (hg : 0 < g) (M : ℝ)
    (κc : BandConsts) (n : ℤ) : (cc.bandData g M κc n).farBad = ∅ :=
  ExtData.farBad_eq_empty_of_zero _ hg rfl rfl

/-- **The field `src_small` of the decay fields**, vacuous for compact configurations: there are no
far bad squares. -/
theorem bandData_src_small (cc : CompactConfig ι) (hg : 0 < g) (M : ℝ)
    (κc : BandConsts) (n : ℤ) (Cu : ℝ) :
    let D := cc.bandData g M κc n
    ∀ i, ∀ z ∈ bandRect D.d, ∀ᵐ y, (∀ j, D.K / 8 ≤ dist y (D.x j)) →
      (∃ m ∈ D.farBad, infDist y (unitSquare m) < 3) →
      ‖(D.src i z : Plane → ℂ) y‖ ≤ Cu * Lfun (bandRho z * dist y (D.x i)) := by
  intro D i z _
  refine Filter.Eventually.of_forall fun y _ hm => ?_
  obtain ⟨m, hm, _⟩ := hm
  have h : m ∈ (cc.bandData g M κc n).farBad := hm
  rw [cc.bandData_farBad hg M κc n] at h
  exact absurd h (Set.notMem_empty m)

end CompactConfig

end LTSmallExp.Comparison
