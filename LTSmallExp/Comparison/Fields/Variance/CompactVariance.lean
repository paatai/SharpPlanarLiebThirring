import LTSmallExp.Comparison.Fields.Variance.ConfigVariance
import LTSmallExp.Comparison.Fields.Variance.Sites
import LTSmallExp.Comparison.Fields.SiteVecUniform
import LTSmallExp.Comparison.Reduction.BandData

/-!
# (variance) for the fast sites of a compact configuration (paper, lines 1144–1149, 1250–1270)

`CompactVarianceStatement` follows from `VarianceSitesStatement` as `VarianceStatement` does
(`variance_of_variance_sites`), with momenta `a_j = p_j = t_j` (`compact_variance`):

* The separation (pack) of the supports (lines 1015 and 1145–1148) passes to the centers,
  `A/2 ≤ max(t_i, t_j)|x_i − x_j|` for `i ≠ j`, since `x_i ∈ supp C_i`
  (`CompactConfig.center_sep`).
* For small `g` the fast sites of a band form a family of fast sites with momenta `t_j`
  (`CompactConfig.fastSites`): the separation from `A/2 ≥ 2`, the supports and the `L^p` bounds
  from the template bounds (`coreBounds_of_template` with `a = t`, `|log(t/t)| = 0`).
* The neutral variance bound `g Var_{μ_j⁰} φ ≤ (ν/2π) ‖∇φ‖²` for test functions
  (`mul_coreVar_dens_le`), whence `ν₀ = min(1/2, 2πν₁)` for the threshold `ν₁` of
  `VarianceSitesStatement`.
* The active centers of the band `κ` are `e^{-3}/κ`-separated, since `t_i ≤ e^{2d} κ ≤ e² κ` and
  `A ≥ 1` (`CompactConfig.active_sep`, lines 1626–1628), whence
  `Σ_active e^{-κ|y − x_i|/4} ≤ packE` (`CompactConfig.sum_active_exp_le`).
* The source term: by Cauchy–Schwarz and the packing of the active centers,
  `s² ≤ κ⁴ e^{-2/(3g)} P Σ_active |c_i|² e^{-80κ|y − x_i|}` on the fast unit disks `U`, whence
  `k⁻² ∫_U s² ≤ 4 P e^{-2/(3g)} 𝒯` for `k ≥ κ/2` (`CompactConfig.integral_src_sq_le`), and
  `ε' · 4 P e^{-2/(3g)} ≤ e^{-1/(2g)}` for small `g`.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale testFunctions H1 toL2 grad innerU ofTest)
open AffineApprox (coreVar)

/-! ### The statement -/

/-- The error `𝒯 = Σ_{i active} |c_i|² ∫_{Ω₀} e^{-80κ|y - x_i|} κ² dy` of (variance) for the
band `κ` of a compact configuration (paper, lines 1267–1269, physical units). -/
def CompactConfig.sourceErr {ι : Type*} [Fintype ι] (cc : CompactConfig ι) (g κ : ℝ)
    (c : ι → ℝ) : ℝ :=
  ∑ i ∈ cc.active g κ, c i ^ 2 * κ ^ 2 *
    ∫ y in siteDisks (cc.fast g κ) cc.x cc.t 20, Real.exp (-(80 * κ * dist y (cc.x i)))

/-- **(variance), compact case** (paper, lines 1250–1270, 1144–1149): `VarianceStatement` for
the fast sites of the band `κ` of a compact configuration, with momenta `a_j = t_j` (here
`p_j = t_j`). -/
def CompactVarianceStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ ε : ℝ, 0 < ε →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      ∀ κ k : ℝ, 0 < κ → κ / 2 ≤ k → ∀ (src : Plane → ℝ) (c : ι → ℝ), Measurable src →
      (∀ y ∈ siteDisks (cc.fast g κ) cc.x cc.t 1, |src y| ≤
        κ ^ 2 * Real.exp (-(1 / (3 * g))) *
          ∑ i ∈ cc.active g κ, |c i| * Real.exp (-(100 * κ * dist y (cc.x i)))) →
      ∀ u v : H1, (∀ φ : testFunctions,
          tsupport (φ : Plane → ℝ) ⊆ siteDisks (cc.fast g κ) cc.x cc.t 1 →
          innerU k u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y) →
        g * ∑ j ∈ cc.fast g κ, coreVar (dens (cc.C j)) (toL2 (u - v)) ≤
          ε * ‖grad v‖ ^ 2 + Real.exp (-(c' / g)) *
            ((∫ y in siteDisks (cc.fast g κ) cc.x cc.t 20,
                ‖(grad u : Plane → Plane) y‖ ^ 2) +
              ∑ j ∈ cc.fast g κ, coreMean (dens (cc.C j)) (u - v) ^ 2 +
              cc.sourceErr g κ c)

/-! ### Separation and packing of the centers -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g : ℝ}

/-- The separation (pack) passes to the centers (paper, lines 1015 and 1145–1148):
`A/2 ≤ max(t_i, t_j)|x_i − x_j|` for `i ≠ j`, since `x_i ∈ supp C_i`, `x_j ∈ supp C_j` and the
sets `{y : A/2 ≤ max(t_i, t_j)|y − y'|}` are closed. -/
theorem center_sep {β ν : ℝ} (h : cc.Hyp g β ν) {i j : ι} (hij : i ≠ j) :
    Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
  have h1 : ∀ y' ∈ support (cc.C j),
      Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) y' := by
    intro y' hy'
    have hS : IsClosed {y : Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist y y'} :=
      isClosed_le continuous_const (continuous_const.mul (continuous_id.dist continuous_const))
    exact hS.closure_subset_iff.2 (fun y hy => (h.pack i j hij y y' hy hy').1) (h.center_mem i)
  have hS : IsClosed {y' : Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) y'} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_const.dist continuous_id))
  exact hS.closure_subset_iff.2 h1 (h.center_mem j)

theorem mem_active {κ : ℝ} {i : ι} :
    i ∈ cc.active g κ ↔ |Real.log (cc.t i / κ)| ≤ 2 * Scales.d₀' g := by
  classical
  simp [CompactConfig.active]

/-- An active site of the band `κ` has `t_i ≤ e^{2d} κ ≤ e² κ` when `d ≤ 1`. -/
theorem t_le_of_active {κ : ℝ} (hκ : 0 < κ) (hd1 : Scales.d₀' g ≤ 1) {i : ι}
    (ht : 0 < cc.t i) (hi : i ∈ cc.active g κ) : cc.t i ≤ Real.exp 2 * κ := by
  have h1 : Real.log (cc.t i / κ) ≤ 2 :=
    (le_abs_self _).trans ((cc.mem_active.1 hi).trans (by linarith))
  have := (Real.log_le_iff_le_exp (div_pos ht hκ)).1 h1
  rwa [div_le_iff₀ hκ] at this

/-- The active centers of the band `κ` are `e^{-3}/κ`-separated (paper, lines 1626–1628), by
`center_sep`, `t_i ≤ e² κ` and `A ≥ 1`. -/
theorem active_sep {β ν : ℝ} (hg : 0 < g) (hg1 : g < 1) (h : cc.Hyp g β ν) {κ : ℝ}
    (hκ : 0 < κ) :
    ∀ i ∈ cc.active g κ, ∀ j ∈ cc.active g κ, i ≠ j →
      Real.exp (-3) / κ ≤ dist (cc.x i) (cc.x j) := by
  intro i hi j hj hij
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg.le hg1.le (by norm_num)
  have hA1 : 1 ≤ Scales.A g := ((Scales.one_lt_K hg hg1).trans
    ((Scales.K_lt_J hg hg1).trans (Scales.J_lt_A hg hg1))).le
  have hM : max (cc.t i) (cc.t j) ≤ Real.exp 2 * κ :=
    max_le (cc.t_le_of_active hκ hd1 (h.t_pos i) hi) (cc.t_le_of_active hκ hd1 (h.t_pos j) hj)
  have hsep : Scales.A g / 2 ≤ Real.exp 2 * κ * dist (cc.x i) (cc.x j) :=
    (cc.center_sep h hij).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1)]
  have e3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  have e2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have h1 : 1 / 2 ≤ Real.exp 2 * (dist (cc.x i) (cc.x j) * κ) := by linarith
  rw [div_le_iff₀ hκ]
  calc Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := e3
    _ ≤ 1 / 2 * Real.exp (-2) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    _ ≤ Real.exp 2 * (dist (cc.x i) (cc.x j) * κ) * Real.exp (-2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = dist (cc.x i) (cc.x j) * κ := by
        rw [mul_comm (Real.exp 2), mul_assoc, e2, mul_one]

/-- **Packing in a band**: `Σ_{i active} e^{-κ|y - x_i|/4} ≤ packE`. -/
theorem sum_active_exp_le {β ν : ℝ} (hg : 0 < g) (hg1 : g < 1) (h : cc.Hyp g β ν) {κ : ℝ}
    (hκ : 0 < κ) (y : Plane) :
    ∑ i ∈ cc.active g κ, Real.exp (-(κ * dist y (cc.x i) / 4)) ≤ packE := by
  have e : ∀ i, Real.exp (-(κ * dist y (cc.x i) / 4)) =
      Real.exp (-((1 / 4 : ℝ) * (κ * dist y (cc.x i)))) := fun i => by congr 1; ring
  simp only [e]
  exact sum_exp_le_of_sep _ cc.x y hκ (Real.exp_pos _) (by norm_num)
    (cc.active_sep hg hg1 h hκ)

/-! ### The source term -/

theorem sourceErr_nonneg (κ : ℝ) (c : ι → ℝ) : 0 ≤ cc.sourceErr g κ c :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (setIntegral_nonneg (measurableSet_siteDisks _ _ _ _) fun _ _ => (Real.exp_pos _).le)

/-- Cauchy–Schwarz with the packing of the active centers: if
`|s| ≤ κ² e^{-1/(3g)} Σ_active |c_i| e^{-100κ|y − x_i|}`, then
`s² ≤ κ⁴ e^{-2/(3g)} P Σ_active c_i² e^{-80κ|y − x_i|}`. -/
theorem sq_le_of_abs_le_src {β ν : ℝ} (hg : 0 < g) (hg1 : g < 1) (hh : cc.Hyp g β ν) {κ : ℝ}
    (hκ : 0 < κ) (c : ι → ℝ) (y : Plane)
    {s : ℝ} (hs : |s| ≤ κ ^ 2 * Real.exp (-(1 / (3 * g))) *
      ∑ i ∈ cc.active g κ, |c i| * Real.exp (-(100 * κ * dist y (cc.x i)))) :
    s ^ 2 ≤ κ ^ 4 * Real.exp (-(2 / (3 * g))) * packE *
      ∑ i ∈ cc.active g κ, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i))) := by
  set A := cc.active g κ
  set w : ι → ℝ := fun i => Real.exp (-(50 * κ * dist y (cc.x i)))
  have hd : ∀ i, 0 ≤ κ * dist y (cc.x i) := fun i => mul_nonneg hκ.le dist_nonneg
  have hw2 : ∀ i, w i ^ 2 = Real.exp (-(100 * κ * dist y (cc.x i))) := fun i => by
    simp only [w]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => |c i| * w i) w
  have e1 : ∑ i ∈ A, |c i| * w i * w i =
      ∑ i ∈ A, |c i| * Real.exp (-(100 * κ * dist y (cc.x i))) :=
    Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← sq, hw2]
  have e2 : ∑ i ∈ A, (|c i| * w i) ^ 2 =
      ∑ i ∈ A, c i ^ 2 * Real.exp (-(100 * κ * dist y (cc.x i))) :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs, hw2]
  have e3 : ∑ i ∈ A, w i ^ 2 ≤ packE := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (cc.sum_active_exp_le hg hg1 hh hκ y)
    rw [hw2]
    exact Real.exp_le_exp.2 (by linarith [hd i])
  have e4 : ∑ i ∈ A, c i ^ 2 * Real.exp (-(100 * κ * dist y (cc.x i))) ≤
      ∑ i ∈ A, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i))) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hd i])) (sq_nonneg _)
  rw [e1, e2] at hCS
  set S := ∑ i ∈ A, |c i| * Real.exp (-(100 * κ * dist y (cc.x i)))
  have hT0 : 0 ≤ ∑ i ∈ A, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hW0 : 0 ≤ ∑ i ∈ A, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs2 : s ^ 2 ≤ (κ ^ 2 * Real.exp (-(1 / (3 * g))) * S) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hexp : Real.exp (-(1 / (3 * g))) ^ 2 = Real.exp (-(2 / (3 * g))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hS2 : S ^ 2 ≤ (∑ i ∈ A, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i)))) * packE :=
    hCS.trans (mul_le_mul e4 e3 hW0 hT0)
  calc s ^ 2 ≤ (κ ^ 2 * Real.exp (-(1 / (3 * g))) * S) ^ 2 := hs2
    _ = κ ^ 4 * Real.exp (-(2 / (3 * g))) * S ^ 2 := by rw [← hexp]; ring
    _ ≤ κ ^ 4 * Real.exp (-(2 / (3 * g))) *
          ((∑ i ∈ A, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i)))) * packE) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = κ ^ 4 * Real.exp (-(2 / (3 * g))) * packE *
          ∑ i ∈ A, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i))) := by ring

/-- **The source term** (paper, lines 1266–1269): for
`|s| ≤ κ² e^{-1/(3g)} Σ_active |c_i| e^{-100κ|y − x_i|}` on the fast unit disks `U` and
`k ≥ κ/2`, `s²` is integrable on `U` and `k⁻² ∫_U s² ≤ 4 P e^{-2/(3g)} 𝒯`. -/
theorem integral_src_sq_le {β ν : ℝ} (hg : 0 < g) (hg1 : g < 1) (hh : cc.Hyp g β ν) {κ k : ℝ}
    (hκ : 0 < κ) (hk : κ / 2 ≤ k) {src : Plane → ℝ} (c : ι → ℝ) (hsrcm : Measurable src)
    (hsrc : ∀ y ∈ siteDisks (cc.fast g κ) cc.x cc.t 1, |src y| ≤
        κ ^ 2 * Real.exp (-(1 / (3 * g))) *
          ∑ i ∈ cc.active g κ, |c i| * Real.exp (-(100 * κ * dist y (cc.x i)))) :
    IntegrableOn (fun y => src y ^ 2) (siteDisks (cc.fast g κ) cc.x cc.t 1) ∧
    (∫ y in siteDisks (cc.fast g κ) cc.x cc.t 1, src y ^ 2) / k ^ 2 ≤
      4 * packE * Real.exp (-(2 / (3 * g))) * cc.sourceErr g κ c := by
  set U := siteDisks (cc.fast g κ) cc.x cc.t 1
  set Ω := siteDisks (cc.fast g κ) cc.x cc.t 20
  set A := cc.active g κ
  have hUm : MeasurableSet U := measurableSet_siteDisks _ _ _ _
  have hΩfin : volume Ω ≠ ⊤ := (volume_siteDisks_lt_top _ _ _ _).ne
  have hUΩ : U ⊆ Ω := siteDisks_mono _ _ (fun j _ => hh.t_pos j) (by norm_num)
  set K₀ := κ ^ 4 * Real.exp (-(2 / (3 * g))) * packE
  have hK₀ : 0 ≤ K₀ := by have := packE_pos; positivity
  set F : Plane → ℝ := fun y =>
    K₀ * ∑ i ∈ A, c i ^ 2 * Real.exp (-(80 * κ * dist y (cc.x i)))
  have hGi : ∀ i, IntegrableOn (fun y => Real.exp (-(80 * κ * dist y (cc.x i)))) Ω :=
    fun i => integrableOn_exp_neg_mul_dist hκ 80 (by norm_num) (cc.x i) hΩfin
  have hFint : IntegrableOn F Ω :=
    (integrable_finsetSum _ fun i _ => (hGi i).const_mul (c i ^ 2)).const_mul K₀
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    mul_nonneg hK₀ (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hle : ∀ y ∈ U, src y ^ 2 ≤ F y := fun y hy =>
    cc.sq_le_of_abs_le_src hg hg1 hh hκ c y (hsrc y hy)
  have hFU : IntegrableOn F U := hFint.mono_set hUΩ
  have hint : IntegrableOn (fun y => src y ^ 2) U := by
    refine hFU.mono' (hsrcm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' hUm).2 (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle y hy
  refine ⟨hint, ?_⟩
  have h1 : ∫ y in U, src y ^ 2 ≤ ∫ y in U, F y := setIntegral_mono_on hint hFU hUm hle
  have h2 : ∫ y in U, F y ≤ ∫ y in Ω, F y :=
    setIntegral_mono_set hFint (ae_of_all _ hF0) (Eventually.of_forall hUΩ)
  have h3 : ∫ y in Ω, F y = κ ^ 2 * Real.exp (-(2 / (3 * g))) * packE * cc.sourceErr g κ c := by
    simp only [F]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hGi i).const_mul (c i ^ 2)]
    simp only [integral_const_mul, CompactConfig.sourceErr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [K₀]
    ring
  have hk0 : 0 < k := by linarith
  have hk2 : κ ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hT0 := cc.sourceErr_nonneg (g := g) κ c
  rw [div_le_iff₀ (by positivity)]
  calc ∫ y in U, src y ^ 2 ≤ κ ^ 2 * Real.exp (-(2 / (3 * g))) * packE * cc.sourceErr g κ c :=
        (h1.trans h2).trans h3.le
    _ = κ ^ 2 * (Real.exp (-(2 / (3 * g))) * packE * cc.sourceErr g κ c) := by ring
    _ ≤ 4 * k ^ 2 * (Real.exp (-(2 / (3 * g))) * packE * cc.sourceErr g κ c) :=
        mul_le_mul_of_nonneg_right hk2 (by have := packE_pos; positivity)
    _ = 4 * packE * Real.exp (-(2 / (3 * g))) * cc.sourceErr g κ c * k ^ 2 := by ring

end CompactConfig

/-! ### The fast sites of a band -/

/-- **The fast sites of a band of a compact configuration form a family of fast sites** (paper,
lines 1145–1148, 1206–1207 and 1250–1252): there is `M > 0` such that for `β > 0` and small `g`,
for every compact configuration satisfying `CompactConfig.Hyp` with tolerance `ν ≤ 1/2` and
every band `κ`, the fast sites with momenta `t_j`, centers `x_j` and core densities `dens C_j`
satisfy `FastSites (fast) g (β/2) M`. -/
theorem CompactConfig.fastSites : ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 0 < β → ∀ᶠ g in 𝓝[>] 0,
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι),
      cc.Hyp g β ν → ∀ κ : ℝ,
        FastSites (cc.fast g κ) g (β / 2) M cc.x cc.t (fun j => dens (cc.C j)) := by
  obtain ⟨M, hM, hCB⟩ := coreBounds_of_template
  refine ⟨M, hM, fun β hβ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Scales.tendsto_A.eventually (eventually_ge_atTop 4),
    hCB β (1 / 2) hβ (by norm_num) le_rfl] with g (hg : 0 < g) hA hCBg
  intro ν hν hν2 ι _ cc hh κ
  have htemp : ∀ j, TemplateBounds g (1 / 2) β 3 (rescale (cc.t j) (cc.x j) (cc.C j)) :=
    fun j => (hh.template j).mono hν2 le_rfl le_rfl hg
  have hcore : ∀ j, CoreBounds g M (cc.t j) (cc.x j) (cc.C j) := fun j =>
    hCBg (cc.t j) (cc.t j) (cc.x j) (cc.C j) (hh.t_pos j) (cc.siteHyp hh j).core_meas
      (cc.siteHyp hh j).core_nonneg (htemp j) (hh.t_pos j)
      (by rw [div_self (hh.t_pos j).ne', Real.log_one, abs_zero]; norm_num)
  refine ⟨fun j _ => hh.t_pos j, ?_, fun j _ => (hcore j).measurable_dens,
    fun j _ y => (hcore j).dens_nonneg y, fun j _ => (hcore j).integral_dens, ?_, ?_⟩
  · -- separation
    intro i _ j _ hij
    have := cc.center_sep hh hij
    linarith
  · -- supports
    intro j _ y hy
    have ht := hh.t_pos j
    have hy' : cc.C j y ≠ 0 := fun h0 => hy (dens_eq_zero h0)
    have hz : cc.t j • (y - cc.x j) ∈ closedBall (0 : Plane) (Real.exp (-β / g)) := by
      refine (hh.template j).support_subset (Function.mem_support.2 ?_)
      simp only [rescale]
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
      exact mul_ne_zero (by positivity) hy'
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm] at hz
    have hβg : β / 2 / g ≤ β / g := div_le_div_of_nonneg_right (by linarith) hg.le
    have hexp : Real.exp (-β / g) ≤ Real.exp (-(β / 2 / g)) :=
      Real.exp_le_exp.2 (by rw [neg_div]; linarith)
    rw [mem_closedBall, le_div_iff₀ ht]
    calc dist y (cc.x j) * cc.t j = cc.t j * dist y (cc.x j) := mul_comm _ _
      _ ≤ Real.exp (-β / g) := hz
      _ ≤ Real.exp (-(β / 2 / g)) := hexp
  · -- `L^p` bounds
    intro j _
    exact eLpNorm_dens_le_of_rescale hg (hh.t_pos j) (cc.x j) (cc.siteHyp hh j).core_meas
      (hcore j).eLpNorm_le

/-! ### (variance) for compact configurations -/

/-- **(variance), compact case** (paper, lines 1144–1149 and 1250–1270), from
`variance_sites_proof` as `variance_of_variance_sites`. -/
theorem compact_variance : CompactVarianceStatement := by
  obtain ⟨M, hM, hFS⟩ := CompactConfig.fastSites
  intro β hβ ε hε
  obtain ⟨ν₁, hν₁, cV, hcV, hV⟩ := variance_sites_proof (β / 2) (by positivity) M hM.le ε hε
  refine ⟨min (1 / 2) (2 * Real.pi * ν₁), by positivity, min cV (1 / 2), by positivity, ?_⟩
  have hP := packE_pos
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      Real.exp (-(1 / 6 * g ^ (-1 : ℝ))) ≤ (4 * packE * ε)⁻¹ * g ^ (0 : ℝ) :=
    Selection.eventually_exp_neg_le one_pos (by norm_num) (by positivity)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hFS β hβ, hV, hsmall] with g (hg : 0 < g) hg1 hFSg hVg hsm
  intro ν hν hνle ι _ cc hh κ k hκ hk src c hsrcm hsrc u v hweak
  have hν2 : ν ≤ 1 / 2 := hνle.trans (min_le_left _ _)
  have hνν : ν / (2 * Real.pi) ≤ ν₁ := by
    rw [div_le_iff₀ (by positivity)]
    have := hνle.trans (min_le_right _ _)
    linarith
  have hfs := hFSg ν hν hν2 ι cc hh κ
  have hneutral : ∀ j ∈ cc.fast g κ, ∀ φ ∈ testFunctions,
      g * coreVar (dens (cc.C j)) φ ≤ ν / (2 * Real.pi) * ∫ y, ‖fderiv ℝ φ y‖ ^ 2 :=
    fun j _ φ hφ => mul_coreVar_dens_le hg hν.le hν2 (hh.t_pos j) (hh.template j) hφ
  have hk0 : 0 < k := by linarith
  obtain ⟨hint, hsrcle⟩ := cc.integral_src_sq_le hg hg1.2 hh hκ hk c hsrcm hsrc
  have key := hVg (ν / (2 * Real.pi)) hνν (cc.fast g κ) cc.x cc.t
    (fun j => dens (cc.C j)) hfs hneutral k hk0 src hsrcm hint u v hweak
  set A := ∫ y in siteDisks (cc.fast g κ) cc.x cc.t 20, ‖(grad u : Plane → Plane) y‖ ^ 2
  set B := ∑ j ∈ cc.fast g κ, coreMean (dens (cc.C j)) (u - v) ^ 2
  set T := cc.sourceErr g κ c
  set I := (∫ y in siteDisks (cc.fast g κ) cc.x cc.t 1, src y ^ 2) / k ^ 2
  set c' := min cV (1 / 2)
  have hA : 0 ≤ A := setIntegral_nonneg (measurableSet_siteDisks _ _ _ _) fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := cc.sourceErr_nonneg κ c
  have h1 : Real.exp (-(cV / g)) ≤ Real.exp (-(c' / g)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hg.le))
  have h2 : Real.exp (-(1 / 2 / g)) ≤ Real.exp (-(c' / g)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hg.le))
  have hsm' : Real.exp (-(1 / 6 / g)) ≤ (4 * packE * ε)⁻¹ := by
    rw [Real.rpow_neg_one, Real.rpow_zero, mul_one, ← div_eq_mul_inv] at hsm
    exact hsm
  have hsplit :
      Real.exp (-(2 / (3 * g))) = Real.exp (-(1 / 6 / g)) * Real.exp (-(1 / 2 / g)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hεI : ε * I ≤ Real.exp (-(c' / g)) * T := by
    calc ε * I ≤ ε * (4 * packE * Real.exp (-(2 / (3 * g))) * T) :=
          mul_le_mul_of_nonneg_left hsrcle hε.le
      _ = (4 * packE * ε) * Real.exp (-(1 / 6 / g)) * Real.exp (-(1 / 2 / g)) * T := by
          rw [hsplit]; ring
      _ ≤ (4 * packE * ε) * (4 * packE * ε)⁻¹ * Real.exp (-(1 / 2 / g)) * T := by
          gcongr
      _ = Real.exp (-(1 / 2 / g)) * T := by
          rw [mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ Real.exp (-(c' / g)) * T := mul_le_mul_of_nonneg_right h2 hT
  calc g * ∑ j ∈ cc.fast g κ, coreVar (dens (cc.C j)) (toL2 (u - v))
      ≤ ε * (‖grad v‖ ^ 2 + I) + Real.exp (-(cV / g)) * (A + B) := key
    _ = ε * ‖grad v‖ ^ 2 + ε * I + Real.exp (-(cV / g)) * (A + B) := by ring
    _ ≤ ε * ‖grad v‖ ^ 2 + Real.exp (-(c' / g)) * T + Real.exp (-(c' / g)) * (A + B) := by
        gcongr
    _ = ε * ‖grad v‖ ^ 2 + Real.exp (-(c' / g)) * (A + B + T) := by ring

end LTSmallExp.Comparison
