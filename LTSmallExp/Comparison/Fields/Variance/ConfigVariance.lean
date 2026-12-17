import LTSmallExp.Comparison.Fields.Variance.ConfigTails
import LTSmallExp.Comparison.TraceExp.EmbeddingPack

/-!
# (variance) for the fast sites of a configuration (paper, lines 1250–1270)

`VarianceStatement` follows from `VarianceSitesStatement` (`variance_of_variance_sites`):

* For small `g` the fast sites of a band form a family of fast sites (`Config.fastSites`).
* The neutral variance bound `g Var_{μ_j⁰} φ ≤ (ν/2π) ‖∇φ‖²` for test functions
  (`mul_coreVar_dens_le`): the neutral bound `(∫X) Var_{X/∫X} ψ ≤ ν ‖∇ψ‖²`
  (`neutral_variance_le`) for the template `X = rescale t_j x_j C_j` and `ψ(y) = φ(x_j + y/t_j)`,
  the invariance of the variance and of the Dirichlet integral under translations and dilations,
  and `∫C_j = ∫X ≥ 4πg(1 − ν) ≥ 2πg` for `ν ≤ 1/2`. Hence `ν₀ = min(1/2, 2πν₁)` for the
  threshold `ν₁` of `VarianceSitesStatement`.
* The source term: by Cauchy–Schwarz and the packing of the active centers
  (`Config.sum_active_exp_le`), `s² ≤ κ⁴ e^{-2/(3g)} P Σ_active |c_i|² e^{-80κ|y − x_i|}` on the
  fast unit disks `U`, whence `k⁻² ∫_U s² ≤ 4 P e^{-2/(3g)} 𝒯` for `k ≥ κ/2`
  (`Config.integral_src_sq_le`), and `ε' · 4 P e^{-2/(3g)} ≤ e^{-1/(2g)}` for small `g`.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale testFunctions H1 toL2 grad)
open AffineApprox (coreVar)

/-! ### Changes of units for the neutral variance bound -/

/-- Test functions are preserved by the change of units `y ↦ x + y/t`. -/
theorem comp_affine_mem {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) {t : ℝ} (ht : t ≠ 0)
    (x : Plane) : (fun y => φ (x + t⁻¹ • y)) ∈ testFunctions := by
  refine ⟨hφ.1.comp (contDiff_const.add (contDiff_id.const_smul t⁻¹)), ?_⟩
  have e : (fun y => φ (x + t⁻¹ • y)) =
      φ ∘ ((Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht)).trans (Homeomorph.addLeft x)) := rfl
  rw [e]
  exact hφ.2.comp_homeomorph _

/-- `∇[φ(x + ·/t)](y) = t⁻¹ ∇φ(x + y/t)`. -/
theorem fderiv_comp_affine {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) (t : ℝ) (x y : Plane) :
    fderiv ℝ (fun y => φ (x + t⁻¹ • y)) y = t⁻¹ • fderiv ℝ φ (x + t⁻¹ • y) := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by decide)
  have hA : HasFDerivAt (fun y : Plane => x + t⁻¹ • y) (t⁻¹ • ContinuousLinearMap.id ℝ Plane)
      y := ((hasFDerivAt_id y).const_smul t⁻¹).const_add x
  have h := (hd (x + t⁻¹ • y)).hasFDerivAt.comp y hA
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h
  exact h.fderiv

/-- The Dirichlet integral is invariant under translations and dilations. -/
theorem integral_norm_fderiv_comp_affine_sq {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) {t : ℝ}
    (ht : 0 < t) (x : Plane) :
    ∫ y, ‖fderiv ℝ (fun y => φ (x + t⁻¹ • y)) y‖ ^ 2 = ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := by
  have e : ∀ y, ‖fderiv ℝ (fun y => φ (x + t⁻¹ • y)) y‖ ^ 2 =
      rescale t x (fun z => ‖fderiv ℝ φ z‖ ^ 2) y := by
    intro y
    rw [fderiv_comp_affine hφ t x y, norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le]
    simp only [rescale]
    ring
  simp_rw [e]
  exact mass_rescale ht x _

/-- The variance is invariant under translations and dilations:
`Var_{dens(rescale t x C)} φ(x + ·/t) = Var_{dens C} φ`. -/
theorem coreVar_dens_rescale {t : ℝ} (ht : 0 < t) (x : Plane) (C φ : Plane → ℝ) :
    coreVar (fun y => rescale t x C y / mass (rescale t x C)) (fun y => φ (x + t⁻¹ • y)) =
      coreVar (dens C) φ := by
  have hd : (fun y => rescale t x C y / mass (rescale t x C)) = rescale t x (dens C) := by
    funext y
    simp only [dens, rescale, mass_rescale ht]
    ring
  have hφ : ∀ z, φ (x + t⁻¹ • (t • (z - x))) = φ z := fun z => by
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
  have h1 : ∫ y, φ (x + t⁻¹ • y) ^ 2 * rescale t x (dens C) y = ∫ z, φ z ^ 2 * dens C z := by
    have := LTFixedRank.Cells.integral_mul_rescale ht x (fun y => φ (x + t⁻¹ • y) ^ 2) (dens C)
    simpa only [hφ] using this
  have h2 : ∫ y, φ (x + t⁻¹ • y) * rescale t x (dens C) y = ∫ z, φ z * dens C z := by
    have := LTFixedRank.Cells.integral_mul_rescale ht x (fun y => φ (x + t⁻¹ • y)) (dens C)
    simpa only [hφ] using this
  rw [hd]
  simp only [coreVar]
  rw [h1, h2]

/-- **The neutral variance bound in physical units**: if the template `rescale t x C` of a core
has the template bounds with tolerance `ν`, then `(∫C) Var_{dens C} φ ≤ ν ‖∇φ‖²` for test
functions `φ`. -/
theorem mass_mul_coreVar_dens_le {γ ν b P₀ t : ℝ} (ht : 0 < t) {x : Plane} {C : Plane → ℝ}
    (hT : TemplateBounds γ ν b P₀ (rescale t x C)) {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) :
    mass C * coreVar (dens C) φ ≤ ν * ∫ y, ‖fderiv ℝ φ y‖ ^ 2 := by
  have h := neutral_variance_le hT (comp_affine_mem hφ ht.ne' x)
  rw [coreVar_dens_rescale ht x C φ, integral_norm_fderiv_comp_affine_sq hφ ht x,
    mass_rescale ht] at h
  exact h

/-- **The neutral variance bound for a core** (paper, lines 1252 and 1319–1321):
`g Var_{dens C} φ ≤ (ν/2π) ‖∇φ‖²` for a core whose template has tolerance `ν ≤ 1/2`, since
`∫C = ∫X ≥ 4πg(1 − ν) ≥ 2πg`. -/
theorem mul_coreVar_dens_le {g ν b P₀ t : ℝ} (hg : 0 < g) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 2)
    (ht : 0 < t) {x : Plane} {C : Plane → ℝ} (hT : TemplateBounds g ν b P₀ (rescale t x C))
    {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) :
    g * coreVar (dens C) φ ≤ ν / (2 * Real.pi) * ∫ y, ‖fderiv ℝ φ y‖ ^ 2 := by
  have hm : 2 * Real.pi * g ≤ mass C := by
    have h1 := hT.abs_mass_sub_le
    rw [mass_rescale ht] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : ν * (4 * Real.pi * g) ≤ 1 / 2 * (4 * Real.pi * g) :=
      mul_le_mul_of_nonneg_right hν (by positivity)
    linarith
  have hm0 : 0 < mass C := lt_of_lt_of_le (by positivity) hm
  have hI : 0 ≤ ∫ y, ‖fderiv ℝ φ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h := mass_mul_coreVar_dens_le ht hT hφ
  have hgm : g / mass C ≤ 1 / (2 * Real.pi) := by
    rw [div_le_div_iff₀ hm0 (by positivity)]
    linarith
  calc g * coreVar (dens C) φ = g / mass C * (mass C * coreVar (dens C) φ) := by
        field_simp
    _ ≤ g / mass C * (ν * ∫ y, ‖fderiv ℝ φ y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (div_nonneg hg.le hm0.le)
    _ ≤ 1 / (2 * Real.pi) * (ν * ∫ y, ‖fderiv ℝ φ y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hgm (mul_nonneg hν0 hI)
    _ = ν / (2 * Real.pi) * ∫ y, ‖fderiv ℝ φ y‖ ^ 2 := by ring

/-! ### The source term -/

/-- The unions of disks of a finite family have finite measure. -/
theorem volume_siteDisks_lt_top {ι : Type*} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ)
    (L : ℝ) : volume (siteDisks s x a L) < ⊤ :=
  ((Bornology.isBounded_biUnion_finset s).2 fun _ _ => isBounded_ball).measure_lt_top

theorem exp_neg_mul_dist_le_one {κ : ℝ} (hκ : 0 < κ) (C : ℝ) (hC : 0 ≤ C) (y z : Plane) :
    Real.exp (-(C * κ * dist y z)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by
    have := mul_nonneg (mul_nonneg hC hκ.le) (dist_nonneg (x := y) (y := z))
    linarith)

theorem integrableOn_exp_neg_mul_dist {κ : ℝ} (hκ : 0 < κ) (C : ℝ) (hC : 0 ≤ C) (z : Plane)
    {S : Set Plane} (hS : volume S ≠ ⊤) :
    IntegrableOn (fun y => Real.exp (-(C * κ * dist y z))) S := by
  refine Measure.integrableOn_of_bounded hS (by fun_prop) (M := 1) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_dist_le_one hκ C hC y z

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem sourceErr_nonneg (κ : ℝ) (cc : ι → ℝ) : 0 ≤ cfg.sourceErr g κ cc :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (setIntegral_nonneg (measurableSet_siteDisks _ _ _ _) fun _ _ => (Real.exp_pos _).le)

/-- Cauchy–Schwarz with the packing of the active centers: if
`|s| ≤ κ² e^{-1/(3g)} Σ_active |c_i| e^{-100κ|y − x_i|}`, then
`s² ≤ κ⁴ e^{-2/(3g)} P Σ_active c_i² e^{-80κ|y − x_i|}`. -/
theorem sq_le_of_abs_le_src {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {κ : ℝ} (hκ : 0 < κ) (cc : ι → ℝ) (y : Plane)
    {s : ℝ} (hs : |s| ≤ κ ^ 2 * Real.exp (-(1 / (3 * g))) *
      ∑ i ∈ cfg.active g κ, |cc i| * Real.exp (-(100 * κ * dist y (cfg.x i)))) :
    s ^ 2 ≤ κ ^ 4 * Real.exp (-(2 / (3 * g))) * packE *
      ∑ i ∈ cfg.active g κ, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i))) := by
  set A := cfg.active g κ
  set w : ι → ℝ := fun i => Real.exp (-(50 * κ * dist y (cfg.x i)))
  have hd : ∀ i, 0 ≤ κ * dist y (cfg.x i) := fun i => mul_nonneg hκ.le dist_nonneg
  have hw2 : ∀ i, w i ^ 2 = Real.exp (-(100 * κ * dist y (cfg.x i))) := fun i => by
    simp only [w]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => |cc i| * w i) w
  have e1 : ∑ i ∈ A, |cc i| * w i * w i =
      ∑ i ∈ A, |cc i| * Real.exp (-(100 * κ * dist y (cfg.x i))) :=
    Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← sq, hw2]
  have e2 : ∑ i ∈ A, (|cc i| * w i) ^ 2 =
      ∑ i ∈ A, cc i ^ 2 * Real.exp (-(100 * κ * dist y (cfg.x i))) :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs, hw2]
  have e3 : ∑ i ∈ A, w i ^ 2 ≤ packE := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      (cfg.sum_active_exp_le hg hg1 hc hb hh hκ y)
    rw [hw2]
    exact Real.exp_le_exp.2 (by linarith [hd i])
  have e4 : ∑ i ∈ A, cc i ^ 2 * Real.exp (-(100 * κ * dist y (cfg.x i))) ≤
      ∑ i ∈ A, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i))) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hd i])) (sq_nonneg _)
  rw [e1, e2] at hCS
  set S := ∑ i ∈ A, |cc i| * Real.exp (-(100 * κ * dist y (cfg.x i)))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hT0 : 0 ≤ ∑ i ∈ A, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i))) :=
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
  have hS2 : S ^ 2 ≤ (∑ i ∈ A, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i)))) * packE :=
    hCS.trans (mul_le_mul e4 e3 hW0 hT0)
  calc s ^ 2 ≤ (κ ^ 2 * Real.exp (-(1 / (3 * g))) * S) ^ 2 := hs2
    _ = κ ^ 4 * Real.exp (-(2 / (3 * g))) * S ^ 2 := by rw [← hexp]; ring
    _ ≤ κ ^ 4 * Real.exp (-(2 / (3 * g))) *
          ((∑ i ∈ A, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i)))) * packE) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = κ ^ 4 * Real.exp (-(2 / (3 * g))) * packE *
          ∑ i ∈ A, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i))) := by ring

/-- **The source term** (paper, lines 1266–1269): for
`|s| ≤ κ² e^{-1/(3g)} Σ_active |c_i| e^{-100κ|y − x_i|}` on the fast unit disks `U` and
`k ≥ κ/2`, `s²` is integrable on `U` and `k⁻² ∫_U s² ≤ 4 P e^{-2/(3g)} 𝒯`. -/
theorem integral_src_sq_le {c β ν c₀ : ℝ} (hg : 0 < g) (hg1 : g < 1) (hc : 0 < c)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) {κ k : ℝ} (hκ : 0 < κ) (hk : κ / 2 ≤ k)
    {src : Plane → ℝ} (cc : ι → ℝ) (hsrcm : Measurable src)
    (hsrc : ∀ y ∈ siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1, |src y| ≤
        κ ^ 2 * Real.exp (-(1 / (3 * g))) *
          ∑ i ∈ cfg.active g κ, |cc i| * Real.exp (-(100 * κ * dist y (cfg.x i)))) :
    IntegrableOn (fun y => src y ^ 2) (siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1) ∧
    (∫ y in siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1, src y ^ 2) / k ^ 2 ≤
      4 * packE * Real.exp (-(2 / (3 * g))) * cfg.sourceErr g κ cc := by
  set U := siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1
  set Ω := siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 20
  set A := cfg.active g κ
  have hUm : MeasurableSet U := measurableSet_siteDisks _ _ _ _
  have hΩfin : volume Ω ≠ ⊤ := (volume_siteDisks_lt_top _ _ _ _).ne
  have hUΩ : U ⊆ Ω :=
    siteDisks_mono _ _ (fun j hj => cfg.pl_pos_of_mem_fast hg hj) (by norm_num)
  set K₀ := κ ^ 4 * Real.exp (-(2 / (3 * g))) * packE
  have hK₀ : 0 ≤ K₀ := by have := packE_pos; positivity
  set F : Plane → ℝ := fun y =>
    K₀ * ∑ i ∈ A, cc i ^ 2 * Real.exp (-(80 * κ * dist y (cfg.x i)))
  have hGi : ∀ i, IntegrableOn (fun y => Real.exp (-(80 * κ * dist y (cfg.x i)))) Ω :=
    fun i => integrableOn_exp_neg_mul_dist hκ 80 (by norm_num) (cfg.x i) hΩfin
  have hFint : IntegrableOn F Ω :=
    (integrable_finsetSum _ fun i _ => (hGi i).const_mul (cc i ^ 2)).const_mul K₀
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    mul_nonneg hK₀ (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hle : ∀ y ∈ U, src y ^ 2 ≤ F y := fun y hy =>
    cfg.sq_le_of_abs_le_src hg hg1 hc hb hh hκ cc y (hsrc y hy)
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
  have h3 : ∫ y in Ω, F y = κ ^ 2 * Real.exp (-(2 / (3 * g))) * packE * cfg.sourceErr g κ cc := by
    simp only [F]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hGi i).const_mul (cc i ^ 2)]
    simp only [integral_const_mul, Config.sourceErr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [K₀]
    ring
  have hk0 : 0 < k := by linarith
  have hk2 : κ ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hT0 := cfg.sourceErr_nonneg (g := g) κ cc
  rw [div_le_iff₀ (by positivity)]
  calc ∫ y in U, src y ^ 2 ≤ κ ^ 2 * Real.exp (-(2 / (3 * g))) * packE * cfg.sourceErr g κ cc :=
        (h1.trans h2).trans h3.le
    _ = κ ^ 2 * (Real.exp (-(2 / (3 * g))) * packE * cfg.sourceErr g κ cc) := by ring
    _ ≤ 4 * k ^ 2 * (Real.exp (-(2 / (3 * g))) * packE * cfg.sourceErr g κ cc) :=
        mul_le_mul_of_nonneg_right hk2 (by have := packE_pos; positivity)
    _ = 4 * packE * Real.exp (-(2 / (3 * g))) * cfg.sourceErr g κ cc * k ^ 2 := by ring

end Config

/-! ### (variance) for configurations -/

/-- **(variance)** for configurations from (variance) for families of fast sites (paper,
lines 1250–1270). -/
theorem variance_of_variance_sites (h : VarianceSitesStatement) : VarianceStatement := by
  obtain ⟨M, hM, hFS⟩ := Config.fastSites
  intro c β hc hβ ε hε
  obtain ⟨ν₁, hν₁, cV, hcV, hV⟩ := h (β / 2) (by positivity) M hM.le ε hε
  refine ⟨min (1 / 2) (2 * Real.pi * ν₁), by positivity, min cV (1 / 2), by positivity, ?_⟩
  have hP := packE_pos
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      Real.exp (-(1 / 6 * g ^ (-1 : ℝ))) ≤ (4 * packE * ε)⁻¹ * g ^ (0 : ℝ) :=
    Selection.eventually_exp_neg_le one_pos (by norm_num) (by positivity)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hFS c β hc hβ, hV, hsmall] with g (hg : 0 < g) hg1 hFSg hVg hsm
  intro ν c₀ hν hνle ι _ cfg hb hh κ k hκ hk src cc hsrcm hsrc u v hweak
  have hν2 : ν ≤ 1 / 2 := hνle.trans (min_le_left _ _)
  have hνν : ν / (2 * Real.pi) ≤ ν₁ := by
    rw [div_le_iff₀ (by positivity)]
    have := hνle.trans (min_le_right _ _)
    linarith
  obtain ⟨hfs, -⟩ := hFSg ν c₀ hν hν2 ι cfg hb hh κ
  have hneutral : ∀ j ∈ cfg.fast g κ, ∀ φ ∈ testFunctions,
      g * coreVar (dens (cfg.C g j)) φ ≤ ν / (2 * Real.pi) * ∫ y, ‖fderiv ℝ φ y‖ ^ 2 :=
    fun j _ φ hφ => mul_coreVar_dens_le hg hν.le hν2 (hb.t_pos j) (hh.template j) hφ
  have hk0 : 0 < k := by linarith
  obtain ⟨hint, hsrcle⟩ := cfg.integral_src_sq_le hg hg1.2 hc hb hh hκ hk cc hsrcm hsrc
  have key := hVg (ν / (2 * Real.pi)) hνν (cfg.fast g κ) cfg.x (cfg.pl g)
    (fun j => dens (cfg.C g j)) hfs hneutral k hk0 src hsrcm hint u v hweak
  set A := ∫ y in siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 20,
    ‖(grad u : Plane → Plane) y‖ ^ 2
  set B := ∑ j ∈ cfg.fast g κ, coreMean (dens (cfg.C g j)) (u - v) ^ 2
  set T := cfg.sourceErr g κ cc
  set I := (∫ y in siteDisks (cfg.fast g κ) cfg.x (cfg.pl g) 1, src y ^ 2) / k ^ 2
  set c' := min cV (1 / 2)
  have hA : 0 ≤ A := setIntegral_nonneg (measurableSet_siteDisks _ _ _ _) fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := cfg.sourceErr_nonneg κ cc
  have h1 : Real.exp (-(cV / g)) ≤ Real.exp (-(c' / g)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hg.le))
  have h2 : Real.exp (-(1 / 2 / g)) ≤ Real.exp (-(c' / g)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hg.le))
  have hsm' : Real.exp (-(1 / 6 / g)) ≤ (4 * packE * ε)⁻¹ := by
    rw [Real.rpow_neg_one, Real.rpow_zero, mul_one, ← div_eq_mul_inv] at hsm
    exact hsm
  have hsplit : Real.exp (-(2 / (3 * g))) = Real.exp (-(1 / 6 / g)) * Real.exp (-(1 / 2 / g)) := by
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
  calc g * ∑ j ∈ cfg.fast g κ, coreVar (dens (cfg.C g j)) (toL2 (u - v))
      ≤ ε * (‖grad v‖ ^ 2 + I) + Real.exp (-(cV / g)) * (A + B) := key
    _ = ε * ‖grad v‖ ^ 2 + ε * I + Real.exp (-(cV / g)) * (A + B) := by ring
    _ ≤ ε * ‖grad v‖ ^ 2 + Real.exp (-(c' / g)) * T + Real.exp (-(c' / g)) * (A + B) := by
        gcongr
    _ = ε * ‖grad v‖ ^ 2 + Real.exp (-(c' / g)) * (A + B + T) := by ring

end LTSmallExp.Comparison
