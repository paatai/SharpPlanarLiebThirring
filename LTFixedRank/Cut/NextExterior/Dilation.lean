import LTFixedRank.Screen.Joining
import LTFixedRank.Selection.Cells

/-!
# Dilation covariance of the background resolvent kernel

For `k > 0` the potential `rescale k 0 W = k⁻² W(·/k)` at momentum `u/k` has the resolvent kernel
`Γ'(x, y) = Γ_u^W(x/k, y/k)` (a.e.). The proof conjugates the Birman–Schwinger formula
`Γ = G_u + ⟪√W G_u(x - ·), (1 - B_W(u))⁻¹ √W G_u(· - y)⟫` by the unitary
`U f = k⁻¹ f(·/k)` of `L²(ℝ²)`: `U` maps `√W G_u(x/k - ·)` to `√W' G_{u/k}(x - ·)` and conjugates
`B_W(u)` to `B_{W'}(u/k)`. Consequence: `(screenout)` is invariant under the change of units
(`screenOut_rescale`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Dilation

variable {k : ℝ}

/-- `∫⁻ g(z/k) dz = k² ∫⁻ g`, without measurability of `g`. -/
theorem lintegral_inv_smul (hk : 0 < k) (g : Plane → ℝ≥0∞) :
    ∫⁻ z, g (k⁻¹ • z) = ENNReal.ofReal (k ^ 2) * ∫⁻ z, g z := by
  set e : Plane ≃ᵐ Plane := MeasurableEquiv.smul₀ k⁻¹ (inv_ne_zero hk.ne')
  have hmap : Measure.map e (volume : Measure Plane) = ENNReal.ofReal (k ^ 2) • volume := by
    have h1 : (e : Plane → Plane) = fun x => k⁻¹ • x := rfl
    rw [h1, Measure.map_addHaar_smul (volume : Measure Plane) (inv_ne_zero hk.ne'), finrank_plane,
      inv_pow, inv_inv, abs_of_pos (by positivity)]
  have h := lintegral_map_equiv g e (μ := volume)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

theorem qmp_inv_smul (hk : 0 < k) :
    QuasiMeasurePreserving (fun z : Plane => k⁻¹ • z) volume volume :=
  Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hk.ne')

/-- `U f = k⁻¹ f(·/k)` on functions. -/
def dilF (k : ℝ) (f : Plane → ℝ) : Plane → ℝ := fun z => k⁻¹ * f (k⁻¹ • z)

theorem dilF_ae_congr (hk : 0 < k) {f g : Plane → ℝ} (h : f =ᵐ[volume] g) :
    dilF k f =ᵐ[volume] dilF k g := by
  filter_upwards [(qmp_inv_smul hk).ae_eq_comp h] with z hz
  simp only [dilF, Function.comp] at hz ⊢
  rw [hz]

theorem dilF_dilF_inv (hk : 0 < k) (f : Plane → ℝ) : dilF k⁻¹ (dilF k f) = f := by
  ext z
  simp only [dilF, inv_inv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  field_simp

theorem dilF_inv_dilF (hk : 0 < k) (f : Plane → ℝ) : dilF k (dilF k⁻¹ f) = f := by
  have := dilF_dilF_inv (inv_pos.2 hk) f
  rwa [inv_inv] at this

theorem eLpNorm_dilF (hk : 0 < k) {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (dilF k f) 2 volume = eLpNorm f 2 volume := by
  have hd : AEStronglyMeasurable (dilF k f) volume :=
    (hf.comp_quasiMeasurePreserving (qmp_inv_smul hk)).const_mul _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hd,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  congr 1
  have e : ∀ z, ‖dilF k f z‖ₑ ^ (2 : ℝ≥0∞).toReal =
      ENNReal.ofReal (k⁻¹ ^ 2) * (fun y => ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal) (k⁻¹ • z) := by
    intro z
    simp only [dilF, eNorm_mul, ENNReal.toReal_ofNat]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hk),
      ENNReal.ofReal_rpow_of_nonneg (inv_pos.2 hk).le (by norm_num)]
    norm_num
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_inv_smul hk (fun y => ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show k⁻¹ ^ 2 * k ^ 2 = 1 by field_simp,
    ENNReal.ofReal_one, one_mul]

theorem memLp_dilF (hk : 0 < k) {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    MemLp (dilF k f) 2 volume := by
  rw [memLp_iff, eLpNorm_dilF hk hf.aestronglyMeasurable]; exact hf

/-- The unitary `U f = k⁻¹ f(·/k)` on `L²`. -/
def dilL2 (hk : 0 < k) : L2 →ₗᵢ[ℝ] L2 where
  toFun f := (memLp_dilF hk (Lp.memLp f)).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_dilF hk (Lp.memLp (f + g))),
      MemLp.coeFn_toLp (memLp_dilF hk (Lp.memLp f)), MemLp.coeFn_toLp (memLp_dilF hk (Lp.memLp g)),
      Lp.coeFn_add ((memLp_dilF hk (Lp.memLp f)).toLp _) ((memLp_dilF hk (Lp.memLp g)).toLp _),
      dilF_ae_congr hk (Lp.coeFn_add f g)] with z h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5]
    simp only [dilF, Pi.add_apply]; ring
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_dilF hk (Lp.memLp (c • f))),
      MemLp.coeFn_toLp (memLp_dilF hk (Lp.memLp f)),
      Lp.coeFn_smul c ((memLp_dilF hk (Lp.memLp f)).toLp _),
      dilF_ae_congr hk (Lp.coeFn_smul c f)] with z h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4]
    simp only [dilF, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' f := by
    show ‖(memLp_dilF hk (Lp.memLp f)).toLp (dilF k f)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_dilF hk (Lp.aestronglyMeasurable f), Lp.norm_def]

theorem coeFn_dilL2 (hk : 0 < k) (f : L2) : (dilL2 hk f : Plane → ℝ) =ᵐ[volume] dilF k f :=
  MemLp.coeFn_toLp (memLp_dilF hk (Lp.memLp f))

theorem dilL2_toLp (hk : 0 < k) {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    dilL2 hk (hf.toLp f) = (memLp_dilF hk hf).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilL2 hk (hf.toLp f), MemLp.coeFn_toLp (memLp_dilF hk hf),
    dilF_ae_congr hk (MemLp.coeFn_toLp hf)] with z h1 h2 h3
  rw [h1, h2, h3]

theorem dilL2_inv_dilL2 (hk : 0 < k) (f : L2) : dilL2 (inv_pos.2 hk) (dilL2 hk f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilL2 (inv_pos.2 hk) (dilL2 hk f),
    dilF_ae_congr (inv_pos.2 hk) (coeFn_dilL2 hk f)] with z h1 h2
  rw [h1, h2, dilF_dilF_inv hk]

theorem dilL2_dilL2_inv (hk : 0 < k) (f : L2) : dilL2 hk (dilL2 (inv_pos.2 hk) f) = f := by
  have := dilL2_inv_dilL2 (inv_pos.2 hk) f
  simp only [inv_inv] at this
  convert this using 2

/-- `U` as a linear isometry equivalence. -/
def dilEquiv (hk : 0 < k) : L2 ≃ₗᵢ[ℝ] L2 :=
  { dilL2 hk with
    invFun := dilL2 (inv_pos.2 hk)
    left_inv := dilL2_inv_dilL2 hk
    right_inv := dilL2_dilL2_inv hk }

/-! ### The Birman–Schwinger objects under dilation -/

theorem sqrt_rescale (hk : 0 < k) {W : Plane → ℝ} (hW0 : ∀ x, 0 ≤ W x) (z : Plane) :
    Real.sqrt (rescale k 0 W z) = k⁻¹ * Real.sqrt (W (k⁻¹ • z)) := by
  simp only [rescale, zero_add]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.2 hk).le]

theorem freeKernel_div (hk : 0 < k) (u : ℝ) (x y : Plane) :
    freeKernel (u / k) (x - y) = freeKernel u (k⁻¹ • x - k⁻¹ • y) := by
  simp only [freeKernel, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk)]
  congr 2; field_simp

theorem sqrtWG_fun_rescale (hk : 0 < k) {W : Plane → ℝ} (hW0 : ∀ x, 0 ≤ W x) (u : ℝ) (x : Plane) :
    (fun z => Real.sqrt (rescale k 0 W z) * freeKernel (u / k) (x - z)) =
      dilF k (fun z => Real.sqrt (W z) * freeKernel u (k⁻¹ • x - z)) := by
  ext z
  simp only [dilF, sqrt_rescale hk hW0, freeKernel_div hk]
  ring

theorem sqrtWG_rescale (hk : 0 < k) {W : Plane → ℝ} (hW0 : ∀ x, 0 ≤ W x) (u : ℝ) (x : Plane) :
    sqrtWG (rescale k 0 W) (u / k) x = dilL2 hk (sqrtWG W u (k⁻¹ • x)) := by
  unfold sqrtWG
  rw [sqrtWG_fun_rescale hk hW0]
  by_cases h : MemLp (fun z => Real.sqrt (W z) * freeKernel u (k⁻¹ • x - z)) 2
  · rw [dif_pos (memLp_dilF hk h), dif_pos h, dilL2_toLp hk h]
  · have h' : ¬ MemLp (dilF k (fun z => Real.sqrt (W z) * freeKernel u (k⁻¹ • x - z))) 2 := by
      intro h2
      have := memLp_dilF (inv_pos.2 hk) h2
      rw [dilF_dilF_inv hk] at this
      exact h this
    rw [dif_neg h', dif_neg h, map_zero]

theorem bsMul_rescale_apply (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) (g : L2) :
    bsMul (rescale k 0 W) (u / k) (dilL2 hk g) = dilL2 hk (bsMul W u g) := by
  have hW'm : Measurable (rescale k 0 W) := by
    unfold rescale
    exact measurable_const.mul (hWm.comp (measurable_const.add (measurable_const_smul _)))
  have hW'0 : ∀ x, 0 ≤ rescale k 0 W x := fun x => by
    unfold rescale; exact mul_nonneg (sq_nonneg _) (hW0 _)
  have hW'p := Cells.memLp_rescale hγ hk 0 hWm hW0 hWp
  have hB' := Cells.isBoundedKernel_bsKernel hγ hW'm hW'0 hW'p (div_pos hu hk)
  have hB := Cells.isBoundedKernel_bsKernel hγ hWm hW0 hWp hu
  refine Lp.ext ?_
  have h1 := kernelOp_ae_eq hB' (dilL2 hk g)
  rw [kernelApply_congr (coeFn_dilL2 hk g)] at h1
  filter_upwards [h1, coeFn_dilL2 hk (bsMul W u g), dilF_ae_congr hk (kernelOp_ae_eq hB g)]
    with x hx1 hx2 hx3
  change (kernelOp volume (bsKernel (rescale k 0 W) (u / k)) (dilL2 hk g)) x = _
  rw [hx1, hx2]
  change _ = dilF k (kernelOp volume (bsKernel W u) g) x
  rw [hx3]
  simp only [kernelApply, dilF, bsKernel]
  set F : Plane → ℝ := fun y' => k⁻¹ * Real.sqrt (W (k⁻¹ • x)) * freeKernel u (k⁻¹ • x - y') *
    (k⁻¹ * Real.sqrt (W y')) * (k⁻¹ * g y')
  have hF : ∀ y, Real.sqrt (rescale k 0 W x) * freeKernel (u / k) (x - y) *
      Real.sqrt (rescale k 0 W y) * (k⁻¹ * g (k⁻¹ • y)) = F (0 + k⁻¹ • y) := fun y => by
    simp only [F, zero_add, sqrt_rescale hk hW0, freeKernel_div hk]
  simp_rw [hF]
  rw [Cells.integral_comp_affine hk 0 F]
  simp only [F]
  rw [show (fun y' => k⁻¹ * Real.sqrt (W (k⁻¹ • x)) * freeKernel u (k⁻¹ • x - y') *
      (k⁻¹ * Real.sqrt (W y')) * (k⁻¹ * g y')) = fun y' => (k⁻¹ * k⁻¹ * k⁻¹) *
      (Real.sqrt (W (k⁻¹ • x)) * freeKernel u (k⁻¹ • x - y') * Real.sqrt (W y') * g y') by
    ext y'; ring, integral_const_mul]
  field_simp

/-- The conjugation `T ↦ U T U⁻¹`. -/
def conjU (hk : 0 < k) := (dilEquiv hk).toContinuousLinearEquiv.conjContinuousAlgEquiv

theorem conjU_apply (hk : 0 < k) (T : L2 →L[ℝ] L2) (f : L2) :
    conjU hk T f = dilL2 hk (T (dilL2 (inv_pos.2 hk) f)) := rfl

theorem bsMul_rescale (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) :
    bsMul (rescale k 0 W) (u / k) = conjU hk (bsMul W u) := by
  ext1 f
  rw [conjU_apply, ← bsMul_rescale_apply hk hγ hWm hW0 hWp hu, dilL2_dilL2_inv]

theorem bsInv_rescale (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) :
    bsInv (rescale k 0 W) (u / k) = conjU hk (bsInv W u) := by
  unfold bsInv
  have h1 : 1 - conjU hk (bsMul W u) = conjU hk (1 - bsMul W u) := by rw [map_sub, map_one]
  rw [bsMul_rescale hk hγ hWm hW0 hWp hu, h1, map_ringInverse]

/-- The Birman–Schwinger matrix element is dilation invariant. -/
theorem inner_bsInv_rescale (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u)
    (x y : Plane) :
    ⟪sqrtWG (rescale k 0 W) (u / k) x,
        bsInv (rescale k 0 W) (u / k) (sqrtWG (rescale k 0 W) (u / k) y)⟫_ℝ =
      ⟪sqrtWG W u (k⁻¹ • x), bsInv W u (sqrtWG W u (k⁻¹ • y))⟫_ℝ := by
  rw [bsInv_rescale hk hγ hWm hW0 hWp hu, sqrtWG_rescale hk hW0, sqrtWG_rescale hk hW0, conjU_apply,
    dilL2_inv_dilL2]
  exact (dilEquiv hk).inner_map_map _ _

/-! ### The resolvent kernel and `(screenout)` under dilation -/

theorem noEigenAt_rescale (hk : 0 < k) {W : Plane → ℝ} {u : ℝ} (h : NoEigenAt W u) :
    NoEigenAt (rescale k 0 W) (u / k) := by
  intro j hj heq
  apply h j hj
  rw [Cells.kSq_rescale hk] at heq
  have : ENNReal.ofReal (k ^ 2) * (ENNReal.ofReal (k⁻¹ ^ 2) * kSq W j) =
      ENNReal.ofReal (k ^ 2) * ENNReal.ofReal ((u / k) ^ 2) := by rw [heq]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show k ^ 2 * k⁻¹ ^ 2 = 1 by field_simp,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at this
  rw [this]; congr 1; field_simp

theorem qmp_prod_inv_smul (hk : 0 < k) :
    QuasiMeasurePreserving (Prod.map (fun z : Plane => k⁻¹ • z) (fun z : Plane => k⁻¹ • z))
      (volume.prod volume) (volume.prod volume) :=
  (qmp_inv_smul hk).prodMap (qmp_inv_smul hk)

theorem integrable_rescale (hk : 0 < k) {W : Plane → ℝ} (hW1 : Integrable W) :
    Integrable (rescale k 0 W) := by
  unfold rescale
  simpa only [zero_add] using (hW1.comp_smul (inv_ne_zero hk.ne')).const_mul (k⁻¹ ^ 2)

/-- Dilation covariance of the resolvent kernel. -/
theorem resolventKernel_rescale (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel (rescale k 0 W) (u / k) p.1 p.2 =
        resolventKernel W u (k⁻¹ • p.1) (k⁻¹ • p.2) := by
  have hW'm : Measurable (rescale k 0 W) := by
    unfold rescale
    exact measurable_const.mul (hWm.comp (measurable_const.add (measurable_const_smul _)))
  have hW'0 : ∀ x, 0 ≤ rescale k 0 W x := fun x => by
    unfold rescale; exact mul_nonneg (sq_nonneg _) (hW0 _)
  have h' := resolventKernel_eq_bsInv hγ (Cells.memLp_rescale hγ hk 0 hWm hW0 hWp)
    (integrable_rescale hk hW1) hW'm hW'0 (div_pos hu hk) (noEigenAt_rescale hk hgap)
  have h := (qmp_prod_inv_smul hk).ae (resolventKernel_eq_bsInv hγ hWp hW1 hWm hW0 hu hgap)
  filter_upwards [h, h'] with p hp hp'
  simp only [Prod.map_fst, Prod.map_snd] at hp
  rw [hp', hp, inner_bsInv_rescale hk hγ hWm hW0 hWp hu, freeKernel_div hk]

theorem poleSum_rescale (hk : 0 < k) {m : ℕ} (u : ℝ) (X : Fin m → Plane) (τ : Fin m → ℝ)
    (x y : Plane) :
    poleSum (u / k) (fun l => k • X l) τ x y = poleSum u X τ (k⁻¹ • x) (k⁻¹ • y) := by
  unfold poleSum
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ∀ z : Plane, u / k * ‖z - k • X l‖ = u * ‖k⁻¹ • z - X l‖ := fun z => by
    rw [show k⁻¹ • z - X l = k⁻¹ • (z - k • X l) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hk)]
    field_simp
  rw [e, e]

theorem besselK0_rescale (hk : 0 < k) (u : ℝ) (x y : Plane) :
    besselK0 (u / k * ‖x - y‖) = besselK0 (u * ‖k⁻¹ • x - k⁻¹ • y‖) := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk)]
  congr 1; field_simp

/-- `(screenout)` in new units: dilating the background by `k` and the testing momentum by `1/k`
keeps the exterior kernel bounds, with the exterior, the poles and the depths transported. -/
theorem screenOut_rescale (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt W u) {Ω : Set Plane} {m : ℕ}
    {X : Fin m → Plane} {τ : Fin m → ℝ} {c C : ℝ}
    (h : ScreenOut (resolventKernel W u) u Ω X τ c C) :
    ScreenOut (resolventKernel (rescale k 0 W) (u / k)) (u / k) {x | k⁻¹ • x ∈ Ω}
      (fun l => k • X l) τ c C := by
  have h1 := (qmp_prod_inv_smul hk).ae h
  filter_upwards [h1, resolventKernel_rescale hk hγ hWp hW1 hWm hW0 hu hgap] with p hp hΓ
    hx hy
  simp only [Prod.map_fst, Prod.map_snd] at hp
  obtain ⟨a1, a2, a3, a4⟩ := hp hx hy
  rw [hΓ, besselK0_rescale hk, poleSum_rescale hk]
  exact ⟨a1, a2, a3, a4⟩

end Dilation

end LTFixedRank
