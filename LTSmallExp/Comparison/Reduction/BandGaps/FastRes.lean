import LTSmallExp.Comparison.Reduction.BandData

/-!
# The resolvent of the fast weight at real momentum

For a measurable bounded weight `q ≥ 0` and a real momentum `k = e^x > 0`, the real resolvent
`G_{k,q} = (−Δ + k² + q)⁻¹` on `L²` (`fastResR`, the Lax–Milgram solution of `respForm k q`)
is the restriction of `fastResC q (e^{2x}) = G − G√q(1 + √qG√q)⁻¹√qG` to real functions; it is
symmetric, satisfies the resolvent identity `G (q G_{k,q} φ) = G φ − G_{k,q} φ`, and
`E_{k,q}(G φ) = ⟪φ, G φ⟫ − ⟪φ, G_{k,q} φ⟫`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.FastRes

open LTFixedRank (L2 L2C H1 toL2 complexL2)

/-- The real resolvent `G_{k,q} φ = (−Δ + k² + q)⁻¹ φ`, the solution of
`⟪∇v, ∇w⟫ + k²⟪v, w⟫ + ∫ q v w = ⟪φ, w⟫` for all `w ∈ H¹`. -/
def fastResR (k : ℝ) (q : Plane → ℝ) (φ : L2) : L2 :=
  toL2 (formSolve (respForm k q) ((innerSL ℝ φ).comp toL2))

/-! ### Multiplication operators -/

/-- For a measurable bounded `T`, `bddMulL2 T` is the multiplication operator `mulL2 T`. -/
theorem bddMulL2_eq_mulL2 {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b) :
    bddMulL2 T = LTFixedRank.mulL2 T hTm hTb := by
  have h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b := ⟨hTm, b, hTb⟩
  ext1 f
  refine Lp.ext ?_
  rw [bddMulL2, dite_eq_left h]
  filter_upwards [LTFixedRank.coeFn_mulL2 h.1 h.2.choose_spec f,
    LTFixedRank.coeFn_mulL2 hTm hTb f] with y h1 h2
  rw [h1, h2]

/-- `bddMulL2 T f = T f` a.e. for a measurable bounded `T`. -/
theorem coeFn_bddMulL2 {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b)
    (f : L2) : (bddMulL2 T f : Plane → ℝ) =ᵐ[volume] fun y => T y * f y := by
  rw [bddMulL2_eq_mulL2 hTm hTb]
  exact LTFixedRank.coeFn_mulL2 hTm hTb f

/-- `⟪T f, g⟫ = ∫ T f g`. -/
theorem inner_bddMulL2 {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b)
    (f g : L2) : ⟪bddMulL2 T f, g⟫_ℝ = ∫ y, T y * f y * g y := by
  rw [bddMulL2_eq_mulL2 hTm hTb]
  exact LTFixedRank.inner_mulL2 hTm hTb f g

/-- Multiplication by a bounded real function is symmetric. -/
theorem inner_bddMulL2_comm {T : Plane → ℝ} {b : ℝ} (hTm : Measurable T) (hTb : ∀ y, |T y| ≤ b)
    (f g : L2) : ⟪bddMulL2 T f, g⟫_ℝ = ⟪f, bddMulL2 T g⟫_ℝ := by
  rw [bddMulL2_eq_mulL2 hTm hTb]
  exact ElimMul.inner_mulL2_left hTm hTb f g

/-- `T (S f) = (T S) f` for measurable bounded `T, S`. -/
theorem bddMulL2_bddMulL2 {T S : Plane → ℝ} {b c : ℝ} (hTm : Measurable T)
    (hTb : ∀ y, |T y| ≤ b) (hSm : Measurable S) (hSb : ∀ y, |S y| ≤ c) (f : L2) :
    bddMulL2 T (bddMulL2 S f) = bddMulL2 (fun y => T y * S y) f := by
  have hTS : ∀ y, |T y * S y| ≤ b * c := fun y => by
    rw [abs_mul]
    exact mul_le_mul (hTb y) (hSb y) (abs_nonneg _) ((abs_nonneg _).trans (hTb y))
  refine Lp.ext ?_
  filter_upwards [coeFn_bddMulL2 hTm hTb (bddMulL2 S f), coeFn_bddMulL2 hSm hSb f,
    coeFn_bddMulL2 (T := fun y => T y * S y) (hTm.mul hSm) hTS f] with y h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

/-- `|√W| ≤ √B` for `W ≤ B`. -/
theorem abs_sqrt_le_of_le {W : Plane → ℝ} {B : ℝ} (hWB : ∀ y, W y ≤ B) (y : Plane) :
    |Real.sqrt (W y)| ≤ Real.sqrt B := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hWB y)

/-- A measurable bounded weight is form bounded: `|∫ q f g| ≤ B ‖f‖ ‖g‖` for `|q| ≤ B`. -/
theorem formBounded_of_bdd {q : Plane → ℝ} {B : ℝ} (hqm : Measurable q) (hqb : ∀ y, |q y| ≤ B) :
    LTFixedRank.FormBounded q := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hqb 0)
  refine ⟨fun f g => ?_, B, fun f g => ?_⟩
  · refine ((Lp.memLp (bddMulL2 q (toL2 f))).integrable_mul (Lp.memLp (toL2 g))).congr ?_
    filter_upwards [coeFn_bddMulL2 hqm hqb (toL2 f)] with y hy
    simp only [Pi.mul_apply, hy]
  · rw [← inner_bddMulL2 hqm hqb]
    have hn : ‖bddMulL2 q (toL2 f)‖ ≤ B * ‖toL2 f‖ := by
      rw [bddMulL2_eq_mulL2 hqm hqb]
      exact ((LTFixedRank.mulL2 q hqm hqb).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (LTFixedRank.norm_mulL2_le hqm hqb hB) (norm_nonneg _))
    calc |⟪bddMulL2 q (toL2 f), toL2 g⟫_ℝ| ≤ ‖bddMulL2 q (toL2 f)‖ * ‖toL2 g‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ B * ‖toL2 f‖ * ‖toL2 g‖ := by gcongr
      _ ≤ B * ‖f‖ * ‖g‖ := by
          gcongr
          · exact LTFixedRank.norm_toL2_le f
          · exact LTFixedRank.norm_toL2_le g

/-- A measurable weight `0 ≤ q ≤ B` is form bounded. -/
theorem formBounded_of_nonneg {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : ∃ B, ∀ y, q y ≤ B) : LTFixedRank.FormBounded q := by
  obtain ⟨B, hB⟩ := hqb
  exact formBounded_of_bdd hqm fun y => by rw [abs_of_nonneg (hq0 y)]; exact hB y

/-! ### The free resolvent -/

/-- `G_k = (−Δ + k²)⁻¹` is the weak solution operator of `−Δ + k²` for `k > 0`. -/
theorem solvesWeak_resolvent_zero {k : ℝ} (hk : 0 < k) :
    LTFixedRank.SolvesWeak 0 k (LTFixedRank.resolvent 0 k) := fun g => by
  obtain ⟨w, hw, hweak⟩ := ElimMul.resolvent_zero_spec hk g
  exact ⟨w, hw, fun v => by rw [LTFixedRank.Repulsive.formV_zero, sub_zero]; exact hweak v⟩

/-- `G_k` is symmetric. -/
theorem inner_resolvent_comm {k : ℝ} (hk : 0 < k) (f g : L2) :
    ⟪LTFixedRank.resolvent 0 k f, g⟫_ℝ = ⟪f, LTFixedRank.resolvent 0 k g⟫_ℝ := by
  obtain ⟨wf, hwf, hf⟩ := ElimMul.resolvent_zero_spec hk f
  obtain ⟨wg, hwg, hg⟩ := ElimMul.resolvent_zero_spec hk g
  rw [← hwf, ← hwg, real_inner_comm, ← hg wf, ← hf wg, LTFixedRank.innerU_comm]

/-- `⟪f, G_k f⟫ = ‖∇w‖² + k²‖w‖² ≥ 0`, `w = G_k f`. -/
theorem inner_resolvent_self_nonneg {k : ℝ} (hk : 0 < k) (f : L2) :
    0 ≤ ⟪f, LTFixedRank.resolvent 0 k f⟫_ℝ := by
  obtain ⟨w, hw, hf⟩ := ElimMul.resolvent_zero_spec hk f
  rw [← hw, ← hf w]
  exact innerU_self_nonneg k w

/-! ### Complexification -/

/-- Multiplication by `√W` commutes with complexification. -/
theorem sqrtMulC_complexL2 {W : Plane → ℝ} (hWm : Measurable W) (hWb : ∃ B, ∀ y, W y ≤ B)
    (v : L2) :
    sqrtMulC W (complexL2 v) = complexL2 (bddMulL2 (fun y => Real.sqrt (W y)) v) := by
  obtain ⟨B, hB⟩ := hWb
  rw [sqrtMulC, ElimReal.mulL2C_ofReal_complexL2 hWm.sqrt (abs_sqrt_le_of_le hB),
    bddMulL2_eq_mulL2 hWm.sqrt (abs_sqrt_le_of_le hB)]

/-- Multiplication by a bounded real function commutes with complexification. -/
theorem mulL2C_complexL2 {q : Plane → ℝ} (hqm : Measurable q) (hqb : ∃ B, ∀ y, |q y| ≤ B)
    (v : L2) :
    mulL2C (fun y => (q y : ℂ)) (complexL2 v) = complexL2 (bddMulL2 q v) := by
  obtain ⟨B, hB⟩ := hqb
  rw [ElimReal.mulL2C_ofReal_complexL2 hqm hB, bddMulL2_eq_mulL2 hqm hB]

/-! ### The real resolvent of the fast weight -/

/-- `G_{k,q}` is symmetric. -/
theorem inner_fastResR_comm {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : ∃ B, ∀ y, q y ≤ B) {k : ℝ} (hk : 0 < k) (φ ψ : L2) :
    ⟪φ, fastResR k q ψ⟫_ℝ = ⟪ψ, fastResR k q φ⟫_ℝ := by
  have hB := isCoercive_respForm hk hq0 (formBounded_of_nonneg hqm hq0 hqb)
  have hφ := formSolve_spec hB ((innerSL ℝ φ).comp toL2)
  have hψ := formSolve_spec hB ((innerSL ℝ ψ).comp toL2)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hφ hψ
  rw [fastResR, fastResR, ← hφ, ← hψ, respForm_comm]

/-- The resolvent identity `G (q G_{k,q} φ) = G φ − G_{k,q} φ`. -/
theorem resolvent_mul_fastResR {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : ∃ B, ∀ y, q y ≤ B) {k : ℝ} (hk : 0 < k) (φ : L2) :
    LTFixedRank.resolvent 0 k (bddMulL2 q (fastResR k q φ)) =
      LTFixedRank.resolvent 0 k φ - fastResR k q φ := by
  obtain ⟨B, hB⟩ := hqb
  have hqa : ∀ y, |q y| ≤ B := fun y => by rw [abs_of_nonneg (hq0 y)]; exact hB y
  have hFB := formBounded_of_bdd hqm hqa
  have hv := formSolve_spec (isCoercive_respForm hk hq0 hFB) ((innerSL ℝ φ).comp toL2)
  set vφ := formSolve (respForm k q) ((innerSL ℝ φ).comp toL2)
  obtain ⟨w, hw, hweak⟩ := ElimMul.resolvent_zero_spec hk (bddMulL2 q (toL2 vφ))
  have key : toL2 (vφ + w) = LTFixedRank.resolvent 0 k φ := by
    refine ElimMul.resolvent_zero_eq_of_weak hk fun χ => ?_
    have h1 := hv χ
    rw [respForm_apply, LTFixedRank.formV_apply hFB, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply] at h1
    rw [map_add, add_apply, hweak χ, inner_bddMulL2 hqm hqa, h1]
  change LTFixedRank.resolvent 0 k (bddMulL2 q (toL2 vφ)) =
    LTFixedRank.resolvent 0 k φ - toL2 vφ
  rw [← key, map_add, ← hw]
  abel

/-- `E_{k,q}(G φ) = ⟪φ, G φ⟫ − ⟪φ, G_{k,q} φ⟫` (line 1556). -/
theorem respEnergy_resolvent {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : ∃ B, ∀ y, q y ≤ B) {k : ℝ} (hk : 0 < k) (φ : L2) :
    respEnergy k q (LTFixedRank.resolvent 0 k φ : Plane → ℝ) =
      ⟪φ, LTFixedRank.resolvent 0 k φ⟫_ℝ - ⟪φ, fastResR k q φ⟫_ℝ := by
  have hU : toL2 (formSolve (LTFixedRank.innerU k) ((innerSL ℝ φ).comp toL2)) =
      LTFixedRank.resolvent 0 k φ := by
    refine ElimMul.resolvent_zero_eq_of_weak hk fun v => ?_
    rw [formSolve_spec (LTFixedRank.isCoercive_innerU hk), ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
  have h := respEnergy_formSolve hk hqm hq0 (formBounded_of_nonneg hqm hq0 hqb)
    ((innerSL ℝ φ).comp toL2)
  rw [hU] at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    innerSL_apply_apply, hU]
  rfl

/-- `1 + √q G_k √q` is invertible on real `L²`: `⟪(1 + √q G_k √q) u, u⟫ ≥ ‖u‖²`. -/
theorem isUnit_one_add_sqrtMul_resolvent {q : Plane → ℝ} (hqm : Measurable q)
    (hqb : ∃ B, ∀ y, q y ≤ B) {k : ℝ} (hk : 0 < k) :
    IsUnit (1 + bddMulL2 (fun y => Real.sqrt (q y)) ∘L LTFixedRank.resolvent 0 k ∘L
      bddMulL2 (fun y => Real.sqrt (q y))) := by
  obtain ⟨B, hB⟩ := hqb
  set T : L2 →L[ℝ] L2 := 1 + bddMulL2 (fun y => Real.sqrt (q y)) ∘L LTFixedRank.resolvent 0 k ∘L
      bddMulL2 (fun y => Real.sqrt (q y)) with hT
  set Bf : L2 →L[ℝ] L2 →L[ℝ] ℝ := (innerSL ℝ).comp T with hBf
  have hBapp : ∀ u v, Bf u v = ⟪T u, v⟫_ℝ := fun u v => rfl
  have hcoer : IsCoercive Bf := by
    refine ⟨1, one_pos, fun u => ?_⟩
    have h0 := inner_resolvent_self_nonneg hk (bddMulL2 (fun y => Real.sqrt (q y)) u)
    rw [real_inner_comm] at h0
    rw [hBapp, hT, add_apply, one_apply_eq_self, inner_add_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      inner_bddMulL2_comm hqm.sqrt (abs_sqrt_le_of_le hB), real_inner_self_eq_norm_mul_norm]
    linarith
  set e := hcoer.continuousLinearEquivOfBilin
  have he : ∀ v, e v = T v := fun v => ext_inner_right ℝ fun u => by
    rw [hcoer.continuousLinearEquivOfBilin_apply, hBapp]
  exact ⟨e.toUnit, by ext1 v; exact he v⟩

/-- At real `x`, `fastResC q (e^{2x})` is the complexification of `G_{e^x,q}`. -/
theorem fastResC_complexL2 {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : ∃ B, ∀ y, q y ≤ B) (x : ℝ) (φ : L2) :
    fastResC q (Complex.exp (2 * (x : ℂ))) (complexL2 φ) =
      complexL2 (fastResR (Real.exp x) q φ) := by
  obtain ⟨B, hB⟩ := hqb
  have hk : 0 < Real.exp x := Real.exp_pos x
  have hb := abs_sqrt_le_of_le hB
  have hsq : ∀ f, sqrtMulC q (complexL2 f) =
      complexL2 (bddMulL2 (fun y => Real.sqrt (q y)) f) := sqrtMulC_complexL2 hqm ⟨B, hB⟩
  have hG := freeResC_exp_complexL2 x
  have hqq : bddMulL2 (fun y => Real.sqrt (q y) * Real.sqrt (q y)) = bddMulL2 q := by
    congr 1
    funext y
    exact Real.mul_self_sqrt (hq0 y)
  have hres := resolvent_mul_fastResR hqm hq0 ⟨B, hB⟩ hk φ
  have hU := isUnit_one_add_sqrtMul_resolvent hqm ⟨B, hB⟩ hk
  set S := bddMulL2 (fun y => Real.sqrt (q y)) with hS
  set G := LTFixedRank.resolvent 0 (Real.exp x) with hGdef
  set v := fastResR (Real.exp x) q φ with hv
  have hMq : bddMulL2 q v = S (S v) := by
    rw [hS, bddMulL2_bddMulL2 hqm.sqrt hb hqm.sqrt hb, hqq]
  have hTC : ∀ f, (1 + bsOpC q (Complex.exp (2 * (x : ℂ)))) (complexL2 f) =
      complexL2 ((1 + S ∘L G ∘L S) f) := fun f => by
    rw [add_apply, one_apply_eq_self, bsOpC, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hsq, hG, hsq, add_apply, one_apply_eq_self, map_add]
    rfl
  have hinv := (ElimReal.isUnit_of_complexL2 hTC hU).2
  have h1 : (1 + S ∘L G ∘L S) (S v) = S (G φ) := by
    rw [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← hMq, hres, map_sub]
    abel
  have h2 : Ring.inverse (1 + S ∘L G ∘L S) ((1 + S ∘L G ∘L S) (S v)) = S v :=
    congrArg (fun T : L2 →L[ℝ] L2 => T (S v)) (Ring.inverse_mul_cancel _ hU)
  rw [h1] at h2
  rw [fastResC, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hG, hsq, hinv, hsq, hG,
    ← map_sub, h2, ← hMq, hres]
  congr 1
  abel

end LTSmallExp.Comparison.BandGaps.FastRes
