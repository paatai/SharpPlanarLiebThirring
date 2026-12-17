import Mathlib
import LTFixedRank.Tree.Split.Node

/-!
# The completed inverse of a self-adjoint operator with a coercive neutral part

On a real Hilbert space `E`, for a unit vector `w`, `Q = I - |w⟩⟨w|` and an operator `X` with
`⟪X x, x⟫ ≥ c ‖x‖²` on `ran Q = w^⊥`:

* `neutralInv`: there is a unique `D⁻` with `D⁻ = Q D⁻ Q`, `Q X D⁻ = Q`, and `‖D⁻‖ ≤ 1/c`, the
  inverse of `Q X Q` on `ran Q` extended by `0` (Lax–Milgram for `Q X Q + |w⟩⟨w|`).
* `completed_inverse`: for self-adjoint `X`, with `ζ = w - D⁻ X w` and `s = ⟪ζ, X ζ⟫`:
  `Q ζ = ζ - w`, `⟪w, ζ⟫ = 1`, `‖ζ - w‖ ≤ ‖Q X w‖/c`, `s = ⟪w, X w⟫ - ⟪Q X w, D⁻ Q X w⟫`,
  `X ζ = s w`, and if `s ≠ 0` then `X` is invertible with `X⁻¹ = s⁻¹ |ζ⟩⟨ζ| + D⁻`.

This replaces the fast-boost bound `‖(1 - A♯_ff)⁻¹‖ ≤ 1/(MγL)` of the paper, which fails since the
neutral part has norm of order one, by the charge/neutral decomposition of the inverse.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The rank-one operator `|v⟩⟨w| : x ↦ ⟪w, x⟫ v` on `E`. -/
def rankOneE (v w : E) : E →L[ℝ] E := (innerSL ℝ w).smulRight v

/-- The neutral projection `Q = I - |w⟩⟨w|` on `E`. -/
def neutralProjE (w : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - rankOneE w w

theorem rankOneE_eq_rankOneOp (v w : L2) : rankOneE v w = rankOneOp v w := rfl

theorem neutralProjE_eq_neutralProj (w : L2) : neutralProjE w = neutralProj w := rfl

theorem rankOneE_apply (v w x : E) : rankOneE v w x = ⟪w, x⟫_ℝ • v := rfl

theorem neutralProjE_apply (w x : E) : neutralProjE w x = x - ⟪w, x⟫_ℝ • w := rfl

variable {w : E} (hw : ‖w‖ = 1)
include hw

theorem inner_neutralProjE (x : E) : ⟪w, neutralProjE w x⟫_ℝ = 0 := by
  rw [neutralProjE_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
  ring

theorem neutralProjE_self : neutralProjE w w = 0 := by
  rw [neutralProjE_apply, real_inner_self_eq_norm_sq, hw]; simp

theorem neutralProjE_idem (x : E) : neutralProjE w (neutralProjE w x) = neutralProjE w x := by
  conv_lhs => rw [neutralProjE_apply (w := w) (x := neutralProjE w x), inner_neutralProjE hw]
  simp

theorem neutralProjE_of_inner_eq_zero {x : E} (hx : ⟪w, x⟫_ℝ = 0) : neutralProjE w x = x := by
  rw [neutralProjE_apply, hx, zero_smul, sub_zero]

/-- `Q` is symmetric. -/
theorem inner_neutralProjE_left (x y : E) :
    ⟪neutralProjE w x, y⟫_ℝ = ⟪x, neutralProjE w y⟫_ℝ := by
  simp only [neutralProjE_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm w x, real_inner_comm w y]
  ring

theorem norm_sq_eq_neutralProjE (x : E) : ‖x‖ ^ 2 = ‖neutralProjE w x‖ ^ 2 + ⟪w, x⟫_ℝ ^ 2 := by
  have h0 : ⟪neutralProjE w x, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_neutralProjE hw x
  have e : x = neutralProjE w x + ⟪w, x⟫_ℝ • w := by rw [neutralProjE_apply]; abel
  conv_lhs => rw [e]
  rw [norm_add_sq_real, real_inner_smul_right, h0, norm_smul, hw, Real.norm_eq_abs, mul_one,
    sq_abs]
  ring

theorem norm_neutralProjE_apply_le (x : E) : ‖neutralProjE w x‖ ≤ ‖x‖ := by
  have h := norm_sq_eq_neutralProjE hw x
  nlinarith [sq_nonneg ⟪w, x⟫_ℝ, norm_nonneg (neutralProjE w x), norm_nonneg x]

/-! ### The neutral inverse -/

variable {X : E →L[ℝ] E} {c : ℝ}

/-- Coercivity on `ran Q`: `⟪w, d⟫ = 0` and `Q X d = 0` force `d = 0`. -/
theorem eq_zero_of_coercive (hc : 0 < c) (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ)
    {d : E} (hd : ⟪w, d⟫_ℝ = 0) (hXd : neutralProjE w (X d) = 0) : d = 0 := by
  have h1 : c * ‖d‖ ^ 2 ≤ 0 := by
    calc c * ‖d‖ ^ 2 ≤ ⟪X d, d⟫_ℝ := hX d hd
      _ = ⟪neutralProjE w (X d), d⟫_ℝ := by
          rw [inner_neutralProjE_left hw, neutralProjE_of_inner_eq_zero hw hd]
      _ = 0 := by rw [hXd, inner_zero_left]
  have : ‖d‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg d])

variable {D : E →L[ℝ] E}

theorem inner_neutralInv (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w) (y : E) :
    ⟪w, D y⟫_ℝ = 0 := by
  have : D y = neutralProjE w (D (neutralProjE w y)) := by
    conv_lhs => rw [hD1]
    rfl
  rw [this]; exact inner_neutralProjE hw _

omit hw in
theorem neutralInv_right (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w) (y : E) :
    neutralProjE w (X (D y)) = neutralProjE w y :=
  congrArg (fun T : E →L[ℝ] E => T y) hD2

/-- `‖D⁻ y‖ ≤ ‖Q y‖ / c`. -/
theorem neutralInv_apply_le (hc : 0 < c) (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ)
    (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w)
    (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w) (y : E) :
    ‖D y‖ ≤ ‖neutralProjE w y‖ / c := by
  set Q := neutralProjE w
  set z := D y
  have hz : ⟪w, z⟫_ℝ = 0 := inner_neutralInv hw hD1 y
  have hQz : Q z = z := neutralProjE_of_inner_eq_zero hw hz
  have hXz : Q (X z) = Q y := neutralInv_right hD2 y
  have h1 : c * ‖z‖ ^ 2 ≤ ‖Q y‖ * ‖z‖ := by
    calc c * ‖z‖ ^ 2 ≤ ⟪X z, z⟫_ℝ := hX z hz
      _ = ⟪Q (X z), z⟫_ℝ := by rw [inner_neutralProjE_left hw, hQz]
      _ = ⟪Q y, z⟫_ℝ := by rw [hXz]
      _ ≤ ‖Q y‖ * ‖z‖ := real_inner_le_norm _ _
  rw [le_div_iff₀ hc]
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith

/-- `D⁻` is a left inverse of `Q X` on `ran Q`: `D⁻ X v = v` for `⟪w, v⟫ = 0`. -/
theorem neutralInv_left (hc : 0 < c) (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ)
    (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w)
    (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w) {v : E} (hv : ⟪w, v⟫_ℝ = 0) :
    D (X v) = v := by
  have h := eq_zero_of_coercive hw hc hX (d := D (X v) - v)
    (by rw [inner_sub_right, inner_neutralInv hw hD1, hv, sub_zero])
    (by rw [map_sub, map_sub, neutralInv_right hD2, sub_self])
  exact sub_eq_zero.1 h

/-- **The neutral inverse** (Lax–Milgram): the inverse of `Q X Q` on `ran Q`, extended by `0`. -/
theorem neutralInv (hc : 0 < c) (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ) :
    ∃! D : E →L[ℝ] E, D = neutralProjE w ∘L D ∘L neutralProjE w ∧
      neutralProjE w ∘L X ∘L D = neutralProjE w ∧ ‖D‖ ≤ 1 / c := by
  set Y : E →L[ℝ] E := neutralProjE w ∘L X ∘L neutralProjE w + rankOneE w w with hY
  set B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp Y with hB
  have hBapp : ∀ u v, B u v = ⟪Y u, v⟫_ℝ := fun u v => rfl
  have hcoer : IsCoercive B := by
    refine ⟨min c 1, lt_min hc one_pos, fun u => ?_⟩
    rw [hBapp]
    have hQu : ⟪w, neutralProjE w u⟫_ℝ = 0 := inner_neutralProjE hw u
    have h1 : c * ‖neutralProjE w u‖ ^ 2 ≤ ⟪X (neutralProjE w u), neutralProjE w u⟫_ℝ := hX _ hQu
    have e : ⟪Y u, u⟫_ℝ = ⟪X (neutralProjE w u), neutralProjE w u⟫_ℝ + ⟪w, u⟫_ℝ ^ 2 := by
      simp only [hY, add_apply, ContinuousLinearMap.comp_apply, rankOneE_apply,
        inner_add_left, real_inner_smul_left]
      rw [inner_neutralProjE_left hw]
      ring
    have h2 := norm_sq_eq_neutralProjE hw u
    have hm1 : min c 1 ≤ c := min_le_left _ _
    have hm2 : min c 1 ≤ 1 := min_le_right _ _
    rw [e]
    nlinarith [sq_nonneg ⟪w, u⟫_ℝ, sq_nonneg ‖neutralProjE w u‖, sq_nonneg ‖u‖, lt_min hc one_pos]
  set e := hcoer.continuousLinearEquivOfBilin
  have he : ∀ v, e v = Y v := fun v => by
    refine ext_inner_right ℝ fun u => ?_
    rw [hcoer.continuousLinearEquivOfBilin_apply, hBapp]
  set D : E →L[ℝ] E := neutralProjE w ∘L (e.symm : E →L[ℝ] E) ∘L neutralProjE w with hD
  have hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp only [hD, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [neutralProjE_idem hw, neutralProjE_idem hw]
  have hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w := by
    refine ContinuousLinearMap.ext fun y => ?_
    set z := e.symm (neutralProjE w y)
    have hYz : Y z = neutralProjE w y := by rw [← he, ContinuousLinearEquiv.apply_symm_apply]
    have hz : ⟪w, z⟫_ℝ = 0 := by
      have := congrArg (fun v => ⟪w, v⟫_ℝ) hYz
      simp only [hY, add_apply, ContinuousLinearMap.comp_apply, rankOneE_apply,
        inner_add_right, real_inner_smul_right, inner_neutralProjE hw, real_inner_self_eq_norm_sq,
        hw] at this
      linarith
    have hQz : neutralProjE w z = z := neutralProjE_of_inner_eq_zero hw hz
    have hQXz : neutralProjE w (X z) = neutralProjE w y := by
      have := hYz
      simp only [hY, add_apply, ContinuousLinearMap.comp_apply, rankOneE_apply,
        hz, zero_smul, add_zero, hQz] at this
      exact this
    simp only [hD, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hQz, hQXz]
  refine ⟨D, ⟨hD1, hD2, ?_⟩, fun D' ⟨hD1', hD2', _⟩ => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    refine (neutralInv_apply_le hw hc hX hD1 hD2 y).trans ?_
    rw [div_le_iff₀ hc, one_div, inv_mul_eq_div, div_mul_cancel₀ _ hc.ne']
    exact norm_neutralProjE_apply_le hw y
  · refine ContinuousLinearMap.ext fun y => ?_
    have h := eq_zero_of_coercive hw hc hX (d := D' y - D y)
      (by rw [inner_sub_right, inner_neutralInv hw hD1', inner_neutralInv hw hD1, sub_zero])
      (by rw [map_sub, map_sub, neutralInv_right hD2', neutralInv_right hD2, sub_self])
    exact sub_eq_zero.1 h
/-! ### The completed inverse -/

theorem eq_neutralProjE_add (x : E) : x = neutralProjE w x + ⟪w, x⟫_ℝ • w := by
  rw [neutralProjE_apply]; abel

theorem neutralInv_neutralProjE (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w) (y : E) :
    D (neutralProjE w y) = D y := by
  have h : ∀ v, D v = neutralProjE w (D (neutralProjE w v)) := fun v => by
    conv_lhs => rw [hD1]
    rfl
  rw [h (neutralProjE w y), neutralProjE_idem hw, ← h]

/-- `D⁻` is symmetric when `X` is. -/
theorem neutralInv_symm (hXs : IsSelfAdjoint X) (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w)
    (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w) (a b : E) :
    ⟪D a, b⟫_ℝ = ⟪a, D b⟫_ℝ := by
  have key : ∀ a b, ⟪a, D b⟫_ℝ = ⟪X (D a), D b⟫_ℝ := fun a b => by
    have hb := neutralProjE_of_inner_eq_zero hw (inner_neutralInv hw hD1 b)
    calc ⟪a, D b⟫_ℝ = ⟪a, neutralProjE w (D b)⟫_ℝ := by rw [hb]
      _ = ⟪neutralProjE w a, D b⟫_ℝ := (inner_neutralProjE_left hw a _).symm
      _ = ⟪neutralProjE w (X (D a)), D b⟫_ℝ := by rw [neutralInv_right hD2]
      _ = ⟪X (D a), neutralProjE w (D b)⟫_ℝ := inner_neutralProjE_left hw _ _
      _ = ⟪X (D a), D b⟫_ℝ := by rw [hb]
  have hsym : ∀ x y, ⟪X x, y⟫_ℝ = ⟪x, X y⟫_ℝ := fun x y => hXs.isSymmetric x y
  rw [real_inner_comm, key b a, hsym, real_inner_comm, ← key a b]

/-- **The completed inverse.** With `ζ = w - D⁻ X w` and `s = ⟪ζ, X ζ⟫`: `Q ζ = ζ - w`,
`⟪w, ζ⟫ = 1`, `‖ζ - w‖ ≤ ‖Q X w‖/c`, `s = ⟪w, X w⟫ - ⟪Q X w, D⁻ Q X w⟫`, `X ζ = s w`, and if
`s ≠ 0`, `X` is invertible with `X⁻¹ = s⁻¹ |ζ⟩⟨ζ| + D⁻`. -/
theorem completed_inverse (hXs : IsSelfAdjoint X) (hc : 0 < c)
    (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ)
    (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w)
    (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w) {ζ : E} (hζ : ζ = w - D (X w)) {s : ℝ}
    (hs : s = ⟪ζ, X ζ⟫_ℝ) :
    neutralProjE w ζ = ζ - w ∧ ⟪w, ζ⟫_ℝ = 1 ∧ ‖ζ - w‖ ≤ ‖neutralProjE w (X w)‖ / c ∧
      s = ⟪w, X w⟫_ℝ - ⟪neutralProjE w (X w), D (neutralProjE w (X w))⟫_ℝ ∧ X ζ = s • w ∧
      (s ≠ 0 → IsUnit X ∧ Ring.inverse X = s⁻¹ • rankOneE ζ ζ + D) := by
  have hsym : ∀ x y, ⟪X x, y⟫_ℝ = ⟪x, X y⟫_ℝ := fun x y => hXs.isSymmetric x y
  have hDw : ⟪w, D (X w)⟫_ℝ = 0 := inner_neutralInv hw hD1 _
  have hQD : neutralProjE w (D (X w)) = D (X w) := neutralProjE_of_inner_eq_zero hw hDw
  have h1 : neutralProjE w ζ = ζ - w := by
    rw [hζ, map_sub, neutralProjE_self hw, hQD]; abel
  have h2 : ⟪w, ζ⟫_ℝ = 1 := by
    rw [hζ, inner_sub_right, hDw, real_inner_self_eq_norm_sq, hw]; norm_num
  have h3 : ‖ζ - w‖ ≤ ‖neutralProjE w (X w)‖ / c := by
    rw [hζ, sub_sub_cancel_left, norm_neg]
    exact neutralInv_apply_le hw hc hX hD1 hD2 _
  have hQXζ : neutralProjE w (X ζ) = 0 := by
    rw [hζ, map_sub, map_sub, neutralInv_right hD2, sub_self]
  have hXζw : X ζ = ⟪w, X ζ⟫_ℝ • w := by
    conv_lhs => rw [eq_neutralProjE_add hw (X ζ)]
    rw [hQXζ, zero_add]
  have hsw : s = ⟪w, X ζ⟫_ℝ := by
    rw [hs]; conv_lhs => rw [hXζw]
    rw [real_inner_smul_right, real_inner_comm w ζ, h2, mul_one]
  have h5 : X ζ = s • w := by rw [hsw]; exact hXζw
  have h4 : s = ⟪w, X w⟫_ℝ - ⟪neutralProjE w (X w), D (neutralProjE w (X w))⟫_ℝ := by
    rw [hsw, ← hsym, hζ, inner_sub_right, real_inner_comm (X w) w,
      neutralInv_neutralProjE hw hD1]
    congr 1
    rw [inner_neutralProjE_left hw, hQD]
  refine ⟨h1, h2, h3, h4, h5, fun hs0 => ?_⟩
  set G := s⁻¹ • rankOneE ζ ζ + D with hG
  have hGX : ∀ x, G (X x) = x := by
    intro x
    have e1 : ⟪ζ, X x⟫_ℝ = s * ⟪w, x⟫_ℝ := by
      rw [← hsym, h5, real_inner_smul_left]
    have e2 : D (X x) = neutralProjE w x + ⟪w, x⟫_ℝ • (w - ζ) := by
      conv_lhs => rw [eq_neutralProjE_add hw x]
      rw [map_add, map_add, map_smul, map_smul,
        neutralInv_left hw hc hX hD1 hD2 (inner_neutralProjE hw x), hζ, sub_sub_cancel]
    simp only [hG, add_apply, smul_apply, rankOneE_apply,
      e1, e2, smul_smul]
    rw [inv_mul_cancel_left₀ hs0, smul_sub]
    conv_rhs => rw [eq_neutralProjE_add hw x]
    abel
  have hXG : ∀ y, X (G y) = y := by
    intro y
    have hDsym : ⟪D (X w), y⟫_ℝ = ⟪X w, D y⟫_ℝ := neutralInv_symm hw hXs hD1 hD2 _ _
    have e1 : X (D y) = neutralProjE w y + ⟪X w, D y⟫_ℝ • w := by
      conv_lhs => rw [eq_neutralProjE_add hw (X (D y))]
      rw [neutralInv_right hD2, hsym]
    have e2 : ⟪ζ, y⟫_ℝ = ⟪w, y⟫_ℝ - ⟪X w, D y⟫_ℝ := by
      rw [hζ, inner_sub_left, hDsym]
    simp only [hG, add_apply, smul_apply, rankOneE_apply,
      map_add, map_smul, h5, smul_smul, e1]
    have hss : s⁻¹ * ⟪ζ, y⟫_ℝ * s = ⟪ζ, y⟫_ℝ := by field_simp
    rw [hss, e2, sub_smul]
    conv_rhs => rw [eq_neutralProjE_add hw y]
    abel
  let u : (E →L[ℝ] E)ˣ :=
    ⟨X, G, ContinuousLinearMap.ext fun y => hXG y, ContinuousLinearMap.ext fun x => hGX x⟩
  have hu : (u : E →L[ℝ] E) = X := rfl
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [← hu, Ring.inverse_unit]
  rfl
/-! ### Differentiating the completed charge vector -/

omit hw in
theorem tendsto_clm_apply {α : Type*} {l : Filter α} {A : α → E →L[ℝ] E} {A₀ : E →L[ℝ] E}
    {v : α → E} {v₀ : E} (hA : Filter.Tendsto A l (nhds A₀)) (hv : Filter.Tendsto v l (nhds v₀)) :
    Filter.Tendsto (fun a => A a (v a)) l (nhds (A₀ v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto (A₀, v₀)).comp
    (hA.prodMk_nhds hv)

/-- The neutral inverses at two coercive operators: `‖D y - D₀ y‖ ≤ ‖X - X₀‖ ‖y‖ / c²`. -/
theorem neutralInv_sub_le (hc : 0 < c) {X₀ D₀ : E →L[ℝ] E}
    (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ)
    (hX₀ : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X₀ x, x⟫_ℝ)
    (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w)
    (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w)
    (hD₀1 : D₀ = neutralProjE w ∘L D₀ ∘L neutralProjE w)
    (hD₀2 : neutralProjE w ∘L X₀ ∘L D₀ = neutralProjE w) (y : E) :
    ‖D y - D₀ y‖ ≤ ‖X - X₀‖ * ‖y‖ / c ^ 2 := by
  set b := D₀ y
  have hd : ⟪w, D y - b⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_neutralInv hw hD1, inner_neutralInv hw hD₀1, sub_zero]
  have hXd : neutralProjE w (X (D y - b)) = -neutralProjE w ((X - X₀) b) := by
    rw [map_sub, map_sub, neutralInv_right hD2, ContinuousLinearMap.sub_apply, map_sub,
      ← neutralInv_right hD₀2 y]
    abel
  have e : D y - b = -D (neutralProjE w ((X - X₀) b)) := by
    rw [← map_neg, ← hXd, neutralInv_neutralProjE hw hD1, neutralInv_left hw hc hX hD1 hD2 hd]
  have hb : ‖b‖ ≤ ‖y‖ / c :=
    (neutralInv_apply_le hw hc hX₀ hD₀1 hD₀2 y).trans
      (div_le_div_of_nonneg_right (norm_neutralProjE_apply_le hw y) hc.le)
  rw [e, norm_neg]
  calc ‖D (neutralProjE w ((X - X₀) b))‖ ≤ ‖neutralProjE w (neutralProjE w ((X - X₀) b))‖ / c :=
        neutralInv_apply_le hw hc hX hD1 hD2 _
    _ ≤ ‖(X - X₀) b‖ / c := by
        rw [neutralProjE_idem hw]
        exact div_le_div_of_nonneg_right (norm_neutralProjE_apply_le hw _) hc.le
    _ ≤ ‖X - X₀‖ * (‖y‖ / c) / c := by
        gcongr
        exact ((X - X₀).le_opNorm b).trans (by gcongr)
    _ = ‖X - X₀‖ * ‖y‖ / c ^ 2 := by ring

/-- The difference of the completed vectors:
`ζ - ζ₀ = -D (Q ((X - X₀) ζ₀))`, for `ζ = w - D X w`, `ζ₀ = w - D₀ X₀ w`. -/
theorem complVec_sub (hc : 0 < c) {X₀ D₀ : E →L[ℝ] E}
    (hX : ∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X x, x⟫_ℝ)
    (hD1 : D = neutralProjE w ∘L D ∘L neutralProjE w)
    (hD2 : neutralProjE w ∘L X ∘L D = neutralProjE w)
    (hD₀1 : D₀ = neutralProjE w ∘L D₀ ∘L neutralProjE w)
    (hD₀2 : neutralProjE w ∘L X₀ ∘L D₀ = neutralProjE w) :
    (w - D (X w)) - (w - D₀ (X₀ w)) = -D (neutralProjE w ((X - X₀) (w - D₀ (X₀ w)))) := by
  have hQX : ∀ (Y Dy : E →L[ℝ] E), neutralProjE w ∘L Y ∘L Dy = neutralProjE w →
      neutralProjE w (Y (w - Dy (Y w))) = 0 := fun Y Dy h => by
    rw [map_sub, map_sub, neutralInv_right h, sub_self]
  have h1 := hQX X D hD2
  have h2 := hQX X₀ D₀ hD₀2
  have hd : ⟪w, (w - D (X w)) - (w - D₀ (X₀ w))⟫_ℝ = 0 := by
    simp only [inner_sub_right, inner_neutralInv hw hD1, inner_neutralInv hw hD₀1]
    ring
  generalize w - D (X w) = ζ at h1 hd ⊢
  generalize w - D₀ (X₀ w) = ζ₀ at h2 hd ⊢
  have hXd : neutralProjE w (X (ζ - ζ₀)) = -neutralProjE w ((X - X₀) ζ₀) := by
    rw [map_sub X ζ ζ₀, map_sub (neutralProjE w), ContinuousLinearMap.sub_apply,
      map_sub (neutralProjE w), h1, h2]
    abel
  rw [← map_neg, ← hXd, neutralInv_neutralProjE hw hD1, neutralInv_left hw hc hX hD1 hD2 hd]

/-- **Derivative of the completion.** For a family `X(t)`, differentiable at `t₀`, coercive on
`w^⊥` with a uniform constant and with neutral inverses `D(t)` near `t₀`, and self-adjoint at
`t₀`: `ζ(t) = w - D(t) X(t) w` has derivative `ζ' = -D(t₀) Q X'(t₀) ζ(t₀)` and
`s(t) = ⟪ζ(t), X(t) ζ(t)⟫` has derivative `s' = ⟪ζ(t₀), X'(t₀) ζ(t₀)⟫`. -/
theorem completed_inverse_deriv {X : ℝ → E →L[ℝ] E} {X' : E →L[ℝ] E} {t₀ : ℝ}
    (hXd : HasDerivAt X X' t₀) (hXs : IsSelfAdjoint (X t₀)) (hc : 0 < c)
    {D : ℝ → E →L[ℝ] E}
    (hev : ∀ᶠ t in nhds t₀, (∀ x, ⟪w, x⟫_ℝ = 0 → c * ‖x‖ ^ 2 ≤ ⟪X t x, x⟫_ℝ) ∧
      D t = neutralProjE w ∘L D t ∘L neutralProjE w ∧
      neutralProjE w ∘L X t ∘L D t = neutralProjE w) :
    HasDerivAt (fun t => w - D t (X t w))
        (-D t₀ (neutralProjE w (X' (w - D t₀ (X t₀ w))))) t₀ ∧
      HasDerivAt (fun t => ⟪w - D t (X t w), X t (w - D t (X t w))⟫_ℝ)
        ⟪w - D t₀ (X t₀ w), X' (w - D t₀ (X t₀ w))⟫_ℝ t₀ := by
  obtain ⟨hX₀, hD₀1, hD₀2⟩ := hev.self_of_nhds
  set ζ : ℝ → E := fun t => w - D t (X t w) with hζ
  set ζ₀ := ζ t₀
  set ζ' := -D t₀ (neutralProjE w (X' ζ₀)) with hζ'
  -- continuity of `D` at `t₀`
  have hXc : Filter.Tendsto X (nhds t₀) (nhds (X t₀)) := hXd.continuousAt.tendsto
  have hDc : Filter.Tendsto D (nhds t₀) (nhds (D t₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hX0 : Filter.Tendsto (fun t => ‖X t - X t₀‖ / c ^ 2) (nhds t₀) (nhds 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 hXc).div_const (c ^ 2))
      simpa using this
    refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _) ?_ hX0
    filter_upwards [hev] with t ⟨hXt, hDt1, hDt2⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have := neutralInv_sub_le hw hc hXt hX₀ hDt1 hDt2 hD₀1 hD₀2 y
    rw [ContinuousLinearMap.sub_apply]
    calc ‖D t y - D t₀ y‖ ≤ ‖X t - X t₀‖ * ‖y‖ / c ^ 2 := this
      _ = ‖X t - X t₀‖ / c ^ 2 * ‖y‖ := by ring
  -- the derivative of `ζ`
  have hζd : HasDerivAt ζ ζ' t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hsl := hasDerivAt_iff_tendsto_slope.1 hXd
    have hlim : Filter.Tendsto (fun t => -D t (neutralProjE w (slope X t₀ t ζ₀)))
        (nhdsWithin t₀ {t₀}ᶜ) (nhds ζ') := by
      refine (tendsto_clm_apply (hDc.mono_left nhdsWithin_le_nhds) ?_).neg
      exact ((neutralProjE w).continuous.tendsto _).comp
        (tendsto_clm_apply hsl tendsto_const_nhds)
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hev] with t ⟨hXt, hDt1, hDt2⟩
    have h := complVec_sub hw hc hXt hDt1 hDt2 hD₀1 hD₀2
    simp only [slope, ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.sub_apply,
      vsub_eq_sub]
    rw [← smul_neg]
    congr 1
    rw [← ContinuousLinearMap.sub_apply] at *
    exact h.symm
  refine ⟨hζd, ?_⟩
  -- the derivative of `s`
  have hXζ : HasDerivAt (fun t => X t (ζ t)) (X' ζ₀ + X t₀ ζ') t₀ := hXd.clm_apply hζd
  have hs := hζd.inner ℝ hXζ
  have hw' : ⟪w, ζ'⟫_ℝ = 0 := by
    rw [hζ', inner_neg_right, inner_neutralInv hw hD₀1, neg_zero]
  have hXζ₀ : X t₀ ζ₀ = ⟪ζ₀, X t₀ ζ₀⟫_ℝ • w :=
    (completed_inverse hw hXs hc hX₀ hD₀1 hD₀2 rfl rfl).2.2.2.2.1
  have e : ⟪ζ₀, X' ζ₀ + X t₀ ζ'⟫_ℝ + ⟪ζ', X t₀ ζ₀⟫_ℝ = ⟪ζ₀, X' ζ₀⟫_ℝ := by
    have hsym : ⟪ζ₀, X t₀ ζ'⟫_ℝ = ⟪X t₀ ζ₀, ζ'⟫_ℝ := (hXs.isSymmetric ζ₀ ζ').symm
    rw [inner_add_right, hsym, hXζ₀, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w ζ', hw']
    ring
  rw [← e]
  exact hs

end LTFixedRank
