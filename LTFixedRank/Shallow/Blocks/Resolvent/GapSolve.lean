import LTFixedRank.Spectral.CompactMinMax
import LTFixedRank.Spectral.FormSpace

/-!
# Solving an indefinite variational problem across a spectral gap

Let `E` be a Banach space, `J : E → G` a compact map into a Hilbert space, and `a` a bounded
symmetric bilinear form on `E` with a Gårding inequality `θ ‖x‖² ≤ a(x, x) + C ‖J x‖²`. Suppose
`a ≤ -κ ‖J ·‖²` on an `h`-dimensional subspace and every `(h+1)`-dimensional subspace contains
`x ≠ 0` with `a(x, x) ≥ κ ‖J x‖²`. Then for every `g ∈ G` there is `z` with
`a(z, v) = ⟪g, J v⟫` for all `v` and `‖J z‖ ≤ 2 ‖g‖ / κ` (`gap_solve`).

Proof: `b = a + C ⟪J ·, J ·⟫` is an inner product; the representative `T` of `⟪J ·, J ·⟫` for `b`
is compact and positive and `a = b((1 - C T) ·, ·)`. Its top `h` eigenvalues are at least
`1/(C - κ)` and the form `⟪T ·, ·⟫` is at most `1/(C + κ)` on their orthogonal complement `M`.
Solve diagonally on the eigenvectors and by Lax–Milgram on `M`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace GapSolve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace E] [CompleteSpace G] in
/-- The form `⟪J x, J y⟫`. -/
def mForm (J : E →L[ℝ] G) : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ (E := G)).bilinearComp J J

omit [CompleteSpace E] [CompleteSpace G] in
theorem mForm_apply (J : E →L[ℝ] G) (x y : E) : mForm J x y = ⟪J x, J y⟫_ℝ := rfl

theorem gap_solve (J : E →L[ℝ] G) (hJ : IsCompactOperator J) (a : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x y, a x y = a y x) {θ C κ : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C)
    (hgard : ∀ x, θ * ‖x‖ ^ 2 ≤ a x x + C * ‖J x‖ ^ 2) (hκ : 0 < κ) {h : ℕ}
    (hdeep : ∃ N : Submodule ℝ E, Module.finrank ℝ N = h ∧ ∀ x ∈ N, a x x ≤ -κ * ‖J x‖ ^ 2)
    (hgap : ∀ F : Submodule ℝ E, Module.finrank ℝ F = h + 1 →
      ∃ x ∈ F, x ≠ 0 ∧ κ * ‖J x‖ ^ 2 ≤ a x x) (g : G) :
    ∃ z : E, (∀ v, a z v = ⟪g, J v⟫_ℝ) ∧ ‖J z‖ ≤ 2 * ‖g‖ / κ := by
  -- the inner product `b = a + C ⟪J ·, J ·⟫`
  let B : CoerciveForm E :=
    { form := a + C • mForm J
      symm := fun x y => by
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, mForm_apply, hsymm x y, real_inner_comm]
      coercive := ⟨θ, hθ, fun x => by
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, mForm_apply, real_inner_self_eq_norm_sq]
        exact hgard x⟩ }
  let H := FormSpace B
  let eq : H ≃L[ℝ] E := FormSpace.equiv B
  let T : H →L[ℝ] H := FormSpace.rep B (mForm J)
  have hT : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪J (eq x), J (eq y)⟫_ℝ := fun x y =>
    FormSpace.inner_rep B (mForm J) x y
  have hnorm : ∀ x : H, ‖x‖ ^ 2 = a (eq x) (eq x) + C * ‖J (eq x)‖ ^ 2 := fun x => by
    rw [FormSpace.norm_sq]
    simp only [B, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, mForm_apply, real_inner_self_eq_norm_sq]
    rfl
  have hinner : ∀ x y : H, ⟪x, y⟫_ℝ = a (eq x) (eq y) + C * ⟪J (eq x), J (eq y)⟫_ℝ := fun x y => by
    rw [FormSpace.inner_def]
    simp only [B, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, mForm_apply]
    rfl
  have haH : ∀ x y : H, a (eq x) (eq y) = ⟪x, y⟫_ℝ - C * ⟪T x, y⟫_ℝ := fun x y => by
    rw [hinner, hT]; ring
  have hTxx : ∀ x : H, ⟪T x, x⟫_ℝ = ‖J (eq x)‖ ^ 2 := fun x => by
    rw [hT, real_inner_self_eq_norm_sq]
  -- `T` is compact and positive
  let JH : H →L[ℝ] G := J ∘L (eq : H →L[ℝ] E)
  have hTeq : T = ContinuousLinearMap.adjoint JH ∘L JH := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hTc : IsCompactOperator T := by
    rw [hTeq]
    exact (hJ.comp_clm (eq : H →L[ℝ] E)).clm_comp (ContinuousLinearMap.adjoint JH)
  have hTpos : T.IsPositive := by
    rw [hTeq]; exact ContinuousLinearMap.isPositive_adjoint_comp_self JH
  have hTsymm : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := fun x y => hTpos.isSymmetric x y
  -- the gap: `eig T (h+1) (C + κ) ≤ 1`
  set τ₂ := eig T (h + 1)
  have hτ₂0 : 0 ≤ τ₂ := eig_nonneg hTpos _
  have hCk : 0 < C + κ := by linarith
  have hF1 : τ₂ * (C + κ) ≤ 1 := by
    have : τ₂ ≤ 1 / (C + κ) := by
      refine eig_le_of_forall (by positivity) fun V hV => ?_
      obtain ⟨x, hxF, hx0, hx⟩ := hgap (V.map (eq.toLinearEquiv : H →ₗ[ℝ] E))
        (by rw [← hV]; exact LinearEquiv.finrank_map_eq eq.toLinearEquiv V)
      obtain ⟨y, hyV, rfl⟩ := Submodule.mem_map.1 hxF
      have hy0 : y ≠ 0 := fun h0 => hx0 (by rw [h0]; simp)
      refine (minRayleigh_le hyV hy0).trans (rayleigh_le_of_inner_le hy0 ?_)
      change κ * ‖J (eq y)‖ ^ 2 ≤ a (eq y) (eq y) at hx
      rw [hTxx, hnorm, div_mul_eq_mul_div, one_mul, le_div_iff₀ hCk]
      nlinarith
    rw [le_div_iff₀ hCk] at this; linarith
  -- the deep part: eigenvectors with eigenvalues `t_i ≥ 1/(C - κ)`
  obtain ⟨N, hNdim, hN⟩ := hdeep
  set NH : Submodule ℝ H := N.map (eq.symm.toLinearEquiv : E →ₗ[ℝ] H)
  have hNH : Module.finrank ℝ NH = h := by
    rw [← hNdim]; exact LinearEquiv.finrank_map_eq eq.symm.toLinearEquiv N
  obtain ⟨e, he, heig, hcompl⟩ := exists_orthonormal_eigenvectors hTpos hTc ⟨NH, hNH⟩
  set t : Fin h → ℝ := fun i => eig T (i + 1)
  have ht : ∀ i, 1 ≤ t i * (C - κ) ∧ 0 < C - κ := by
    intro i
    have hh : 1 ≤ h := Fin.pos i
    obtain ⟨y₀, hy₀N, hy₀0⟩ := exists_ne_zero_of_finrank hNH hh
    have hdeepH : ∀ y ∈ NH, ‖y‖ ^ 2 ≤ (C - κ) * ‖J (eq y)‖ ^ 2 := by
      intro y hy
      obtain ⟨x, hxN, rfl⟩ := Submodule.mem_map.1 hy
      have := hN x hxN
      have e1 : eq ((eq.symm.toLinearEquiv : E →ₗ[ℝ] H) x) = x := eq.apply_symm_apply x
      rw [hnorm, e1]; nlinarith
    have hCκ : 0 < C - κ := by
      have h1 := hdeepH y₀ hy₀N
      have h2 : 0 < ‖y₀‖ ^ 2 := by positivity
      by_contra hneg; push Not at hneg
      nlinarith [sq_nonneg ‖J (eq y₀)‖]
    refine ⟨?_, hCκ⟩
    have hmin : 1 / (C - κ) ≤ minRayleigh T NH := by
      refine le_minRayleigh ⟨y₀, hy₀N, hy₀0⟩ fun y hy hy0 => le_rayleigh_of_le_inner hy0 ?_
      rw [hTxx, div_mul_eq_mul_div, one_mul, div_le_iff₀ hCκ]
      linarith [hdeepH y hy]
    have h3 : minRayleigh T NH ≤ eig T h := minRayleigh_le_eig T hNH
    have h4 : eig T h ≤ t i := eig_antitone hTpos (by omega) (by have := i.2; omega)
    have := hmin.trans (h3.trans h4)
    rw [div_le_iff₀ hCκ] at this; linarith
  have ht0 : ∀ i, 0 < t i := fun i => by
    obtain ⟨h1, h2⟩ := ht i
    by_contra hneg; push Not at hneg
    nlinarith
  have hne : ∀ i, 1 - C * t i ≠ 0 := fun i => by
    obtain ⟨h1, h2⟩ := ht i
    have := ht0 i
    intro h0; nlinarith
  -- the form `a` on `H` and its diagonal structure
  have hTe : ∀ i y, ⟪T (e i), y⟫_ℝ = t i * ⟪e i, y⟫_ℝ := fun i y => by
    rw [heig i, real_inner_smul_left]
  have haE : ∀ i y, a (eq (e i)) (eq y) = (1 - C * t i) * ⟪e i, y⟫_ℝ := fun i y => by
    rw [haH, hTe]; ring
  -- the complement `M`
  let M : Submodule ℝ H :=
    { carrier := {x | ∀ i, ⟪e i, x⟫_ℝ = 0}
      add_mem' := fun ha hb i => by rw [inner_add_right, ha i, hb i, add_zero]
      zero_mem' := fun i => inner_zero_right _
      smul_mem' := fun c x hx i => by rw [real_inner_smul_right, hx i, mul_zero] }
  have hMcl : IsClosed (M : Set H) := by
    have : (M : Set H) = ⋂ i, {x | ⟪e i, x⟫_ℝ = 0} := by ext x; simp [M]
    rw [this]
    exact isClosed_iInter fun i => isClosed_eq (continuous_const.inner continuous_id)
      continuous_const
  haveI : CompleteSpace M := hMcl.completeSpace_coe
  have haM0 : ∀ x ∈ M, ∀ i, a (eq x) (eq (e i)) = 0 := fun x hx i => by
    rw [hsymm, haE, real_inner_comm, show ⟪x, e i⟫_ℝ = 0 from by rw [real_inner_comm]; exact hx i,
      mul_zero]
  have hTM : ∀ x ∈ M, ⟪T x, x⟫_ℝ ≤ τ₂ * ‖x‖ ^ 2 := fun x hx => hcompl x hx
  -- Lax–Milgram on `M`
  let aHf : H →L[ℝ] H →L[ℝ] ℝ := a.bilinearComp (eq : H →L[ℝ] E) (eq : H →L[ℝ] E)
  let aM : M →L[ℝ] M →L[ℝ] ℝ := aHf.bilinearComp M.subtypeL M.subtypeL
  have haM : ∀ x y : M, aM x y = a (eq x) (eq y) := fun x y => rfl
  have hcoer : IsCoercive aM := by
    refine ⟨κ / (C + κ), by positivity, fun w => ?_⟩
    rw [haM, haH, real_inner_self_eq_norm_sq]
    have h1 := hTM w w.2
    have hn : ‖(w : H)‖ = ‖w‖ := rfl
    rw [hn] at h1 ⊢
    have h2 : C * τ₂ ≤ C / (C + κ) := by
      rw [le_div_iff₀ hCk]; nlinarith
    have h3 : C * ⟪T w, w⟫_ℝ ≤ C / (C + κ) * ‖w‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hC).trans (by nlinarith [sq_nonneg ‖w‖])
    have h4 : κ / (C + κ) * ‖w‖ * ‖w‖ = ‖w‖ ^ 2 - C / (C + κ) * ‖w‖ ^ 2 := by
      field_simp; ring
    rw [h4]; linarith
  let ℓ : H →L[ℝ] ℝ := (innerSL ℝ g) ∘L (J ∘L (eq : H →L[ℝ] E))
  have hℓ : ∀ v : H, ℓ v = ⟪g, J (eq v)⟫_ℝ := fun v => rfl
  let LM := hcoer.continuousLinearEquivOfBilin
  let w : M := LM.symm ((InnerProductSpace.toDual ℝ M).symm (ℓ ∘L M.subtypeL))
  have hw : ∀ v : M, a (eq w) (eq v) = ℓ v := fun v => by
    rw [← haM, ← IsCoercive.continuousLinearEquivOfBilin_apply hcoer]
    change ⟪LM (LM.symm _), v⟫_ℝ = _
    rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
    rfl
  -- the solution
  set c : Fin h → ℝ := fun i => ℓ (e i) / (1 - C * t i)
  have hc : ∀ i, ℓ (e i) = c i * (1 - C * t i) := fun i => by
    simp only [c]; field_simp [hne i]
  set zS : H := ∑ i, c i • e i
  set zH : H := zS + (w : H)
  have hzS_e : ∀ i, ⟪e i, zS⟫_ℝ = c i := fun i => he.inner_right_fintype c i
  have hw_e : ∀ i, ⟪e i, (w : H)⟫_ℝ = 0 := fun i => w.2 i
  have ha_sum : ∀ (l : Fin h → ℝ) (y : H), a (eq (∑ i, l i • e i)) (eq y) =
      ∑ i, l i * a (eq (e i)) (eq y) := fun l y => by
    simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hℓ_sum : ∀ l : Fin h → ℝ, ℓ (∑ i, l i • e i) = ∑ i, l i * ℓ (e i) := fun l => by
    simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨eq zH, fun v => ?_, ?_⟩
  · set vH := eq.symm v
    have hv : v = eq vH := (eq.apply_symm_apply v).symm
    set vS : H := ∑ i, ⟪e i, vH⟫_ℝ • e i
    set vM : H := vH - vS
    have hvM : vM ∈ M := fun i => by
      simp only [vM, vS, inner_sub_right, he.inner_right_fintype, sub_self]
    have hvsplit : vH = vS + vM := by simp [vM]
    rw [hv, ← hℓ vH]
    have h1 : a (eq zH) (eq vH) = a (eq zS) (eq vH) + a (eq w) (eq vH) := by
      simp only [zH, map_add, add_apply]
    have h2 : a (eq zS) (eq vH) = ∑ i, ⟪e i, vH⟫_ℝ * ℓ (e i) := by
      rw [ha_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [haE, hc]; ring
    have h3 : a (eq w) (eq vH) = ℓ vM := by
      rw [hvsplit, map_add, map_add, hsymm (eq (w : H)) (eq vS), ha_sum,
        Finset.sum_eq_zero fun i _ => by rw [hsymm, haM0 w w.2 i, mul_zero], zero_add]
      exact hw ⟨vM, hvM⟩
    have h4 : ℓ vH = ∑ i, ⟪e i, vH⟫_ℝ * ℓ (e i) + ℓ vM := by
      conv_lhs => rw [hvsplit]
      rw [map_add, hℓ_sum]
    rw [h1, h2, h3, h4]
  · -- the bound
    have hgJ : ∀ y : H, |ℓ y| ≤ ‖g‖ * ‖J (eq y)‖ := fun y => by
      rw [hℓ]; exact abs_real_inner_le_norm _ _
    set mw := ‖J (eq (w : H))‖
    set mS := ‖J (eq zS)‖
    have hmw : mw ≤ ‖g‖ / κ := by
      have h1 : a (eq (w : H)) (eq (w : H)) = ℓ w := hw w
      have h2 := hTM w w.2
      rw [hTxx] at h2
      have h3 : a (eq (w : H)) (eq (w : H)) = ‖(w : H)‖ ^ 2 - C * mw ^ 2 := by
        rw [haH, real_inner_self_eq_norm_sq, hTxx]
      have h4 : (C + κ) * mw ^ 2 ≤ ‖(w : H)‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h2 hCk.le
        nlinarith [sq_nonneg ‖(w : H)‖]
      have h5 : κ * mw ^ 2 ≤ ‖g‖ * mw := by
        have := hgJ w
        rw [← h1, h3] at this
        have := le_abs_self (‖(w : H)‖ ^ 2 - C * mw ^ 2)
        nlinarith
      rw [le_div_iff₀ hκ]
      rcases (norm_nonneg (J (eq (w : H)))).eq_or_lt with h0 | hpos
      · change mw * κ ≤ ‖g‖; rw [show mw = 0 from h0.symm, zero_mul]; exact norm_nonneg _
      · nlinarith
    have hTzS : T zS = ∑ i, (c i * t i) • e i := by
      simp only [zS, map_sum, map_smul, heig, smul_smul]
      rfl
    have hmS2 : mS ^ 2 = ∑ i, c i ^ 2 * t i := by
      rw [← hTxx, hTzS, he.inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [conj_trivial]; ring
    have haS : a (eq zS) (eq zS) = ∑ i, c i ^ 2 * (1 - C * t i) := by
      rw [ha_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [haE, hzS_e]; ring
    have hℓS : ℓ zS = ∑ i, c i ^ 2 * (1 - C * t i) := by
      rw [hℓ_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]; ring
    have hmS : mS ≤ ‖g‖ / κ := by
      have h1 : κ * mS ^ 2 ≤ -ℓ zS := by
        rw [hmS2, hℓS, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨h1, h2⟩ := ht i
        nlinarith [sq_nonneg (c i), ht0 i]
      have h2 : κ * mS ^ 2 ≤ ‖g‖ * mS := by
        have := hgJ zS
        have := neg_abs_le (ℓ zS)
        linarith
      rw [le_div_iff₀ hκ]
      rcases (norm_nonneg (J (eq zS))).eq_or_lt with h0 | hpos
      · change mS * κ ≤ ‖g‖; rw [show mS = 0 from h0.symm, zero_mul]; exact norm_nonneg _
      · nlinarith
    have hcross : ⟪T zS, (w : H)⟫_ℝ = 0 := by
      rw [hTzS, sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, hw_e, mul_zero]
    have hz2 : ‖J (eq zH)‖ ^ 2 = mS ^ 2 + mw ^ 2 := by
      rw [← hTxx, ← hTxx, ← hTxx]
      simp only [zH, map_add, inner_add_left, inner_add_right]
      have hcross' : ⟪T (w : H), zS⟫_ℝ = 0 := by rw [hTsymm, real_inner_comm]; exact hcross
      rw [hcross, hcross']
      ring
    have hg0 : 0 ≤ ‖g‖ / κ := by positivity
    have hle : ‖J (eq zH)‖ ^ 2 ≤ (2 * ‖g‖ / κ) ^ 2 := by
      rw [hz2, mul_div_assoc]
      nlinarith [norm_nonneg (J (eq zS)), norm_nonneg (J (eq (w : H)))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle

end GapSolve

end LTFixedRank
