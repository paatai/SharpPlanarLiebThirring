import Mathlib

/-!
# Section 10: a self-adjoint operator near finitely many spectral points

(paper, lines 1790–1797, 1812–1820.) Let `T` be a bounded self-adjoint operator on a complex
Hilbert space whose spectrum meets the window `(α, β)`, `0 < α`, in finitely many points `μ_k`.
With the spectral projections `P_k` of the `μ_k` and the reduced operator `T′ = T − Σ μ_k P_k`,
for every `c` with `1 + cT` invertible

  `T (1 + cT)⁻¹ = Σ_k μ_k/(1 + cμ_k) P_k + R(c)`,   `R(c) = T′(1 + cT′)⁻¹`,

and `R` is holomorphic off the real axis and on the real interval `(−1/α, −1/β)` of the `c` with
`−1/c ∈ (α, β)`, with `R(c)* = R(c̄)` and, on that interval,
`‖R(c)‖ ≤ 1/min(1/α + c, −c − 1/β)`.

This is applied to `T = G_A(s₀)` at a large real `s₀`, with `c = s − s₀`, so that
`T(1 + cT)⁻¹ = G_A(s)` and `μ_k/(1 + cμ_k) = 1/(s − s_k)`, `s_k = s₀ − 1/μ_k`.

The proof uses the continuous functional calculus. Each `μ_k` is an isolated point of the real
spectrum, so the indicator function `1_{μ_k}` is continuous on the spectrum and
`P_k = 1_{μ_k}(T)`; likewise `T′ = g(T)` with `g(z) = z − Σ_k μ_k 1_{μ_k}(z)`, whose spectrum is
real and misses `(α, β)`. The decomposition is the partial fraction identity
`z/(1 + cz) = Σ_k μ_k/(1 + cμ_k) 1_{μ_k}(z) + g(z)/(1 + c g(z))` evaluated at `T`, and the norm
bound is the estimate `|x/(1 + cx)| ≤ 1/min(1/α + c, −c − 1/β)` for real `x ∉ (α, β)`.
-/

open scoped ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace WindowDecomp

/-! ### Elementary facts on the window `(α, β)` -/

/-- If `c ∈ (−1/α, −1/β)` and `1 + c x = 0`, then `x = −1/c` lies in the window `(α, β)`. -/
lemma mem_Ioo_of_one_add_mul_eq_zero {α β c x : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc₁ : -1 / α < c) (hc₂ : c < -1 / β) (h : 1 + c * x = 0) : x ∈ Set.Ioo α β := by
  have hβ : 0 < β := hα.trans hαβ
  have h₁ : -1 < c * α := (div_lt_iff₀ hα).mp hc₁
  have h₂ : c * β < -1 := (lt_div_iff₀ hβ).mp hc₂
  have hc : c < 0 := by nlinarith
  constructor <;> nlinarith

/-- For real `x ∉ (α, β)`, `x ≠ 0`, and any real `c`:
`min(1/α + c, −c − 1/β) · |x| ≤ |1 + c x|`. (The left side is positive exactly when
`c ∈ (−1/α, −1/β)`.) -/
lemma min_mul_abs_le_abs_one_add_mul {α β c x : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hx : x ∉ Set.Ioo α β) (hx₀ : x ≠ 0) :
    min (1 / α + c) (-c - 1 / β) * |x| ≤ |1 + c * x| := by
  have hβ : 0 < β := hα.trans hαβ
  have hδ₁ : min (1 / α + c) (-c - 1 / β) ≤ 1 / α + c := min_le_left _ _
  have hδ₂ : min (1 / α + c) (-c - 1 / β) ≤ -c - 1 / β := min_le_right _ _
  have hiβ : 0 < 1 / β := by positivity
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · rw [abs_of_neg hneg]
    calc min (1 / α + c) (-c - 1 / β) * -x ≤ -c * -x :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 1 + c * x := by rw [neg_mul_neg]; linarith
      _ ≤ |1 + c * x| := le_abs_self _
  · rw [abs_of_pos hpos]
    rcases le_or_gt x α with hxα | hxα
    · have h : x * (1 / α) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hα).mpr hxα
      calc min (1 / α + c) (-c - 1 / β) * x ≤ (1 / α + c) * x :=
            mul_le_mul_of_nonneg_right hδ₁ hpos.le
        _ = x * (1 / α) + c * x := by ring
        _ ≤ 1 + c * x := by linarith
        _ ≤ |1 + c * x| := le_abs_self _
    · have hxβ : β ≤ x := le_of_not_gt fun h => hx ⟨hxα, h⟩
      have h : 1 ≤ x * (1 / β) := by rw [mul_one_div]; exact (one_le_div hβ).mpr hxβ
      calc min (1 / α + c) (-c - 1 / β) * x ≤ (-c - 1 / β) * x :=
            mul_le_mul_of_nonneg_right hδ₂ hpos.le
        _ = -(c * x) - x * (1 / β) := by ring
        _ ≤ -(1 + c * x) := by linarith
        _ ≤ |1 + c * x| := neg_le_abs _

/-- If `c` is non-real or `Re c ∈ (−1/α, −1/β)`, then a real zero `x` of `1 + c x` lies in the
window `(α, β)`. -/
lemma mem_Ioo_of_one_add_mul_ofReal_eq_zero {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {c : ℂ}
    (hc : c.im ≠ 0 ∨ (-1 / α < c.re ∧ c.re < -1 / β)) {x : ℝ} (h : 1 + c * (x : ℂ) = 0) :
    x ∈ Set.Ioo α β := by
  have hre : 1 + c.re * x = 0 := by simpa using congrArg Complex.re h
  have him : c.im * x = 0 := by simpa using congrArg Complex.im h
  have hx₀ : x ≠ 0 := by rintro rfl; simp at hre
  have hcim : c.im = 0 := (mul_eq_zero.mp him).resolve_right hx₀
  obtain ⟨h₁, h₂⟩ := hc.resolve_left (not_not.mpr hcim)
  exact mem_Ioo_of_one_add_mul_eq_zero hα hαβ h₁ h₂ hre

/-! ### Indicator functions of isolated points -/

/-- The indicator function of the point `a` of the complex plane. -/
def pointInd (a : ℂ) (z : ℂ) : ℂ := if z = a then 1 else 0

/-- A point `a ∈ (α, β)` of a set `S ⊆ ℝ ⊆ ℂ` which meets `(α, β)` in only finitely many points
is isolated in `S`; hence the indicator function of `{a}` is continuous on `S`. -/
lemma continuousOn_pointInd {S : Set ℂ} (hS : ∀ z ∈ S, z = (z.re : ℂ)) {α β : ℝ}
    (hfin : {x : ℝ | (x : ℂ) ∈ S ∧ x ∈ Set.Ioo α β}.Finite) {a : ℝ} (ha : a ∈ Set.Ioo α β) :
    ContinuousOn (pointInd (a : ℂ)) S := by
  intro z hz
  by_cases hza : z = a
  · rw [hza]
    set F' : Set ℂ :=
      (fun x : ℝ => (x : ℂ)) '' ({x : ℝ | (x : ℂ) ∈ S ∧ x ∈ Set.Ioo α β} \ {a})
    have hF'c : IsClosed F' := (hfin.sdiff.image _).isClosed
    have haF' : (a : ℂ) ∉ F' := by
      rintro ⟨x, ⟨-, hxa⟩, hx⟩
      exact hxa (Complex.ofReal_injective hx)
    have hV : {w : ℂ | α < w.re ∧ w.re < β} ∩ F'ᶜ ∈ nhds (a : ℂ) := by
      refine IsOpen.mem_nhds ?_ ⟨⟨by simpa using ha.1, by simpa using ha.2⟩, haF'⟩
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter hF'c.isOpen_compl
    have hev : pointInd (a : ℂ) =ᶠ[nhdsWithin (a : ℂ) S] fun _ => 1 := by
      filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with w hw hwS
      have hwa : w = (a : ℂ) := by
        by_contra hne
        refine hw.2 ⟨w.re, ⟨⟨?_, hw.1⟩, fun h => hne ?_⟩, (hS w hwS).symm⟩
        · rw [← hS w hwS]; exact hwS
        · rw [hS w hwS, Set.mem_singleton_iff.mp h]
      simp [pointInd, hwa]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [pointInd])
  · have hev : pointInd (a : ℂ) =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [isOpen_ne.mem_nhds hza] with w hw
      simp [pointInd, hw]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

section Indicators

variable {m : ℕ} {μ : Fin m → ℝ}

/-- For distinct points `μ_k`: `1_{μ_k}(μ_j) = δ_{jk}`. -/
lemma pointInd_ofReal (hμ : Function.Injective μ) (j k : Fin m) :
    pointInd (μ k) (μ j) = if j = k then 1 else 0 := by
  simp [pointInd, Complex.ofReal_inj, hμ.eq_iff]

/-- For distinct points `μ_k`: `Σ_k f_k 1_{μ_k}(μ_j) = f_j`. -/
lemma sum_mul_pointInd_of_eq (hμ : Function.Injective μ) (f : Fin m → ℂ) (j : Fin m) :
    ∑ k, f k * pointInd (μ k) (μ j) = f j := by
  simp [pointInd_ofReal hμ]

/-- Away from the points `μ_k`: `Σ_k f_k 1_{μ_k}(z) = 0`. -/
lemma sum_mul_pointInd_of_ne (f : Fin m → ℂ) {z : ℂ} (hz : ∀ k, z ≠ μ k) :
    ∑ k, f k * pointInd (μ k) z = 0 := by
  simp [pointInd, hz]

/-- For distinct points `μ_k`: `1_{μ_k} 1_{μ_l} = δ_{kl} 1_{μ_k}`. -/
lemma pointInd_mul_pointInd (hμ : Function.Injective μ) (k l : Fin m) (z : ℂ) :
    pointInd (μ k) z * pointInd (μ l) z = if k = l then pointInd (μ k) z else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true]
    unfold pointInd
    split_ifs <;> simp
  · simp only [hkl, ite_false]
    unfold pointInd
    split_ifs with h₁ h₂
    · exact absurd (hμ (Complex.ofReal_injective (h₁.symm.trans h₂))) hkl
    all_goals simp

/-- The function `g(z) = z − Σ_k μ_k 1_{μ_k}(z)`; for distinct `μ_k` it vanishes at the points
`μ_k` and is the identity elsewhere. -/
def reducedFun (μ : Fin m → ℝ) (z : ℂ) : ℂ := z - ∑ k, (μ k : ℂ) * pointInd (μ k) z

/-- For distinct points `μ_k`: `g(μ_j) = 0`. -/
lemma reducedFun_apply_eq (hμ : Function.Injective μ) (j : Fin m) :
    reducedFun μ (μ j) = 0 := by
  rw [reducedFun, sum_mul_pointInd_of_eq hμ, sub_self]

/-- Away from the points `μ_k`: `g(z) = z`. -/
lemma reducedFun_apply_ne {z : ℂ} (hz : ∀ k, z ≠ μ k) : reducedFun μ z = z := by
  rw [reducedFun, sum_mul_pointInd_of_ne _ hz, sub_zero]

/-- `g` is continuous on any set on which the indicator functions `1_{μ_k}` are. -/
lemma continuousOn_reducedFun {S : Set ℂ} (hcont : ∀ k, ContinuousOn (pointInd (μ k)) S) :
    ContinuousOn (reducedFun μ) S :=
  continuousOn_id.sub (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hcont k))

/-- The partial fraction identity behind the decomposition, valid pointwise on all of `ℂ`
(with the convention `0⁻¹ = 0`). -/
lemma mul_inv_one_add_mul_eq (hμ : Function.Injective μ) (c z : ℂ) :
    z * (1 + c * z)⁻¹ = (∑ k, ((μ k : ℂ) / (1 + c * μ k)) * pointInd (μ k) z) +
      reducedFun μ z * (1 + c * reducedFun μ z)⁻¹ := by
  by_cases h : ∃ j, z = μ j
  · obtain ⟨j, rfl⟩ := h
    rw [sum_mul_pointInd_of_eq hμ, reducedFun_apply_eq hμ, zero_mul, add_zero, div_eq_mul_inv]
  · push Not at h
    rw [sum_mul_pointInd_of_ne _ h, reducedFun_apply_ne h, zero_add]

/-- If `1 + c z ≠ 0` on a set, then also `1 + c g(z) ≠ 0` there. -/
lemma one_add_mul_reducedFun_ne_zero_of_forall (hμ : Function.Injective μ) {S : Set ℂ} {c : ℂ}
    (hc : ∀ z ∈ S, 1 + c * z ≠ 0) {z : ℂ} (hz : z ∈ S) : 1 + c * reducedFun μ z ≠ 0 := by
  by_cases h : ∃ j, z = μ j
  · obtain ⟨j, rfl⟩ := h
    rw [reducedFun_apply_eq hμ, mul_zero, add_zero]
    exact one_ne_zero
  · push Not at h
    rw [reducedFun_apply_ne h]
    exact hc z hz

/-- On a real set `S` whose points in `(α, β)` are among the `μ_k`, the function `g` either
vanishes or is the identity at a real point outside `(α, β)`. -/
lemma reducedFun_cases (hμ : Function.Injective μ) {S : Set ℂ} (hS : ∀ z ∈ S, z = (z.re : ℂ))
    {α β : ℝ} (hμS : ∀ x : ℝ, (x : ℂ) ∈ S → x ∈ Set.Ioo α β → ∃ k, μ k = x)
    {z : ℂ} (hz : z ∈ S) :
    reducedFun μ z = 0 ∨ (reducedFun μ z = z ∧ z = (z.re : ℂ) ∧ z.re ∉ Set.Ioo α β) := by
  by_cases h : ∃ j, z = μ j
  · obtain ⟨j, rfl⟩ := h
    exact Or.inl (reducedFun_apply_eq hμ j)
  · push Not at h
    refine Or.inr ⟨reducedFun_apply_ne h, hS z hz, fun hre => ?_⟩
    obtain ⟨k, hk⟩ := hμS z.re (by rw [← hS z hz]; exact hz) hre
    exact h k (by rw [hk]; exact hS z hz)

/-- For `c` non-real or with `Re c ∈ (−1/α, −1/β)`: `1 + c g(z) ≠ 0` on `S`. -/
lemma one_add_mul_reducedFun_ne_zero (hμ : Function.Injective μ) {S : Set ℂ}
    (hS : ∀ z ∈ S, z = (z.re : ℂ)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hμS : ∀ x : ℝ, (x : ℂ) ∈ S → x ∈ Set.Ioo α β → ∃ k, μ k = x) {c : ℂ}
    (hc : c.im ≠ 0 ∨ (-1 / α < c.re ∧ c.re < -1 / β)) {z : ℂ} (hz : z ∈ S) :
    1 + c * reducedFun μ z ≠ 0 := by
  rcases reducedFun_cases hμ hS hμS hz with h₀ | ⟨h₁, hre, hout⟩
  · rw [h₀, mul_zero, add_zero]
    exact one_ne_zero
  · rw [h₁, hre]
    exact fun h => hout (mem_Ioo_of_one_add_mul_ofReal_eq_zero hα hαβ hc h)

end Indicators

/-! ### The continuous functional calculus -/

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- `1 + c f(a) = (1 + c f)(a)`. -/
lemma one_add_smul_cfc (f : ℂ → ℂ) (a : A) [IsStarNormal a] (c : ℂ)
    (hf : ContinuousOn f (spectrum ℂ a)) :
    1 + c • cfc f a = cfc (fun z => 1 + c * f z) a := by
  rw [cfc_const_add (1 : ℂ) (fun z => c * f z) a (continuousOn_const.mul hf),
    cfc_const_mul c f a hf, map_one]

/-- `1 + c f(a)` is invertible iff `1 + c f` does not vanish on the spectrum of `a`. -/
lemma isUnit_one_add_smul_cfc_iff (f : ℂ → ℂ) (a : A) [IsStarNormal a] (c : ℂ)
    (hf : ContinuousOn f (spectrum ℂ a)) :
    IsUnit (1 + c • cfc f a) ↔ ∀ z ∈ spectrum ℂ a, 1 + c * f z ≠ 0 := by
  rw [one_add_smul_cfc f a c hf, isUnit_cfc_iff (fun z => 1 + c * f z) a
    (continuousOn_const.add (continuousOn_const.mul hf))]

/-- `1 + c a` is invertible iff `1 + c z ≠ 0` on the spectrum of `a`. -/
lemma isUnit_one_add_smul_iff (a : A) [IsStarNormal a] (c : ℂ) :
    IsUnit (1 + c • a) ↔ ∀ z ∈ spectrum ℂ a, 1 + c * z ≠ 0 := by
  have h := isUnit_one_add_smul_cfc_iff (fun z => z) a c continuousOn_id
  rwa [cfc_id' ℂ a] at h

/-- `f(a) (1 + c f(a))⁻¹ = (f/(1 + c f))(a)` when `1 + c f` does not vanish on the spectrum. -/
lemma cfc_mul_ringInverse (f : ℂ → ℂ) (a : A) [IsStarNormal a] (c : ℂ)
    (hf : ContinuousOn f (spectrum ℂ a)) (h : ∀ z ∈ spectrum ℂ a, 1 + c * f z ≠ 0) :
    cfc f a * Ring.inverse (1 + c • cfc f a) = cfc (fun z => f z * (1 + c * f z)⁻¹) a := by
  have hf' : ContinuousOn (fun z => 1 + c * f z) (spectrum ℂ a) :=
    continuousOn_const.add (continuousOn_const.mul hf)
  rw [one_add_smul_cfc f a c hf, ← cfc_inv _ a h hf',
    ← cfc_mul f (fun z => (1 + c * f z)⁻¹) a hf (hf'.inv₀ h)]

/-- `(Σ_k r_k f_k)(a) = Σ_k r_k f_k(a)`. -/
lemma cfc_sum_mul {m : ℕ} (r : Fin m → ℂ) (f : Fin m → ℂ → ℂ) (a : A)
    (hf : ∀ k, ContinuousOn (f k) (spectrum ℂ a)) :
    cfc (fun z => ∑ k, r k * f k z) a = ∑ k, r k • cfc (f k) a := by
  have h : (fun z => ∑ k, r k * f k z) = ∑ k, fun z => r k * f k z := by
    funext z
    simp [Finset.sum_apply]
  rw [h, cfc_sum_univ (fun k z => r k * f k z) a (fun k => continuousOn_const.mul (hf k))]
  exact Finset.sum_congr rfl fun k _ => cfc_const_mul (r k) (f k) a (hf k)

end CStarAlgebra

/-- An element commuting with `b` commutes with `Ring.inverse b`. -/
lemma commute_ringInverse {M₀ : Type*} [MonoidWithZero M₀] {a b : M₀} (h : Commute a b) :
    Commute a (Ring.inverse b) := by
  by_cases hb : IsUnit b
  · rw [Ring.inverse_of_isUnit hb]
    exact Commute.units_inv_right (by rw [IsUnit.unit_spec]; exact h)
  · rw [Ring.inverse_non_unit b hb]
    exact Commute.zero_right a

/-! ### Orthogonal projections -/

/-- For mutually orthogonal self-adjoint idempotents `P_k`, `Σ_k ‖P_k b‖² ≤ ‖b‖²`. -/
lemma sum_norm_sq_le {m : ℕ} (P : Fin m → H →L[ℂ] H)
    (hP : ∀ k, ContinuousLinearMap.adjoint (P k) = P k)
    (hPP : ∀ k l, P k ∘L P l = if k = l then P k else 0) (b : H) :
    ∑ k, ‖P k b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  have key : ∀ Q : H →L[ℂ] H, ContinuousLinearMap.adjoint Q = Q → Q ∘L Q = Q →
      ∀ x, ‖Q x‖ ^ 2 = RCLike.re (inner ℂ x (Q x)) := by
    intro Q hQ hQQ x
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right, hQ,
      ← ContinuousLinearMap.comp_apply, hQQ]
  set Q : H →L[ℂ] H := ∑ k, P k with hQ
  have hQa : ContinuousLinearMap.adjoint Q = Q := by
    rw [hQ, map_sum]
    exact Finset.sum_congr rfl fun k _ => hP k
  have hQQ : Q ∘L Q = Q := by
    rw [← ContinuousLinearMap.mul_def, hQ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [ContinuousLinearMap.mul_def, hPP, ite_eq_left rfl]
    · intro l _ hlk
      rw [ContinuousLinearMap.mul_def, hPP, ite_eq_right (Ne.symm hlk)]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h₁ : ∑ k, ‖P k b‖ ^ 2 = ‖Q b‖ ^ 2 := by
    rw [key Q hQa hQQ b,
      Finset.sum_congr rfl fun k _ => key (P k) (hP k) (by rw [hPP, ite_eq_left rfl]) b,
      hQ, sum_apply, inner_sum, map_sum]
  have h₂ : ‖Q b‖ ≤ ‖b‖ := by
    have h₃ : ‖Q b‖ ^ 2 ≤ ‖b‖ * ‖Q b‖ := by
      rw [key Q hQa hQQ b]
      exact re_inner_le_norm b (Q b)
    rcases (norm_nonneg (Q b)).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      exact norm_nonneg b
    · nlinarith
  rw [h₁]
  exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2

end WindowDecomp

open WindowDecomp in
/-- **Spectral decomposition near finitely many spectral points in a window.** -/
theorem selfAdjoint_window_decomp (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β)
    (hfin : {μ : ℝ | (μ : ℂ) ∈ spectrum ℂ T ∧ μ ∈ Set.Ioo α β}.Finite) :
    ∃ (m : ℕ) (μ : Fin m → ℝ) (P : Fin m → H →L[ℂ] H) (R : ℂ → H →L[ℂ] H),
      (∀ k, μ k ∈ Set.Ioo α β) ∧
      (∀ k, ContinuousLinearMap.adjoint (P k) = P k) ∧
      (∀ k l, P k ∘L P l = if k = l then P k else 0) ∧
      (∀ b : H, ∑ k, ‖P k b‖ ^ 2 ≤ ‖b‖ ^ 2) ∧
      (∀ c : ℂ, IsUnit (1 + c • T) →
        (∀ k, 1 + c * μ k ≠ 0) ∧
        T ∘L Ring.inverse (1 + c • T) = (∑ k, ((μ k : ℂ) / (1 + c * μ k)) • P k) + R c) ∧
      (∀ c : ℂ, (c.im ≠ 0 ∨ (-1 / α < c.re ∧ c.re < -1 / β)) → (∀ k, 1 + c * μ k ≠ 0) →
        IsUnit (1 + c • T)) ∧
      (∀ c : ℂ, (c.im ≠ 0 ∨ (-1 / α < c.re ∧ c.re < -1 / β)) → DifferentiableAt ℂ R c) ∧
      (∀ c : ℂ, ContinuousLinearMap.adjoint (R c) = R (conj c)) ∧
      (∀ c : ℝ, -1 / α < c → c < -1 / β → ‖R c‖ ≤ 1 / min (1 / α + c) (-c - 1 / β)) := by
  classical
  have : IsStarNormal T := hT.isStarNormal
  have hS : ∀ z ∈ spectrum ℂ T, z = (z.re : ℂ) := fun z hz => hT.mem_spectrum_eq_re hz
  obtain ⟨m, μ, hμ, hrange⟩ : ∃ (m : ℕ) (μ : Fin m → ℝ), Function.Injective μ ∧
      Set.range μ = {μ : ℝ | (μ : ℂ) ∈ spectrum ℂ T ∧ μ ∈ Set.Ioo α β} := by
    obtain ⟨m, f, hf⟩ := hfin.fin_embedding
    exact ⟨m, f, f.injective, hf⟩
  have hμmem : ∀ k, (μ k : ℂ) ∈ spectrum ℂ T ∧ μ k ∈ Set.Ioo α β := fun k => by
    have h : μ k ∈ Set.range μ := ⟨k, rfl⟩
    rwa [hrange] at h
  have hμS : ∀ x : ℝ, (x : ℂ) ∈ spectrum ℂ T → x ∈ Set.Ioo α β → ∃ k, μ k = x :=
    fun x hxS hx => by
      have h : x ∈ Set.range μ := by rw [hrange]; exact ⟨hxS, hx⟩
      exact h
  have hcont : ∀ k, ContinuousOn (pointInd (μ k)) (spectrum ℂ T) :=
    fun k => continuousOn_pointInd hS hfin (hμmem k).2
  have hgc : ContinuousOn (reducedFun μ) (spectrum ℂ T) := continuousOn_reducedFun hcont
  have hPsa : ∀ k, ContinuousLinearMap.adjoint (cfc (pointInd (μ k)) T) =
      cfc (pointInd (μ k)) T := by
    intro k
    rw [← ContinuousLinearMap.star_eq_adjoint, ← cfc_star]
    congr 1
    funext z
    unfold pointInd
    split_ifs <;> simp
  have hPmul : ∀ k l, cfc (pointInd (μ k)) T ∘L cfc (pointInd (μ l)) T =
      if k = l then cfc (pointInd (μ k)) T else 0 := by
    intro k l
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul _ _ T (hcont k) (hcont l)]
    simp_rw [pointInd_mul_pointInd hμ k l]
    by_cases hkl : k = l
    · simp only [hkl, ite_true]
    · simp only [hkl, ite_false]
      exact cfc_const_zero ℂ T
  have hT'sa : star (cfc (reducedFun μ) T) = cfc (reducedFun μ) T := by
    rw [← cfc_star]
    refine cfc_congr fun z hz => ?_
    rcases reducedFun_cases hμ hS hμS hz with h₀ | ⟨h₁, hre, -⟩
    · rw [h₀, star_zero]
    · rw [h₁, hre, Complex.star_def, Complex.conj_ofReal]
  refine ⟨m, μ, fun k => cfc (pointInd (μ k)) T,
    fun c => cfc (reducedFun μ) T * Ring.inverse (1 + c • cfc (reducedFun μ) T),
    fun k => (hμmem k).2, hPsa, hPmul, sum_norm_sq_le _ hPsa hPmul, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hspec : ∀ z ∈ spectrum ℂ T, 1 + c * z ≠ 0 := (isUnit_one_add_smul_iff T c).mp hc
    refine ⟨fun k => hspec _ (hμmem k).1, ?_⟩
    have hspec' : ∀ z ∈ spectrum ℂ T, 1 + c * reducedFun μ z ≠ 0 :=
      fun z hz => one_add_mul_reducedFun_ne_zero_of_forall hμ hspec hz
    have h₁ : T ∘L Ring.inverse (1 + c • T) = cfc (fun z => z * (1 + c * z)⁻¹) T := by
      have h := cfc_mul_ringInverse (fun z => z) T c continuousOn_id hspec
      rw [cfc_id' ℂ T] at h
      rw [← ContinuousLinearMap.mul_def, h]
    have h₂ := cfc_mul_ringInverse (reducedFun μ) T c hgc hspec'
    have h₃ : (fun z => z * (1 + c * z)⁻¹) = fun z =>
        (∑ k, ((μ k : ℂ) / (1 + c * μ k)) * pointInd (μ k) z) +
          reducedFun μ z * (1 + c * reducedFun μ z)⁻¹ :=
      funext (mul_inv_one_add_mul_eq hμ c)
    have hA : ContinuousOn (fun z => ∑ k, ((μ k : ℂ) / (1 + c * μ k)) * pointInd (μ k) z)
        (spectrum ℂ T) :=
      continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hcont k)
    have hB : ContinuousOn (fun z => reducedFun μ z * (1 + c * reducedFun μ z)⁻¹)
        (spectrum ℂ T) :=
      hgc.mul ((continuousOn_const.add (continuousOn_const.mul hgc)).inv₀ hspec')
    simp only
    rw [h₁, h₂, h₃, cfc_add T _ _ hA hB, cfc_sum_mul _ _ T hcont]
  · intro c hc hk
    refine (isUnit_one_add_smul_iff T c).mpr fun z hz h => ?_
    rw [hS z hz] at h
    obtain ⟨k, hk'⟩ := hμS z.re (by rw [← hS z hz]; exact hz)
      (mem_Ioo_of_one_add_mul_ofReal_eq_zero hα hαβ hc h)
    exact hk k (by rw [hk']; exact h)
  · intro c hc
    have hunit : IsUnit (1 + c • cfc (reducedFun μ) T) :=
      (isUnit_one_add_smul_cfc_iff _ T c hgc).mpr fun z hz =>
        one_add_mul_reducedFun_ne_zero hμ hS hα hαβ hμS hc hz
    have hd : DifferentiableAt ℂ (fun c : ℂ => 1 + c • cfc (reducedFun μ) T) c :=
      (differentiableAt_const _).add (differentiableAt_fun_id.smul_const _)
    exact (differentiableAt_const _).mul (hd.inverse hunit)
  · intro c
    simp only
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ← Ring.inverse_star, star_add, star_one,
      star_smul, hT'sa, Complex.star_def]
    exact (commute_ringInverse ((Commute.one_right _).add_right
      ((Commute.refl _).smul_right _))).eq.symm
  · intro c hc₁ hc₂
    have hc : (c : ℂ).im ≠ 0 ∨ (-1 / α < (c : ℂ).re ∧ (c : ℂ).re < -1 / β) :=
      Or.inr ⟨by simpa using hc₁, by simpa using hc₂⟩
    have hspec' : ∀ z ∈ spectrum ℂ T, 1 + (c : ℂ) * reducedFun μ z ≠ 0 := fun z hz =>
      one_add_mul_reducedFun_ne_zero hμ hS hα hαβ hμS hc hz
    have hδ : 0 < min (1 / α + c) (-c - 1 / β) := by
      have h₁ : -1 / α = -(1 / α) := by ring
      have h₂ : -1 / β = -(1 / β) := by ring
      exact lt_min (by linarith) (by linarith)
    simp only
    rw [cfc_mul_ringInverse _ T _ hgc hspec']
    refine norm_cfc_le (one_div_pos.mpr hδ).le fun z hz => ?_
    rcases reducedFun_cases hμ hS hμS hz with h₀ | ⟨h₁, hre, hout⟩
    · rw [h₀, zero_mul, norm_zero]
      exact (one_div_pos.mpr hδ).le
    · rw [h₁, hre]
      by_cases hx₀ : z.re = 0
      · rw [hx₀, Complex.ofReal_zero, zero_mul, norm_zero]
        exact (one_div_pos.mpr hδ).le
      · have h1cx : 1 + c * z.re ≠ 0 := fun h =>
          hout (mem_Ioo_of_one_add_mul_eq_zero hα hαβ hc₁ hc₂ h)
        have key := min_mul_abs_le_abs_one_add_mul (c := c) hα hαβ hout hx₀
        rw [show (1 : ℂ) + (c : ℂ) * (z.re : ℂ) = ((1 + c * z.re : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_inv, ← div_eq_mul_inv, div_le_div_iff₀ (abs_pos.mpr h1cx) hδ]
        linarith

end LTSmallExp.Comparison
