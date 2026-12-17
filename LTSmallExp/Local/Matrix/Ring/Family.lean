import LTSmallExp.Local.Matrix.Ring.Blocks
import LTSmallExp.Local.Matrix.Modes
import LTSmallExp.Local.Matrix.Field

/-!
# The matrices `M(e^z)` of (ring) above the real axis (paper, Section 4, lines 683–699)

For `z` in the strip `|Im z| < π/2`, `M(e^z) = markMatC s x z` has diagonal entries `s_i − z` and
off-diagonal entries `K₀(e^z |x_i − x_j|)`; it is holomorphic, symmetric, and equal to the real
matrix `M(k)`, `k = e^t`, at real `z = t` (`StripSchur.lean`).

* `imNeg_markMatC` (from (field)): `Im M_S(e^z) ≤ −c Im(e^{2z})` on every subcollection `S`, for
  `0 ≤ Im z < π/4` and `Re z ≤ 1`.
* `singularValue_cross_le` (from (sv)): for a split `S = I ∪ (S ∖ I)` across an empty annulus
  `R₁ < |x − c| < R₂`, the cross blocks `K = M_S − M_d` satisfy
  `s_j(K) ≤ C (1 + R₂)/((Re e^z)³ (R₂ − R₁)) e^{−j (R₂ − R₁)/(8 R₂)}`. The block `(I, S ∖ I)` is
  the coupling matrix of (sv) at `k = e^z`; the block `(S ∖ I, I)` is the conjugate transpose of
  the coupling matrix at `k̄` (`K₀(w̄) = conj K₀(w)`), and `s_{2j}(K) ≤ s_j(K_{12}) + s_j(K_{21})`.
-/

open Matrix Complex
open scoped ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)

section Family

variable {ι : Type*} [DecidableEq ι]

theorem transpose_markMatC (s : ι → ℝ) (x : ι → Plane) (z : ℂ) :
    (markMatC s x z)ᵀ = markMatC s x z := by
  ext i j
  exact markMatC_symm s x z j i

theorem isSymm_markMat (s : ι → ℝ) (x : ι → Plane) (k : ℝ) : (markMat s x k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, markMat, Trace.markMatrix, Trace.yukawaMatrix,
    Matrix.of_apply]
  by_cases h : i = j
  · subst h
    rfl
  · simp only [h, Ne.symm h, ↓reduceIte, norm_sub_rev]

end Family

/-- **`Im M_S(e^z) ≤ −c Im(e^{2z})`** (paper, lines 620–621, from (field)) on any subcollection
`S`, for `0 ≤ Im z < π/4` and `Re z ≤ 1`. -/
theorem imNeg_markMatC {csep : ℝ} (hcsep : 0 < csep) : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) → ∀ (S : Finset ι) (z : ℂ),
        0 ≤ z.im → z.im < π / 4 → z.re ≤ 1 →
        ImNeg (c * ((Complex.exp z) ^ 2).im)
          ((markMatC s x z).submatrix (Subtype.val : S → ι) Subtype.val) := by
  obtain ⟨c, hc, h⟩ := neg_im_form_ge hcsep
  refine ⟨c, hc, ?_⟩
  intro ι _ _ s x hx S z hz0 hz1 hzre
  have hk1 := abs_exp_im_lt_re hz0 hz1
  have hk2 := norm_exp_le_four hzre
  have hk3 : 0 ≤ ((Complex.exp z) ^ 2).im := by
    rw [exp_sq_im_eq]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  refine imNeg_of_im_form ?_ fun a => ?_
  · rw [Matrix.transpose_submatrix, transpose_markMatC]
  · refine h (fun i : S => x i) (fun i j hij => ?_) _ hk1 hk2 hk3 _ (fun i j hij => ?_)
      (fun i => ?_) a
    · rw [← dist_eq_norm]
      exact hx i j fun h' => hij (Subtype.ext h')
    · exact markMatC_off s x z fun h' => hij (Subtype.ext h')
    · rw [Matrix.submatrix_apply, markMatC_diag,
        arg_exp_eq (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      simp

/-- **The cross blocks of a split across an empty annulus** (paper, lines 683–699, from (sv)). -/
theorem singularValue_cross_le {csep : ℝ} (hcsep : 0 < csep) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (S I : Finset ι) (c : Plane) (R₁ R₂ : ℝ),
        (∀ i ∈ I, dist (x i) c ≤ R₁) → (∀ i ∈ S, i ∉ I → R₂ ≤ dist (x i) c) →
        0 < R₁ → R₁ < R₂ → ∀ z : ℂ, 0 ≤ z.im → z.im < π / 4 → z.re ≤ 1 → ∀ j : ℕ,
          singularValue ((markMatC s x z).submatrix (Subtype.val : S → ι) Subtype.val -
              decoupleMat (markMatC s x z) S I) j ≤
            C * (1 + R₂) / ((Complex.exp z).re ^ 3 * (R₂ - R₁)) *
              Real.exp (-((j : ℝ) * (R₂ - R₁) / (8 * R₂))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := singularValue_coupling_le_exp hcsep
  refine ⟨6 * C₁, by positivity, ?_⟩
  intro ι _ _ s x hx S I c R₁ R₂ hI hout hR₁ hR₁₂ z hz0 hz1 hzre j
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  set δ := R₂ - R₁ with hδ
  have hδ0 : 0 < δ := by linarith
  set M := markMatC s x z with hM
  set k := Complex.exp z with hk
  have hkim : |k.im| ≤ k.re := (abs_exp_im_lt_re hz0 hz1).le
  have hkre : 0 < k.re := lt_of_le_of_lt (abs_nonneg _) (abs_exp_im_lt_re hz0 hz1)
  have hk4 : ‖k‖ ≤ 4 := norm_exp_le_four hzre
  have hkre' : 0 < (conj k).re := by rwa [Complex.conj_re]
  have hkim' : |(conj k).im| ≤ (conj k).re := by rwa [Complex.conj_re, Complex.conj_im, abs_neg]
  have hk4' : ‖conj k‖ ≤ 4 := by rwa [Complex.norm_conj]
  set Λ := (1 + R₂) / (k.re ^ 3 * δ) with hΛ
  have hΛ0 : 0 ≤ Λ := div_nonneg (by linarith) (by positivity)
  let I' := {a : S // (a : ι) ∈ I}
  let J' := {b : S // (b : ι) ∉ I}
  have hin : ∀ a : I', ‖x a.1.1 - c‖ ≤ R₁ := fun a => by
    rw [← dist_eq_norm]
    exact hI _ a.2
  have hex : ∀ b : J', R₂ ≤ ‖x b.1.1 - c‖ := fun b => by
    rw [← dist_eq_norm]
    exact hout _ b.1.2 b.2
  have hsepI : ∀ a a' : I', a ≠ a' → csep ≤ ‖x a.1.1 - x a'.1.1‖ := fun a a' h' => by
    rw [← dist_eq_norm]
    exact hx _ _ fun h'' => h' (Subtype.ext (Subtype.ext h''))
  have hsepJ : ∀ b b' : J', b ≠ b' → csep ≤ ‖x b.1.1 - x b'.1.1‖ := fun b b' h' => by
    rw [← dist_eq_norm]
    exact hx _ _ fun h'' => h' (Subtype.ext (Subtype.ext h''))
  have hne : ∀ (a : I') (b : J'), (a.1 : ι) ≠ b.1 := fun a b h' => b.2 (h' ▸ a.2)
  -- the two cross blocks
  set P : Matrix S S ℂ := Matrix.of fun a b => if (a : ι) ∈ I ∧ (b : ι) ∉ I then M a b else 0
    with hP
  set Q : Matrix S S ℂ := Matrix.of fun a b => if (a : ι) ∉ I ∧ (b : ι) ∈ I then M a b else 0
    with hQ
  have hKPQ : M.submatrix (Subtype.val : S → ι) Subtype.val - decoupleMat M S I = P + Q := by
    ext a b
    simp only [hP, hQ, Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, decoupleMat,
      Matrix.of_apply]
    by_cases ha : (a : ι) ∈ I <;> by_cases hb : (b : ι) ∈ I <;> simp [ha, hb]
  have hPle : ∀ i, singularValue P i ≤ C₁ * Λ * Real.exp (-((i : ℝ) * δ / (4 * R₂))) := by
    intro i
    have h1 := singularValue_le_submatrix (fun a : S => (a : ι) ∈ I) (fun b : S => (b : ι) ∉ I)
      P (fun a b hab => by
        simp only [hP, Matrix.of_apply]
        exact ite_eq_right_iff.2 fun h => absurd h hab) i
    have e : P.submatrix (Subtype.val : I' → S) (Subtype.val : J' → S) =
        Matrix.of fun (a : I') (b : J') => besselK0C (k * ‖x a.1.1 - x b.1.1‖) := by
      ext a b
      simp only [hP, hM, Matrix.submatrix_apply, Matrix.of_apply, a.2, b.2, not_false_eq_true,
        and_self, ↓reduceIte, markMatC, hne a b, hk]
    rw [e] at h1
    refine h1.trans ?_
    have h2 := h₁ (fun a : I' => x a.1.1) (fun b : J' => x b.1.1) c R₁ R₂ k hR₁ hR₁₂ hin hex
      hsepI hsepJ hkre hkim hk4 i
    calc _ ≤ _ := h2
      _ = C₁ * Λ * Real.exp (-((i : ℝ) * δ / (4 * R₂))) := by
        rw [hΛ]
        ring
  have hQle : ∀ i, singularValue Q i ≤ C₁ * Λ * Real.exp (-((i : ℝ) * δ / (4 * R₂))) := by
    intro i
    have h1 := singularValue_le_submatrix (fun a : S => (a : ι) ∉ I) (fun b : S => (b : ι) ∈ I)
      Q (fun a b hab => by
        simp only [hQ, Matrix.of_apply]
        exact ite_eq_right_iff.2 fun h => absurd h hab) i
    have e : (Q.submatrix (Subtype.val : J' → S) (Subtype.val : I' → S))ᴴ =
        Matrix.of fun (a : I') (b : J') => besselK0C (conj k * ‖x a.1.1 - x b.1.1‖) := by
      ext a b
      simp only [hQ, hM, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.of_apply,
        a.2, b.2, not_false_eq_true, and_self, ↓reduceIte, markMatC, (hne a b).symm, hk]
      rw [Complex.star_def, ← besselK0C_conj, map_mul, Complex.conj_ofReal, norm_sub_rev]
    rw [← singularValue_conjTranspose
      (Q.submatrix (Subtype.val : J' → S) (Subtype.val : I' → S)), e] at h1
    refine h1.trans ?_
    have h2 := h₁ (fun a : I' => x a.1.1) (fun b : J' => x b.1.1) c R₁ R₂ (conj k) hR₁ hR₁₂
      hin hex hsepI hsepJ hkre' hkim' hk4' i
    calc _ ≤ _ := h2
      _ = C₁ * Λ * Real.exp (-((i : ℝ) * δ / (4 * R₂))) := by
        rw [hΛ, Complex.conj_re]
        ring
  -- combine: `s_j(K) ≤ s_{2⌊j/2⌋}(K) ≤ s_{⌊j/2⌋}(P) + s_{⌊j/2⌋}(Q)`
  set i := j / 2 with hi
  have hji : (j : ℝ) ≤ 2 * i + 1 := by
    have : j ≤ 2 * i + 1 := by omega
    exact_mod_cast this
  have hexp : Real.exp (-((i : ℝ) * δ / (4 * R₂))) ≤
      3 * Real.exp (-((j : ℝ) * δ / (8 * R₂))) := by
    have hδR : δ / (8 * R₂) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h1 : -((i : ℝ) * δ / (4 * R₂)) ≤ 1 + -((j : ℝ) * δ / (8 * R₂)) := by
      have e : (j : ℝ) * δ / (8 * R₂) - (i : ℝ) * δ / (4 * R₂) =
          ((j : ℝ) - 2 * i) * (δ / (8 * R₂)) := by
        field_simp
        ring
      have h2 : ((j : ℝ) - 2 * i) * (δ / (8 * R₂)) ≤ 1 * (δ / (8 * R₂)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc Real.exp (-((i : ℝ) * δ / (4 * R₂))) ≤ Real.exp (1 + -((j : ℝ) * δ / (8 * R₂))) :=
          Real.exp_le_exp.2 h1
      _ = Real.exp 1 * Real.exp (-((j : ℝ) * δ / (8 * R₂))) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-((j : ℝ) * δ / (8 * R₂))) := by
          gcongr
          linarith [Real.exp_one_lt_d9]
  calc singularValue (M.submatrix (Subtype.val : S → ι) Subtype.val - decoupleMat M S I) j
      ≤ singularValue (P + Q) (i + i) := by
        rw [hKPQ]
        exact singularValue_antitone _ (by omega)
    _ ≤ singularValue P i + singularValue Q i := singularValue_add_le P Q i i
    _ ≤ C₁ * Λ * Real.exp (-((i : ℝ) * δ / (4 * R₂))) +
          C₁ * Λ * Real.exp (-((i : ℝ) * δ / (4 * R₂))) := add_le_add (hPle i) (hQle i)
    _ ≤ 2 * (C₁ * Λ) * (3 * Real.exp (-((j : ℝ) * δ / (8 * R₂)))) := by
        have : 0 ≤ C₁ * Λ := mul_nonneg hC₁.le hΛ0
        nlinarith
    _ = 6 * C₁ * (1 + R₂) / (k.re ^ 3 * δ) * Real.exp (-((j : ℝ) * δ / (8 * R₂))) := by
        rw [hΛ]
        ring

end LTSmallExp.Local
