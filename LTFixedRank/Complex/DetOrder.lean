import Mathlib

/-!
# Order of a determinant zero equals the nullity

Paper §6.4: at a real zero of `det (-M)`, "the strictly negative derivative on the charge
nullspace implies the order of the determinant zero is its nullity". We prove this for any
matrix family analytic near `z₀`, in a basis-free form: if the columns of `J` are an orthonormal
family (`Jᴴ J = 1`) containing the kernel of `M z₀` in their span, `Jᴴ M z₀ = 0`, and the
compression `Jᴴ M'(z₀) J` is nonsingular, then `det M` has a zero of order exactly `m` (the number
of columns of `J`) at `z₀`.

For real symmetric `M z₀`, take for `J` an orthonormal basis of the kernel: then `Jᴴ M z₀ = 0` by
symmetry, and a definite derivative on the kernel makes `Jᴴ M'(z₀) J` nonsingular.

The proof factors `M z = ((z - z₀) P + (1 - P)) K z` with `P = J Jᴴ` and `K` analytic,
`K z₀` invertible, and `det ((z - z₀) P + 1 - P) = (z - z₀) ^ m` by Sylvester's identity.

Hypotheses are entrywise, so no norm on matrices is involved.
-/

open Complex Set Filter Matrix

namespace LTFixedRank

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The entrywise derivative of a matrix family. -/
noncomputable def matDeriv (M : ℂ → Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => deriv (fun w => M w i j) z

lemma differentiableOn_det {K : ℂ → Matrix n n ℂ} {U : Set ℂ}
    (hK : ∀ i j, DifferentiableOn ℂ (fun z => K z i j) U) :
    DifferentiableOn ℂ (fun z => (K z).det) U := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have := hK
  fun_prop

/-- **Order of a determinant zero equals the nullity.** -/
theorem analyticOrderNatAt_det_eq {m : ℕ} {M : ℂ → Matrix n n ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) U)
    (J : Matrix n (Fin m) ℂ) (hJ : Jᴴ * J = 1) (hJM : Jᴴ * M z₀ = 0)
    (hker : ∀ v, M z₀ *ᵥ v = 0 → ∃ w, v = J *ᵥ w)
    (hdet : (Jᴴ * matDeriv M z₀ * J).det ≠ 0) :
    analyticOrderNatAt (fun z => (M z).det) z₀ = m := by
  set M₀ := M z₀
  set P := J * Jᴴ with hPdef
  set D' := matDeriv M z₀
  set M₁ : ℂ → Matrix n n ℂ := fun z => Matrix.of fun i j => dslope (fun w => M w i j) z₀ z
  have hM₁ : ∀ i j, DifferentiableOn ℂ (fun z => M₁ z i j) U := by
    intro i j
    simpa [M₁] using (Complex.differentiableOn_dslope (hU.mem_nhds hz₀)).2 (hM i j)
  have hM₁z₀ : M₁ z₀ = D' := by
    ext i j; simp [M₁, D', matDeriv, dslope_same]
  have hsplit : ∀ z, M z = M₀ + (z - z₀) • M₁ z := by
    intro z; ext i j
    have := sub_smul_dslope (fun w => M w i j) z₀ z
    simp only [smul_eq_mul] at this
    simp only [M₁, M₀, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination -this
  have hPP : P * P = P := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hPM₀ : P * M₀ = 0 := by
    rw [hPdef, Matrix.mul_assoc, hJM, Matrix.mul_zero]
  set K : ℂ → Matrix n n ℂ := fun z => P * M₁ z + M₀ + (z - z₀) • ((1 - P) * M₁ z)
  have hfac : ∀ z, M z = ((z - z₀) • P + (1 - P)) * K z := by
    intro z
    have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_zero]
    have hQM₀ : (1 - P) * M₀ = M₀ := by rw [Matrix.sub_mul, Matrix.one_mul, hPM₀, sub_zero]
    rw [hsplit z]
    simp only [K, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hPP, hPM₀, hQP, hPQ, hQQ, hQM₀, smul_zero, add_zero,
      zero_add]
    rw [Matrix.sub_mul (1 : Matrix n n ℂ) P (M₁ z), Matrix.one_mul]
    module
  have hdetD : ∀ z, ((z - z₀) • P + (1 - P)).det = (z - z₀) ^ m := by
    intro z
    have e : (z - z₀) • P + (1 - P) = 1 + ((z - z₀ - 1) • J) * Jᴴ := by
      rw [Matrix.smul_mul, ← hPdef]; module
    rw [e, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hJ,
      show (1 : Matrix (Fin m) (Fin m) ℂ) + (z - z₀ - 1) • 1 = (z - z₀) • 1 by
        rw [sub_smul, one_smul]; abel,
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdetM : (fun z => (M z).det) = (· - z₀) ^ m * fun z => (K z).det := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hfac z, Matrix.det_mul, hdetD]
  have hK : ∀ i j, DifferentiableOn ℂ (fun z => K z i j) U := by
    intro i j
    simp only [K, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have := hM₁
    fun_prop
  have hKa : AnalyticAt ℂ (fun z => (K z).det) z₀ :=
    (differentiableOn_det hK).analyticAt (hU.mem_nhds hz₀)
  have hK₀ : (K z₀).det ≠ 0 := by
    have hKz₀ : K z₀ = P * D' + M₀ := by
      simp [K, hM₁z₀]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hKz₀, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hv
    have h1 : Jᴴ *ᵥ (D' *ᵥ v) = 0 := by
      have := congrArg (Jᴴ *ᵥ ·) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      simpa only [hPdef, ← Matrix.mul_assoc, hJ, Matrix.one_mul, hJM, Matrix.zero_mulVec,
        add_zero, Matrix.mulVec_mulVec] using this
    have h2 : M₀ *ᵥ v = 0 := by
      rw [hPdef, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, zero_add] at hv
      exact hv
    obtain ⟨w, rfl⟩ := hker v h2
    have hw0 : w ≠ 0 := by rintro rfl; exact hv0 (Matrix.mulVec_zero J)
    apply hdet
    exact Matrix.exists_mulVec_eq_zero_iff.1
      ⟨w, hw0, by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact h1⟩
  have hmono : AnalyticAt ℂ ((· - z₀) ^ m) z₀ := by fun_prop
  have hmono' : analyticOrderAt ((· - z₀) ^ m) z₀ = m := analyticOrderAt_centeredMonomial
  have hKord : analyticOrderAt (fun z => (K z).det) z₀ = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr hK₀)
  rw [hdetM, analyticOrderNatAt_mul hmono hKa (by rw [hmono']; exact ENat.natCast_ne_top m)
    (by rw [hKord]; exact ENat.zero_ne_top)]
  simp [analyticOrderNatAt, hmono', hKord]

end LTFixedRank
