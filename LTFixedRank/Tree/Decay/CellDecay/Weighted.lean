import LTFixedRank.Tree.Completions.Columns

/-!
# Weighted decay of a fixed vector off a group of sites

Paper, Section 6.6, second paragraph: if `ψ = A ψ` on the site space, `1 - A_SS` is coercive on
the complement `S` of the group (`c ‖y‖ ≤ ‖(1 - A_SS) y‖`), and conjugation of `A_SS` by scalar
weights `ω_l > 0` changes it by at most `δ < c`, then the weighted cell vectors satisfy
`ω_l ‖ψ_l‖ ≤ ‖f‖ / (c - δ)` with the weighted source `f_l = ω_l Σ_{k ∉ S} A_{lk} ψ_k`
(`weighted_decay`).
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- Coercive operator plus small perturbation: `x = P x + B x + f` gives `‖x‖ ≤ ‖f‖/(c - δ)`. -/
lemma norm_le_of_coercive {H : Type*} [NormedAddCommGroup H] {P B : H → H} {x f : H} {c δ : ℝ}
    (hcoer : c * ‖x‖ ≤ ‖x - P x‖) (hB : ‖B x‖ ≤ δ * ‖x‖) (hδ : δ < c)
    (hx : x = P x + B x + f) : ‖x‖ ≤ ‖f‖ / (c - δ) := by
  have h1 : x - P x = B x + f := by
    rw [sub_eq_iff_eq_add]; nth_rewrite 1 [hx]; abel
  rw [h1] at hcoer
  have := norm_add_le (B x) f
  rw [le_div_iff₀ (by linarith)]
  nlinarith

variable {q : ℕ}

/-- The weighted restriction `l ↦ ω_l ψ_l` on `S`, zero off `S`. -/
def weightedRestrict (S : Finset (Fin q)) (ω : Fin q → ℝ) (ψ : SiteSpace q) : SiteSpace q :=
  WithLp.toLp 2 fun l => if l ∈ S then ω l • ψ l else 0

/-- The weighted source `l ↦ ω_l Σ_{k ∉ S} A_{lk} ψ_k` on `S`, zero off `S`. -/
def weightedSource (A : Fin q → Fin q → L2 →L[ℝ] L2) (S : Finset (Fin q)) (ω : Fin q → ℝ)
    (ψ : SiteSpace q) : SiteSpace q :=
  WithLp.toLp 2 fun l => if l ∈ S then ω l • ∑ k ∈ Sᶜ, A l k (ψ k) else 0

/-- The conjugation defect `(ω_l/ω_k - 1) A_{lk}`. -/
def conjDefect (A : Fin q → Fin q → L2 →L[ℝ] L2) (ω : Fin q → ℝ) (l k : Fin q) : L2 →L[ℝ] L2 :=
  (ω l / ω k - 1) • A l k

/-- **Weighted decay of a fixed vector.** -/
theorem weighted_decay (A : Fin q → Fin q → L2 →L[ℝ] L2) (S : Finset (Fin q)) (ω : Fin q → ℝ)
    (hω : ∀ l, 0 < ω l) (ψ : SiteSpace q) (hψ : blockOp A Finset.univ ψ = ψ) {c δ : ℝ}
    (hcoer : ∀ y : SiteSpace q, (∀ l, l ∉ S → y l = 0) → c * ‖y‖ ≤ ‖y - blockOp A S y‖)
    (hpert : ∀ y : SiteSpace q, (∀ l, l ∉ S → y l = 0) →
      ‖blockOp (conjDefect A ω) S y‖ ≤ δ * ‖y‖)
    (hδ : δ < c) (l : Fin q) (hl : l ∈ S) :
    ω l * ‖ψ l‖ ≤ ‖weightedSource A S ω ψ‖ / (c - δ) := by
  set x := weightedRestrict S ω ψ
  have hxS : ∀ l, l ∉ S → x l = 0 := fun l hl => by
    simp [x, weightedRestrict, hl]
  have hfix : ∀ l, ψ l = ∑ k, A l k (ψ k) := fun l => by
    have := congrArg (fun z : SiteSpace q => z l) hψ
    simp only [blockOp_apply, Finset.mem_univ, ite_true] at this
    exact this.symm
  have hx : x = blockOp A S x + blockOp (conjDefect A ω) S x + weightedSource A S ω ψ := by
    ext1 l'
    simp only [PiLp.add_apply, blockOp_apply]
    by_cases hl' : l' ∈ S
    · simp only [hl', ite_true, x, weightedRestrict, weightedSource, conjDefect,
        smul_apply]
      have e1 : ∑ k ∈ S, A l' k (if k ∈ S then ω k • ψ k else 0) =
          ∑ k ∈ S, ω k • A l' k (ψ k) :=
        Finset.sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte, map_smul]
      have e2 : ∑ k ∈ S, (ω l' / ω k - 1) • A l' k (if k ∈ S then ω k • ψ k else 0) =
          ∑ k ∈ S, (ω l' - ω k) • A l' k (ψ k) :=
        Finset.sum_congr rfl fun k hk => by
          simp only [hk, ↓reduceIte, map_smul, smul_smul]
          congr 1
          field_simp [(hω k).ne']
      rw [e1, e2, ← Finset.sum_add_distrib]
      have e3 : ∑ k ∈ S, (ω k • A l' k (ψ k) + (ω l' - ω k) • A l' k (ψ k)) =
          ω l' • ∑ k ∈ S, A l' k (ψ k) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← add_smul]; congr 1; ring
      rw [e3, ← smul_add, Finset.sum_add_sum_compl, ← hfix]
    · simp [hl', x, weightedRestrict, weightedSource]
  have hbound := norm_le_of_coercive (hcoer x hxS) (hpert x hxS) hδ hx
  have hcomp : ‖x l‖ ≤ ‖x‖ := PiLp.norm_apply_le x l
  have hxl : x l = ω l • ψ l := by simp [x, weightedRestrict, hl]
  rw [hxl, norm_smul, Real.norm_of_nonneg (hω l).le] at hcomp
  exact hcomp.trans hbound

end LTFixedRank
