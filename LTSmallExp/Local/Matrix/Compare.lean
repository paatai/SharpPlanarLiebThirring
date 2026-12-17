import LTSmallExp.Local.Matrix.Decouple
import LTSmallExp.Local.Matrix.CompareCore
import LTSmallExp.Local.Matrix.Schur

/-!
# Decoupling and (compare) (paper, Section 4, lines 601–640)

* `decouple_main` (the statement `Local.decouple` of `Matrix/Outputs.lean`): two blocks `I`, `Iᶜ`
  with a small cross block, `Σ_{i ∈ I, j ∉ I} K₀(aD_ij/2)² ≤ ε'²`, and a real symmetric penalty
  `P` on `I`. Proof: let `X(z) = M(e^z) - P`, `X_d` its diagonal blocks and `K = X - X_d`, and
  `f = tr log X - tr log X_I - tr log X_{Iᶜ} = tr log X - tr log X_d` on the rectangle
  `log a ≤ Re z ≤ log a'`, `0 < Im z < π/4`. There `-Im X ≥ c a² Im z` by (field), so
  `f = ∫₀¹ tr((X_d + tK)⁻¹K) dt` has `|f| ≤ 2√q ε' / (c a² Im z)`, because
  `|K₀(e^z D)| ≤ K₀(aD/2)` and the cross block of an inverse with `Im ≤ -c` has Hilbert–Schmidt
  norm `≤ √q / c` (`Decouple.norm_logDet_sub_blockDiag_le`). On the real axis `Im f` has boundary
  values `π (n₊(X) - n₊(X_I) - n₊(X_{Iᶜ}))`, of size `≤ πq` by interlacing, and the contour
  estimate with `δ = min(ε', π/16)` gives the bound after `k = e^t`.
* `compare_main` (the statement `Local.compare`): the drop `ξ_J` of `B_Z(k)` minus a penalty on the
  charges of `J` against `n₊(M - P) - n₊(M_{Jᶜ})`. Proof: the Schur complement `S` of the cores
  (`schur_reduction`) turns `ξ_J` into `n₊(S - P) - n₊(S_{Jᶜ})`, with `‖S - M‖ ≤ ε = e^{-c/g}` for
  `|Im z| < c₀`. Along `S_t = M - P + t(S - M)`, `-Im S_t ≥ κ y / 2` with `κ = c_f (4/π) e^{-50T}`
  ((field) for `M`, and `|Im(S - M)| ≤ ε y / h` by Cauchy's estimate, `S - M` being real on the
  real axis), the derivative of `tr log S_t - tr log (S_t)_{Jᶜ}` has modulus `≤ 4|J| ε / (κ y)`
  (`CompareTools.norm_trace_inv_sub_le`), and the contour estimate with `δ = ε` (interlacing
  bounds the boundary values by `π|J|`) gives `e^{-c/(2g)}` (`CompareCore.compare_of_schur`).
-/

open MeasureTheory Metric Filter Topology Matrix
open scoped RealInnerProductSpace Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul besselK0)
open LTFixedRank.Exps (r)

/-- **Decoupling of two blocks** (paper, lines 636–640): the statement `Local.decouple` of
`Matrix/Outputs.lean`. -/
theorem decouple_main : ∀ csep : ℝ, 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (I : Finset ι) (P : Matrix ι ι ℝ) (ρ a a' ε' : ℝ) (q : ℕ),
        P.IsSymm → (∀ i j, P i j ≠ 0 → i ∈ I ∧ j ∈ I) →
        0 < ρ → ρ ≤ 1 → 0 < a → a ≤ a' → a' ≤ 1 → 0 < ε' → ε' ≤ 1 / 2 →
        min I.card Iᶜ.card ≤ q →
        ∑ i ∈ I, ∑ j ∈ Iᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤ ε' ^ 2 →
        |dkr ρ (fun k => posIdx (markMat s x k - P) - subIdx (markMat s x k - P) I -
            subIdx (markMat s x k - P) Iᶜ) a a'| ≤
          C * ρ * q * ε' * (1 + |Real.log ε'| + |Real.log a|) / a ^ 2 := by
  intro csep hcsep
  obtain ⟨cf, Cc, hcf, hCc, hint⟩ := Decouple.abs_integral_splitIdx_le csep hcsep
  refine ⟨Cc * (1 + 3 / cf), by positivity, ?_⟩
  intro ι _ _ s x hx I P ρ a a' ε' q hP hPI hρ _ ha haa' ha'1 hε' _ hq hcross
  have hJ := hint s x hx I P ρ a a' ε' q hP hPI hρ ha haa' ha'1 hε' hq hcross
  have hdkr : dkr ρ (Decouple.splitIdx s x P I) a a' = ρ / π * ∫ t in Real.log a..Real.log a',
      Real.exp (ρ * t) * (π * Decouple.splitIdx s x P I (Real.exp t)) := by
    rw [Decouple.dkr_eq_integral_log ρ _ ha haa', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [div_mul_eq_mul_div, eq_div_iff Real.pi_pos.ne']
    ring
  show |dkr ρ (Decouple.splitIdx s x P I) a a'| ≤ _
  rw [hdkr, abs_mul, abs_of_pos (div_pos hρ Real.pi_pos)]
  exact Decouple.decouple_arith hCc hcf hρ ha haa' ha'1 hε' hJ

/-- **(compare)** (paper, lines 601–623): the statement `Local.compare` of
`Matrix/Outputs.lean`. -/
theorem compare_main : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c : ℝ, 0 < ν₀ ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ (J : Finset (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ) (a a' : ℝ),
          (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) → P.IsSymm →
          (∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J) → ∑ i, ∑ j, P i j ^ 2 ≤ Real.exp (10 * Scales.T g) →
          Real.exp (-(25 * Scales.T g)) ≤ a → a ≤ a' → a' ≤ 1 →
          |dkr (r g) (dropPen g b Z x J P) a a' -
              dkr (r g) (fun k => posIdx (markMat (markAt g b Z x) x k - P) -
                subIdx (markMat (markAt g b Z x) x k) Jᶜ) a a'| ≤ Real.exp (-(c / g)) := by
  intro b csep hb hcsep
  obtain ⟨ν₀, c, c₀, hν₀, hc, hc₀, hschur⟩ := schur_reduction b csep hb hcsep
  refine ⟨ν₀, c / 2, hν₀, by positivity, fun ν hν hνν₀ => ?_⟩
  filter_upwards [hschur ν hν hνν₀, CompareCore.compare_of_schur csep c c₀ hcsep hc hc₀] with
    g hg hcmp
  intro n Cs lam ε Z m x hLP hε hLC J P a a' hJ hP hPJ _ ha haa' ha'1
  obtain ⟨S, SR, hSd, hSs, hSR, hSM, hidx⟩ := hg n Cs lam ε Z m x hLP hε hLC
  refine hcmp m (markAt g b Z x) x S SR (dropPen g b Z x J P) J P a a' hLC.sep hSd hSs hSR hSM
    hJ hP hPJ ha haa' ha'1 fun t ht1 ht2 => ?_
  obtain ⟨h1, h2⟩ := hidx J P t hP hPJ ht1 ht2
  rw [dropPen, h1, h2]

end LTSmallExp.Local
