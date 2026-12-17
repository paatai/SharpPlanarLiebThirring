import LTFixedRank.Spectral.BirmanSchwinger
import LTFixedRank.Analysis.GagliardoNirenberg
import LTFixedRank.Scalar.LowerBound
import LTFixedRank.Scalar.UpperBound
import LTFixedRank.Scalar.Asymp
import LTFixedRank.Scalar.ScalarBound

/-!
# The rank-one constant: variational formulas, scalar bound and asymptotics (interfaces)

Paper, Section 1 ("Free kernel and scalar cost"). Proofs owned by milestone I10.

* `scalar_bound`: `u^r ‖B_Y(u)‖^p ≤ L₁ ∫ Y^p` (equation `(scalar)`, first part).
* `scalar_gn`: `‖f‖_{2Q}² ≤ (L₁/u^r)^{1/p} (‖∇f‖² + u² ‖f‖²)` (equation `(scalar)`, second part).
* `L1_eq_sup_bs`: `L₁^{1/p} = sup_Y ‖B_Y(1)‖ / ‖Y‖_p` (attained only as a supremum).
* `L1_bounds`: `c/γ ≤ L₁ ≤ C/γ` for `0 < γ ≤ 1`.
* `L1_asymp`: `L₁^{1/p} = (1 + o(1)) Q/(4πe)` as `γ → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {γ : ℝ} {Y : Plane → ℝ} {u : ℝ}

/-- `(scalar)`: `u^r ‖B_Y(u)‖^p ≤ 𝒫(Y)`. -/
theorem scalar_bound (hγ : 0 < γ) (hY : Admissible γ Y) (hu : 0 < u) :
    u ^ Exps.r γ * ‖bsMul Y u‖ ^ Exps.p γ ≤ price γ Y Set.univ := by
  exact scalar_bound_proof hγ hY hu

/-- `(scalar)`, dual form: the sharp Gagliardo–Nirenberg inequality at momentum `u`. -/
theorem scalar_gn (hγ : 0 < γ) (hu : 0 < u) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (∫ x, |f x| ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) ≤
      (L1 γ / u ^ Exps.r γ) ^ (1 / Exps.p γ) * (gradSq f + u ^ 2 * massSq f) :=
  scalar_gn_proof hγ hu hf

/-- The exact variational formula `L₁^{1/p} = sup_Y ‖B_Y(1)‖ / ‖Y‖_p`. -/
theorem L1_eq_sup_bs (hγ : 0 < γ) :
    L1 γ ^ (1 / Exps.p γ) = ⨆ (Y : {Y : Plane → ℝ // Admissible γ Y}), ‖bsMul Y.1 1‖ / lpNorm γ Y.1 := by
  exact L1_eq_sup_bs_proof hγ

/-- `L₁ ≤ C/γ`, from `bs_count`, `norm_bsMul_le` and `‖G₁‖_Q ≤ C Q` (`Scalar/UpperBound.lean`). -/
theorem L1_upper : ∃ C : ℝ, 0 < C ∧ ∀ γ, 0 < γ → γ ≤ 1 → L1 γ ≤ C / γ :=
  L1_upper_proof

/-- `c/γ ≤ L₁ ≤ C/γ`. The lower bound is `L1_lower`. -/
theorem L1_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ γ, 0 < γ → γ ≤ 1 → c / γ ≤ L1 γ ∧ L1 γ ≤ C / γ := by
  obtain ⟨c, hc, hl⟩ := L1_lower
  obtain ⟨C, hC, hu⟩ := L1_upper
  exact ⟨c, C, hc, hC, fun γ h1 h2 => ⟨hl γ h1 h2, hu γ h1 h2⟩⟩

/-- `L₁^{1/p} ∼ ‖G₁‖_Q ∼ Q/(4πe)` as `γ → 0⁺`. -/
theorem L1_asymp :
    Tendsto (fun γ => L1 γ ^ (1 / Exps.p γ) / (Exps.Q γ / (4 * Real.pi * Real.exp 1)))
      (𝓝[>] 0) (𝓝 1) := by
  exact L1_asymp_proof

end LTFixedRank
