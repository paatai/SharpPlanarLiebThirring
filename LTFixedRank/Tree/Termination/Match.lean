import LTFixedRank.Tree.Termination.Frontier
import LTFixedRank.Tree.Terminal

/-!
# Termination of the tree and matching of the marks (milestone P22)

Paper, Section 6.5. After at most `q - 1` splits every nontrivial terminal group has diverging
scaled distances and admits `(boundedmargin)`; the telescoped total `(total)` and
`(tinybudget)` force every root change to be `o(r)`, which matches the marks with the true
momenta. `TreeCore` records the account of the tree (`TreeAccount`, `Tree/Export.lean`) without
the separation and `(fieldtail)`: the matching `π`, the speeds `v`, the total gain `𝒮`, the
shifts `σ`, the marks and their bounds.

The ordering facts `0 < h ≤ a_i ≤ 1` are proved here from the antitonicity of `kSq`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

theorem momentum_antitone {V : Plane → ℝ} (h1 : kSq V 1 ≠ ⊤) {i i' : ℕ} (hi : 1 ≤ i)
    (hii' : i ≤ i') : momentum V i' ≤ momentum V i := by
  have hi_top : kSq V i ≠ ⊤ := ne_top_of_le_ne_top h1 (kSq_antitone V hi)
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hi_top (kSq_antitone V hii'))

theorem OptSeq.kSq_one_ne_top (T : OptSeq j) (n : ℕ) : kSq (T.V n) 1 ≠ ⊤ := by
  intro h
  have := T.normalized n
  simp [OptSeq.V] at h
  simp [momentum, h] at this

theorem OptSeq.k_antitone (T : OptSeq j) (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i :=
  momentum_antitone (T.kSq_one_ne_top n) hi hii'

theorem OptSeq.k_top_pos (T : OptSeq j) (n : ℕ) (hj : 1 ≤ j) : 0 < T.k n j := by
  have hfin : kSq (T.V n) j ≠ ⊤ := ne_top_of_le_ne_top (T.kSq_one_ne_top n) (kSq_antitone _ hj)
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos (T.opt n).top_pos.ne' hfin)

namespace FinalStage

variable {T : OptSeq j} (F : FinalStage T)

theorem h_pos (n : ℕ) : 0 < F.h n := by
  have hm : F.m + 1 ≤ j := by have := F.m_add_q; have := F.one_le_q; omega
  have h1 := T.k_top_pos n (by omega)
  exact div_pos h1 (h1.trans_le (T.k_antitone n (by omega) hm))

theorem a_le_one (n : ℕ) (i : Fin F.q) : F.a n i ≤ 1 := by
  rcases (show 0 ≤ T.k n (F.m + 1) from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · simp [a, ← h0]
  · exact div_le_one_of_le₀ (T.k_antitone n (by omega) (by omega)) h0.le

theorem h_le_a (n : ℕ) (i : Fin F.q) : F.h n ≤ F.a n i := by
  have hi : F.m + 1 + (i : ℕ) ≤ j := by have := F.m_add_q; have := i.2; omega
  exact div_le_div_of_nonneg_right (T.k_antitone n (by omega) hi) (Real.sqrt_nonneg _)

theorem a_antitone (n : ℕ) {i i' : Fin F.q} (h : i ≤ i') : F.a n i' ≤ F.a n i := by
  have hi : F.m + 1 + (i' : ℕ) ≤ j := by have := F.m_add_q; have := i'.2; omega
  have hii : F.m + 1 + (i : ℕ) ≤ F.m + 1 + (i' : ℕ) := by have : (i : ℕ) ≤ i' := h; omega
  exact div_le_div_of_nonneg_right (T.k_antitone n (by omega) hii) (Real.sqrt_nonneg _)

/-- `γ log(1/h) → 0`, from `h^r → 1`. -/
theorem gamma_log_inv_h : IsO1 fun n => T.γ n * Real.log (1 / F.h n) := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (1 / F.h n) =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos n), one_div, Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this

end FinalStage

variable {T : OptSeq j} {F : FinalStage T}

/-- `J(z) = K₀(z)²`. -/
def besselJ (z : ℝ) : ℝ := besselK0 z ^ 2

/-- `B = log(1/h)`. -/
def FinalStage.B (F : FinalStage T) (n : ℕ) : ℝ := Real.log (1 / F.h n)

/-- The distance `D_{ik} = |x_i - x_k|` of two tiny cores. -/
def ShallowCells.D (C : ShallowCells F) (n : ℕ) (i k : Fin F.q) : ℝ := ‖C.x n i - C.x n k‖

/-- Output of the termination and matching argument (Section 6.5): the fields of `TreeAccount`
except the separation and `(fieldtail)`, which follow from it (`Tree/Termination.lean`,
`Tree/Decay.lean`). -/
structure TreeCore (C : ShallowCells F) where
  π : Equiv.Perm (Fin F.q)
  v : ℕ → Fin F.q → ℝ
  v_le : ∀ n i, F.h n ≤ v n i ∧ v n i ≤ F.a n (π i)
  S : ℕ → ℝ
  σ : ℕ → Fin F.q → ℝ
  σ_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ σ n i
  total : ∀ᶠ n in (𝔘 : Filter ℕ),
    S n / 2 ≤ ∑ i, C.sepRoot n i ^ Exps.r (T.γ n) - ∑ i, F.a n i ^ Exps.r (T.γ n) ∧
      Exps.r (T.γ n) * ∑ i, σ n i ≤ S n / 4
  mark : ℕ → Fin F.q → Fin F.q → ℝ
  mark_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, 0 < mark n i k
  M : ℕ → Fin F.q → ℝ
  mark_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k → besselJ (mark n i k * C.D n i k) ≤ M n i
  M_sum : ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Exps.r (T.γ n) * ∑ i, M n i ≤ K * (1 + F.B n) * S n
  mark_case : ∀ i k, i ≠ k →
    Tendsto (fun n => mark n i k / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 0) ∨
      ((∃ A, ∀ᶠ n in (𝔘 : Filter ℕ), F.a n (π i) ≤ A * v n k) ∧
        ∀ᶠ n in (𝔘 : Filter ℕ), Real.log (mark n i k / C.sepRoot n i) ≤ σ n i)
  S_lower : ∃ c > 0, ∃ A > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
    c * Exps.r (T.γ n) * besselJ (A * (min (v n i) (v n k) * C.D n i k)) ≤ (1 + F.B n) * S n
  /-- matching of the top separate roots with the true momenta -/
  root_match : ∀ i, Tendsto (fun n => C.sepRoot n i / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 1)
  /-- the terminal group of a site, as a representative site -/
  group : Fin F.q → Fin F.q
  group_v : ∀ n i k, group i = group k → v n i = v n k
  /-- the true momenta of a terminal group are comparable with its speed -/
  v_comparable : ∃ A, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, F.a n (π i) ≤ A * v n i
  /-- distinct terminal groups have diverging speed ratios -/
  group_speed : ∀ i k, group i ≠ group k →
    Tendsto (fun n => v n k / v n i) (𝔘 : Filter ℕ) (𝓝 0) ∨
      Tendsto (fun n => v n i / v n k) (𝔘 : Filter ℕ) (𝓝 0)

end LTFixedRank
