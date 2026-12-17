import Mathlib

/-!
# Asymptotics along a fixed free ultrafilter

The proof of the main theorem argues along a sequence `γ_n → 0` and repeatedly passes to
subsequences (limits of finitely many ratios, case distinctions, diagonal choices). We replace all
subsequence extractions by limits along the fixed free ultrafilter `𝔘 = hyperfilter ℕ`:

* every bounded real sequence has a `𝔘`-limit (`ulim`, `tendsto_ulim`);
* every finite case distinction is decided `𝔘`-eventually (`eventually_or`);
* statements true for all large `n` hold `𝔘`-eventually (`eventually_of_atTop`);
* `o(1)` means `IsO1 x := Tendsto x 𝔘 (𝓝 0)`.

A contradiction `∀ᶠ n in 𝔘, False` is a contradiction (`false_of_eventually_false`).
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

/-- The fixed free ultrafilter on `ℕ` used for all asymptotic statements. -/
def 𝔘 : Ultrafilter ℕ := hyperfilter ℕ

/-- `x n = o(1)` along `𝔘`. -/
def IsO1 (x : ℕ → ℝ) : Prop := Tendsto x (𝔘 : Filter ℕ) (𝓝 0)

/-- `x n = O(1)` along `𝔘`. -/
def IsBdd (x : ℕ → ℝ) : Prop := ∃ C, ∀ᶠ n in (𝔘 : Filter ℕ), |x n| ≤ C

theorem le_cofinite : (𝔘 : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite

theorem le_atTop : (𝔘 : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact le_cofinite

theorem eventually_of_atTop {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n in (𝔘 : Filter ℕ), P n :=
  le_atTop h

theorem false_of_eventually_false (h : ∀ᶠ _ in (𝔘 : Filter ℕ), False) : False := by
  simpa using h.exists

theorem eventually_or {P Q : ℕ → Prop} (h : ∀ᶠ n in (𝔘 : Filter ℕ), P n ∨ Q n) :
    (∀ᶠ n in (𝔘 : Filter ℕ), P n) ∨ ∀ᶠ n in (𝔘 : Filter ℕ), Q n :=
  Ultrafilter.eventually_or.mp h

theorem eventually_or_not (P : ℕ → Prop) :
    (∀ᶠ n in (𝔘 : Filter ℕ), P n) ∨ ∀ᶠ n in (𝔘 : Filter ℕ), ¬ P n :=
  eventually_or (Eventually.of_forall fun n => em (P n))

/-- The `𝔘`-limit of a sequence in a compact space. -/
def ulimC {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (x : ℕ → X) : X :=
  (Ultrafilter.map x 𝔘).lim

theorem tendsto_ulimC {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (x : ℕ → X) : Tendsto x (𝔘 : Filter ℕ) (𝓝 (ulimC x)) :=
  (Ultrafilter.map x 𝔘).le_nhds_lim

/-- The `𝔘`-limit of a real sequence in the extended reals; finite for bounded sequences. -/
def ulimE (x : ℕ → ℝ) : EReal := ulimC fun n => (x n : EReal)

theorem tendsto_ulimE (x : ℕ → ℝ) :
    Tendsto (fun n => (x n : EReal)) (𝔘 : Filter ℕ) (𝓝 (ulimE x)) :=
  tendsto_ulimC _

/-- The `𝔘`-limit of a real sequence (meaningful for bounded sequences). -/
def ulim (x : ℕ → ℝ) : ℝ := (ulimE x).toReal

theorem IsBdd.tendsto_ulim {x : ℕ → ℝ} (hx : IsBdd x) :
    Tendsto x (𝔘 : Filter ℕ) (𝓝 (ulim x)) := by
  obtain ⟨C, hC⟩ := hx
  have hK : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  obtain ⟨a, -, ha⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map x 𝔘)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact hC.mono fun n hn => abs_le.mp hn)
  have ha' : Tendsto x (𝔘 : Filter ℕ) (𝓝 a) := ha
  have hE : Tendsto (fun n => (x n : EReal)) (𝔘 : Filter ℕ) (𝓝 (a : EReal)) :=
    (continuous_coe_real_ereal.tendsto a).comp ha'
  have : ulimE x = a := tendsto_nhds_unique (tendsto_ulimE x) hE
  simpa [ulim, this] using ha'

theorem isO1_iff {x : ℕ → ℝ} : IsO1 x ↔ ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), |x n| < ε := by
  simp only [IsO1, Metric.tendsto_nhds, Real.dist_eq, sub_zero]

theorem IsO1.add {x y : ℕ → ℝ} (hx : IsO1 x) (hy : IsO1 y) : IsO1 (x + y) := by
  have := Filter.Tendsto.add hx hy
  rw [add_zero] at this
  exact this

theorem IsO1.mul_isBdd {x y : ℕ → ℝ} (hx : IsO1 x) (hy : IsBdd y) : IsO1 (x * y) := by
  obtain ⟨C, hC⟩ := hy
  rw [isO1_iff] at hx ⊢
  intro ε hε
  have hC' : 0 < |C| + 1 := by positivity
  filter_upwards [hx (ε / (|C| + 1)) (div_pos hε hC'), hC] with n h1 h2
  rw [Pi.mul_apply, abs_mul]
  calc |x n| * |y n| ≤ |x n| * (|C| + 1) :=
        mul_le_mul_of_nonneg_left (h2.trans (by linarith [le_abs_self C])) (abs_nonneg _)
    _ < ε / (|C| + 1) * (|C| + 1) := mul_lt_mul_of_pos_right h1 hC'
    _ = ε := div_mul_cancel₀ ε hC'.ne'

end LTFixedRank
