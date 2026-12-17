import LTFixedRank.Tree.Termination.Frontier

/-!
# The terminal frontier

Paper, Section 6.5, second paragraph. On a frontier all of whose nodes have bounded width, the
top budget `Q_top = o(r)` and the lower bounds `Q ≥ -o(r)` of the bounded-width limit make every
node deficit, the accumulated gain and the coupled changes `o(r)`. Hence every node is in the
equality case of the point-matrix inequality: all its scaled distances diverge and its sorted
separate and coupled log roots agree to `o(1)`.

`rpow_log_sub_tendsto`: if `x^r → 1`, `y^r → 1` and `x^r - y^r = o(r)` then `log x - log y → 0`
(the paper's "all powers tend to one, so the log changes are `o(1)`").
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

theorem abs_sub_le_abs_exp_sub {u w : ℝ} :
    |u - w| ≤ |Real.exp u - Real.exp w| * Real.exp (-w) * Real.exp |u - w| := by
  have key : ∀ t : ℝ, |t| ≤ |Real.exp t - 1| * Real.exp |t| := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      have h1 := Real.add_one_le_exp t
      have h2 : 1 ≤ Real.exp t := Real.one_le_exp ht
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_neg ht]
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Real.exp t < 1 := by simpa using Real.exp_lt_exp.2 ht
      rw [abs_of_neg (by linarith)]
      have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t, Real.exp_pos (-t)]
  have h := key (u - w)
  have e : Real.exp (u - w) - 1 = (Real.exp u - Real.exp w) * Real.exp (-w) := by
    have h1 : Real.exp (u - w) = Real.exp u * Real.exp (-w) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    rw [h1]; linear_combination h2
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  exact h

/-- If `x^r → 1`, `y^r → 1`, `r → 0⁺` and `(x^r - y^r)/r → 0`, then `log x - log y → 0`. -/
theorem log_sub_tendsto_zero {x y r : ℕ → ℝ} (hx : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < x n)
    (hy : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < y n) (hr : ∀ n, 0 < r n)
    (hxr : Tendsto (fun n => x n ^ r n) (𝔘 : Filter ℕ) (𝓝 1))
    (hyr : Tendsto (fun n => y n ^ r n) (𝔘 : Filter ℕ) (𝓝 1))
    (hd : Tendsto (fun n => (x n ^ r n - y n ^ r n) / r n) (𝔘 : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n => Real.log (x n) - Real.log (y n)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have hu : Tendsto (fun n => r n * Real.log (x n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp hxr
    simp only [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [hx] with n hn
    simp [Real.log_rpow hn]
  have hw : Tendsto (fun n => r n * Real.log (y n)) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp hyr
    simp only [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [hy] with n hn
    simp [Real.log_rpow hn]
  have hbound : Tendsto (fun n => |(x n ^ r n - y n ^ r n) / r n| *
      Real.exp (-(r n * Real.log (y n))) *
      Real.exp |r n * Real.log (x n) - r n * Real.log (y n)|) (𝔘 : Filter ℕ) (𝓝 0) := by
    have h1 := hd.abs
    have h2 := (Real.continuous_exp.tendsto 0).comp hw.neg
    have h3' := (hu.sub hw).abs
    rw [sub_zero, abs_zero] at h3'
    have h3 := (Real.continuous_exp.tendsto 0).comp h3'
    simp only [abs_zero, Real.exp_zero, Function.comp_def] at h1 h2 h3
    simpa using (h1.mul h2).mul h3
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hx, hy] with n hxn hyn
  have hrn := hr n
  have key := abs_sub_le_abs_exp_sub (u := r n * Real.log (x n)) (w := r n * Real.log (y n))
  rw [mul_assoc] at key
  set E := Real.exp (-(r n * Real.log (y n))) *
    Real.exp |r n * Real.log (x n) - r n * Real.log (y n)| with hE
  have hΔ : |r n * Real.log (x n) - r n * Real.log (y n)| =
      r n * |Real.log (x n) - Real.log (y n)| := by
    rw [← mul_sub, abs_mul, abs_of_pos hrn]
  have ex : Real.exp (r n * Real.log (x n)) = x n ^ r n := by
    rw [Real.rpow_def_of_pos hxn, mul_comm]
  have ey : Real.exp (r n * Real.log (y n)) = y n ^ r n := by
    rw [Real.rpow_def_of_pos hyn, mul_comm]
  rw [hΔ, ex, ey] at key
  rw [Real.norm_eq_abs, mul_assoc, ← hE, abs_div, abs_of_pos hrn, div_mul_eq_mul_div,
    le_div_iff₀ hrn]
  linarith

/-- If `x^r → 1` and `|x^r - y^r| ≤ ε r` eventually for every `ε > 0` (`0 < r → 0`), then
`log x - log y → 0`. -/
theorem log_sub_tendsto_of_small {x y r : ℕ → ℝ} (hx : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < x n)
    (hy : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < y n) (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r (𝔘 : Filter ℕ) (𝓝 0))
    (hxr : Tendsto (fun n => x n ^ r n) (𝔘 : Filter ℕ) (𝓝 1))
    (hs : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), |x n ^ r n - y n ^ r n| ≤ ε * r n) :
    Tendsto (fun n => Real.log (x n) - Real.log (y n)) (𝔘 : Filter ℕ) (𝓝 0) := by
  have hd : Tendsto (fun n => (x n ^ r n - y n ^ r n) / r n) (𝔘 : Filter ℕ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hr n), div_lt_iff₀ (hr n)]
    nlinarith [hr n]
  have hdiff : Tendsto (fun n => x n ^ r n - y n ^ r n) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := hd.mul hr0
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    field_simp [(hr n).ne']
  have hyr : Tendsto (fun n => y n ^ r n) (𝔘 : Filter ℕ) (𝓝 1) := by
    have := hxr.sub hdiff
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  exact log_sub_tendsto_zero hx hy hr hxr hyr hd

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F} {P₀ : TreeNode C}

namespace Frontier

variable (Fr : Frontier P₀)

/-- On a terminal frontier the gain, the coupled changes and every node deficit are `o(r)`. -/
theorem terminal_small (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (hB : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), Fr.gain n ≤ ε * Exps.r (T.γ n) ∧
      coupSum P₀ Fr.node Fr.off n ≤ ε * Exps.r (T.γ n) ∧
      ∀ c, |(Fr.node c).Q n| ≤ ε * Exps.r (T.γ n) := by
  intro ε hε
  set k : ℝ := ((Fintype.card Fr.ι : ℕ) : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set ε' := ε / (2 * (k + 1))
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hlow : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, -(ε' * Exps.r (T.γ n)) ≤ (Fr.node c).Q n :=
    Filter.eventually_all.2 fun c => (Fr.node c).Q_lower_bdd (hB c) ε' hε'
  filter_upwards [Fr.budget, Fr.gain_nonneg, Fr.coup_nonneg, hQ₀ ε' hε', hlow]
    with n hb hg hcp hq hlow
  have hr := r_pos (T := T) n
  set X := ε' * Exps.r (T.γ n)
  have hX : 0 ≤ X := by positivity
  have hεX : ε * Exps.r (T.γ n) = 2 * (k + 1) * X := by
    simp only [X, ε']; field_simp
  have hsum : -(k * X) ≤ ∑ c, (Fr.node c).Q n := by
    have := Finset.sum_le_sum (s := Finset.univ) fun c _ => hlow c
    simpa [Finset.sum_neg_distrib, k] using this
  refine ⟨by nlinarith, by nlinarith, fun c => ?_⟩
  have hc := hlow c
  rw [Fintype.sum_eq_add_sum_subtype_ne _ c] at hb
  have hsum' : -(k * X) ≤ ∑ c' : {c' // c' ≠ c}, (Fr.node c'.1).Q n := by
    have := Finset.sum_le_sum (s := Finset.univ) fun (c' : {c' // c' ≠ c}) _ => hlow c'.1
    have hcard : (Fintype.card {c' // c' ≠ c} : ℝ) ≤ k := by
      simp only [k]; exact_mod_cast Fintype.card_subtype_le (fun c' => c' ≠ c)
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end Frontier

end LTFixedRank
