import LTSmallExp.Selection.Packing

/-!
# Lengths, shortest paths and heights for the directed cut

Paper, Section 11, L1932–1947; blueprint `docs/blueprint/selection.md` §3.2 (C1)–(C4).

The data of `(cut)` in generic form (`Data`): sites `x_i`, momenta `t_i > 0`, an excluded set
`E`, the arrow range `T'`, the slower separation `A = a₀J`, the length scale `θ`, the gap
threshold `d`, the exponent `r` and the far factor `lam = gλ`. Arrows `i → j` join `i ≠ j` with
`t_i |x_i - x_j| ≤ T'`. Fast arrows (`t_j > e^{1/T'} t_i`) have length zero, the others
`ℓ_ij = log(1 + θ e^{A log₊(t_i/t_j)})`.

* `Path i k L`: a chain of arrows from `i` to `k` of total length at most `L`.
* `q i`: the infimum of the lengths of paths from `i` to `E`, capped at `10T'`;
  `h i = 𝟙_{q_i > 0} e^{q_i - 10T'}` (the paper's `h_i`, L1939–1941).
* `Path.bound`: along a path of length `L` the momentum drops at most by `e^{L/(θA)}`, and
  `t_i |x_i - x_k| ≤ B(L) = T'(T' + 2)(1 + 2L/θ) e^{L/(θA)}`. Each non-fast step costs at least
  `θ/2` and at least `θ A log(t_i/t_j)`; runs of fast steps move geometrically little
  ("zero runs sum geometrically", L1944).
* `sum_q_lt_le`: the sites with `q_i < 10T'` carry weight at most a fixed multiple of the
  excluded weight (dyadic packing about each exclusion, L1945–1947).
* `exists_terminal`, `sum_path_zero_le`: following fast arrows from any site ends at a terminal
  site (no fast exit), which collects at most `(4B(0)/A + 1)²/(1 - 2^{-r})` times its own weight
  (the case `D = 0`, L1964–1966).
-/

open Finset Real

noncomputable section

namespace LTSmallExp.Selection.CutAux

/-- The data of `(cut)` in generic form. -/
structure Data (ι : Type*) where
  /-- The sites `x_i`. -/
  x : ι → Plane
  /-- The nominal momenta `t_i`. -/
  t : ι → ℝ
  /-- The excluded set. -/
  E : Finset ι
  /-- The arrow range `T' = 5T`. -/
  T' : ℝ
  /-- The slower separation `A = a₀ J`. -/
  A : ℝ
  /-- The length scale `θ = C₀ T'/J²`. -/
  θ : ℝ
  /-- The gap threshold `d`. -/
  d : ℝ
  /-- The exponent `r = 2g`. -/
  r : ℝ
  /-- The far factor `gλ`. -/
  lam : ℝ

namespace Data

variable {ι : Type*} (D : Data ι)

/-- The arrow `i → j`: `i ≠ j` and `t_i |x_i - x_j| ≤ T'`. -/
def Arr (i j : ι) : Prop :=
  i ≠ j ∧ D.t i * dist (D.x i) (D.x j) ≤ D.T'

/-- The length of an arrow: zero if it is fast (`t_j > e^{1/T'} t_i`), otherwise
`log(1 + θ e^{A log₊(t_i/t_j)})` (L1936–1938). -/
def len (i j : ι) : ℝ :=
  if exp (1 / D.T') * D.t i < D.t j then 0
  else log (1 + D.θ * exp (D.A * max 0 (log (D.t i / D.t j))))

/-- The standing hypotheses on the data. -/
structure Hyp : Prop where
  t_pos : ∀ i, 0 < D.t i
  sep : ∀ i j, i ≠ j → D.A ≤ min (D.t i) (D.t j) * dist (D.x i) (D.x j)
  one_le_A : 1 ≤ D.A
  A_le : D.A ≤ D.T'
  θ_pos : 0 < D.θ
  θ_le : D.θ ≤ 1
  r_pos : 0 < D.r
  r_le : D.r ≤ 1
  two_r_le : 2 * D.r ≤ D.A
  d_pos : 0 < D.d
  d_le : D.d ≤ 2
  inv_le : 1 / D.T' ≤ D.d / 2
  lam_pos : 0 < D.lam

/-- `Path i k L`: a chain of arrows from `i` to `k` of total length at most `L`. -/
inductive Path : ι → ι → ℝ → Prop
  | refl (i : ι) {L : ℝ} : 0 ≤ L → Path i i L
  | cons {i j k : ι} {L L' : ℝ} : D.Arr i j → Path j k L' → D.len i j + L' ≤ L → Path i k L

/-- The bound `B(L) = T'(T' + 2)(1 + 2L/θ) e^{L/(θA)}` for the displacement along a path. -/
def B (L : ℝ) : ℝ :=
  D.T' * (D.T' + 2) * (1 + 2 * L / D.θ) * exp (L / (D.θ * D.A))

/-- The capped shortest length of a path to the excluded set. -/
def q (i : ι) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ (10 * D.T' ≤ L ∨ ∃ l ∈ D.E, D.Path i l L)}

/-- The height `h_i = 𝟙_{q_i > 0} e^{q_i - 10T'}` (L1939–1941). -/
def h (i : ι) : ℝ :=
  if 0 < D.q i then exp (D.q i - 10 * D.T') else 0

/-- A terminal site has no fast exit. -/
def Terminal (τ : ι) : Prop :=
  ∀ j, D.Arr τ j → D.t j ≤ exp (1 / D.T') * D.t τ

variable {D}

namespace Hyp

variable (hD : D.Hyp)
include hD

theorem A_pos : 0 < D.A :=
  lt_of_lt_of_le one_pos hD.one_le_A

theorem one_le_T' : 1 ≤ D.T' :=
  hD.one_le_A.trans hD.A_le

theorem T'_pos : 0 < D.T' :=
  lt_of_lt_of_le one_pos hD.one_le_T'

theorem θA_pos : 0 < D.θ * D.A :=
  mul_pos hD.θ_pos hD.A_pos

/-- Along an arrow the momentum drops at most by the factor `T'/A`. -/
theorem le_of_arr {i j : ι} (h : D.Arr i j) : D.A * D.t i ≤ D.T' * D.t j := by
  have h3 : D.A ≤ D.t j * dist (D.x i) (D.x j) :=
    (hD.sep i j h.1).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)
  calc D.A * D.t i ≤ D.t j * dist (D.x i) (D.x j) * D.t i :=
        mul_le_mul_of_nonneg_right h3 (hD.t_pos i).le
    _ = D.t j * (D.t i * dist (D.x i) (D.x j)) := by ring
    _ ≤ D.t j * D.T' := mul_le_mul_of_nonneg_left h.2 (hD.t_pos j).le
    _ = D.T' * D.t j := mul_comm _ _

/-- For an arrow, `A log₊(t_i/t_j) ≤ T'`. -/
theorem mul_max_log_le {i j : ι} (h : D.Arr i j) :
    D.A * max 0 (log (D.t i / D.t j)) ≤ D.T' := by
  rcases le_total (log (D.t i / D.t j)) 0 with hl | hl
  · rw [max_eq_left hl, mul_zero]
    exact hD.T'_pos.le
  · rw [max_eq_right hl]
    have hti := hD.t_pos i
    have htj := hD.t_pos j
    have hA := hD.A_pos
    have hratio : D.t i / D.t j ≤ D.T' / D.A := by
      rw [div_le_div_iff₀ htj hA]
      linarith [hD.le_of_arr h]
    have h1 : log (D.t i / D.t j) ≤ D.T' / D.A - 1 :=
      (log_le_log (div_pos hti htj) hratio).trans (log_le_sub_one_of_pos (div_pos hD.T'_pos hA))
    calc D.A * log (D.t i / D.t j) ≤ D.A * (D.T' / D.A - 1) :=
          mul_le_mul_of_nonneg_left h1 hA.le
      _ = D.T' - D.A := by field_simp
      _ ≤ D.T' := by linarith

theorem len_nonneg (i j : ι) : 0 ≤ D.len i j := by
  unfold len
  split_ifs
  · exact le_rfl
  · apply log_nonneg
    have := mul_pos hD.θ_pos (exp_pos (D.A * max 0 (log (D.t i / D.t j))))
    linarith

theorem exp_len {i j : ι} (h : ¬ exp (1 / D.T') * D.t i < D.t j) :
    exp (D.len i j) = 1 + D.θ * exp (D.A * max 0 (log (D.t i / D.t j))) := by
  unfold len
  rw [ite_eq_right h, exp_log]
  have := mul_pos hD.θ_pos (exp_pos (D.A * max 0 (log (D.t i / D.t j))))
  linarith

/-- A non-fast arrow has length at least `θ/2`. -/
theorem half_θ_le_len {i j : ι} (h : ¬ exp (1 / D.T') * D.t i < D.t j) :
    D.θ / 2 ≤ D.len i j := by
  unfold len
  rw [ite_eq_right h]
  have hθ := hD.θ_pos
  have h1 : 1 ≤ exp (D.A * max 0 (log (D.t i / D.t j))) :=
    one_le_exp (mul_nonneg hD.A_pos.le (le_max_left _ _))
  have h2 : log (1 + D.θ) ≤ log (1 + D.θ * exp (D.A * max 0 (log (D.t i / D.t j)))) :=
    log_le_log (by linarith) (by nlinarith)
  have h3 : 1 - (1 + D.θ)⁻¹ ≤ log (1 + D.θ) := one_sub_inv_le_log_of_pos (by linarith)
  have h4 : D.θ / 2 ≤ 1 - (1 + D.θ)⁻¹ := by
    rw [show 1 - (1 + D.θ)⁻¹ = D.θ / (1 + D.θ) by field_simp; ring,
      div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [hD.θ_le]
  linarith

/-- A non-fast arrow has length at least `θ A log(t_i/t_j)`: `e^{θy} ≤ 1 + θ e^y` for `y ≥ 0`
(weighted arithmetic–geometric means). -/
theorem mul_log_le_len {i j : ι} (h : ¬ exp (1 / D.T') * D.t i < D.t j) :
    D.θ * (D.A * log (D.t i / D.t j)) ≤ D.len i j := by
  rcases le_or_gt (log (D.t i / D.t j)) 0 with hl | hl
  · have : D.θ * (D.A * log (D.t i / D.t j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.θ_pos.le (mul_nonpos_of_nonneg_of_nonpos hD.A_pos.le hl)
    linarith [hD.len_nonneg i j]
  · unfold len
    rw [ite_eq_right h, max_eq_right hl.le]
    set y := D.A * log (D.t i / D.t j)
    have key : exp (D.θ * y) ≤ 1 + D.θ * exp y := by
      have := geom_mean_le_arith_mean2_weighted (w₁ := D.θ) (w₂ := 1 - D.θ) (p₁ := exp y)
        (p₂ := 1) hD.θ_pos.le (by linarith [hD.θ_le]) (exp_pos y).le zero_le_one (by ring)
      rw [one_rpow, mul_one, ← exp_mul, mul_comm y] at this
      linarith [hD.θ_pos]
    calc D.θ * y = log (exp (D.θ * y)) := (log_exp _).symm
      _ ≤ log (1 + D.θ * exp y) := log_le_log (exp_pos _) key

/-- A non-fast arrow has length at most `T' + 1` (paper L1960, stated there without proof). -/
theorem len_le {i j : ι} (harr : D.Arr i j) : D.len i j ≤ D.T' + 1 := by
  by_cases h : exp (1 / D.T') * D.t i < D.t j
  · unfold len
    rw [ite_eq_left h]
    linarith [hD.T'_pos]
  · rw [← exp_le_exp, hD.exp_len h, exp_add]
    have h1 : exp (D.A * max 0 (log (D.t i / D.t j))) ≤ exp D.T' :=
      exp_le_exp.2 (hD.mul_max_log_le harr)
    have h2 : 1 ≤ exp D.T' := one_le_exp hD.T'_pos.le
    have h3 := exp_one_gt_two
    have h4 : D.θ * exp (D.A * max 0 (log (D.t i / D.t j))) ≤ exp D.T' :=
      (mul_le_of_le_one_left (exp_pos _).le hD.θ_le).trans h1
    nlinarith

theorem B_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ D.B L := by
  unfold B
  have := hD.T'_pos
  have h1 : 0 ≤ 1 + 2 * L / D.θ := by
    have : 0 ≤ 2 * L / D.θ := div_nonneg (by linarith) hD.θ_pos.le
    linarith
  positivity

theorem T'_mul_le_B {L : ℝ} (hL : 0 ≤ L) : D.T' * (D.T' + 2) ≤ D.B L := by
  unfold B
  have hT := hD.T'_pos
  have h1 : 1 ≤ 1 + 2 * L / D.θ := by
    have : 0 ≤ 2 * L / D.θ := div_nonneg (by linarith) hD.θ_pos.le
    linarith
  have h2 : 1 ≤ exp (L / (D.θ * D.A)) := one_le_exp (div_nonneg hL hD.θA_pos.le)
  have h3 : 0 < D.T' * (D.T' + 2) := by positivity
  calc D.T' * (D.T' + 2) = D.T' * (D.T' + 2) * 1 * 1 := by ring
    _ ≤ D.T' * (D.T' + 2) * (1 + 2 * L / D.θ) * exp (L / (D.θ * D.A)) := by
        gcongr

theorem B_mono {L L' : ℝ} (hL : 0 ≤ L) (hLL' : L ≤ L') : D.B L ≤ D.B L' := by
  unfold B
  have hT := hD.T'_pos
  have hθ := hD.θ_pos
  have h1 : 0 ≤ 1 + 2 * L / D.θ := by
    have : 0 ≤ 2 * L / D.θ := div_nonneg (by linarith) hθ.le
    linarith
  have h2 : 0 ≤ D.T' * (D.T' + 2) * (1 + 2 * L' / D.θ) := by
    have : 0 ≤ 2 * L' / D.θ := div_nonneg (by linarith) hθ.le
    have : 0 ≤ 1 + 2 * L' / D.θ := by linarith
    positivity
  have h3 := hD.θA_pos
  gcongr

end Hyp

namespace Path

theorem nonneg (hD : D.Hyp) {i k : ι} {L : ℝ} (hp : D.Path i k L) : 0 ≤ L := by
  induction hp with
  | refl i hL => exact hL
  | @cons i j k L L' hij _ hL ih => linarith [hD.len_nonneg i j]

theorem mono {i k : ι} {L L' : ℝ} (hp : D.Path i k L) (hLL' : L ≤ L') : D.Path i k L' := by
  cases hp with
  | refl i hL => exact Path.refl i (hL.trans hLL')
  | cons hij hjk hL => exact Path.cons hij hjk (hL.trans hLL')

theorem trans {i j k : ι} {L₁ L₂ : ℝ} (h₁ : D.Path i j L₁) (h₂ : D.Path j k L₂) :
    D.Path i k (L₁ + L₂) := by
  induction h₁ with
  | refl i hL => exact h₂.mono (by linarith)
  | @cons i j' k' L L' hij _ hL ih => exact Path.cons hij (ih h₂) (by linarith)

/-- **Displacement along a path.** Along a path of length `L` from `i` to `k`,
`t_i ≤ e^{L/(θA)} t_k` and `t_i |x_i - x_k| ≤ B(L)`. -/
theorem bound (hD : D.Hyp) {i k : ι} {L : ℝ} (hp : D.Path i k L) :
    D.t i ≤ exp (L / (D.θ * D.A)) * D.t k ∧ D.t i * dist (D.x i) (D.x k) ≤ D.B L := by
  induction hp with
  | @refl i L hL =>
    refine ⟨?_, ?_⟩
    · have : 1 ≤ exp (L / (D.θ * D.A)) := one_le_exp (div_nonneg hL hD.θA_pos.le)
      nlinarith [hD.t_pos i]
    · rw [dist_self, mul_zero]
      exact hD.B_nonneg hL
  | @cons i j k L L' hij hjk hL ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hL' : 0 ≤ L' := hjk.nonneg hD
    have hlen := hD.len_nonneg i j
    have hθA := hD.θA_pos
    have hti := hD.t_pos i
    have htj := hD.t_pos j
    have htk := hD.t_pos k
    have hT := hD.T'_pos
    have htri : D.t i * dist (D.x i) (D.x k) ≤ D.T' + D.t i * dist (D.x j) (D.x k) := by
      have := dist_triangle (D.x i) (D.x j) (D.x k)
      nlinarith [hij.2]
    by_cases hf : exp (1 / D.T') * D.t i < D.t j
    · have hlen0 : D.len i j = 0 := by unfold len; rw [ite_eq_left hf]
      rw [hlen0, zero_add] at hL
      -- the step is fast: `t_i ≤ e^{-1/T'} t_j`
      have hstep : D.t i ≤ exp (-(1 / D.T')) * D.t j := by
        have := mul_lt_mul_of_pos_left hf (exp_pos (-(1 / D.T')))
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this
        exact this.le
      have hexp1 : exp (-(1 / D.T')) ≤ 1 := exp_le_one_iff.2 (by
        have : 0 < 1 / D.T' := by positivity
        linarith)
      refine ⟨?_, ?_⟩
      · calc D.t i ≤ exp (-(1 / D.T')) * D.t j := hstep
          _ ≤ 1 * D.t j := mul_le_mul_of_nonneg_right hexp1 htj.le
          _ = D.t j := one_mul _
          _ ≤ exp (L' / (D.θ * D.A)) * D.t k := ih1
          _ ≤ exp (L / (D.θ * D.A)) * D.t k := by gcongr
      · set e := exp (-(1 / D.T'))
        have he0 : 0 ≤ e := (exp_pos _).le
        -- `e (1 + 1/T') ≤ 1`
        have he : e * (1 + 1 / D.T') ≤ 1 := by
          have h1 := add_one_le_exp (1 / D.T')
          have h2 : e * exp (1 / D.T') = 1 := by
            rw [← exp_add, neg_add_cancel, exp_zero]
          calc e * (1 + 1 / D.T') = e * (1 / D.T' + 1) := by ring
            _ ≤ e * exp (1 / D.T') := mul_le_mul_of_nonneg_left h1 he0
            _ = 1 := h2
        have hBL : D.B L' ≤ D.B L := hD.B_mono hL' hL
        have hB0 : D.T' * (D.T' + 2) ≤ D.B L := hD.T'_mul_le_B (hL'.trans hL)
        have hjump : D.t i * dist (D.x j) (D.x k) ≤ e * D.B L := by
          calc D.t i * dist (D.x j) (D.x k) ≤ e * D.t j * dist (D.x j) (D.x k) :=
                mul_le_mul_of_nonneg_right hstep dist_nonneg
            _ = e * (D.t j * dist (D.x j) (D.x k)) := by ring
            _ ≤ e * D.B L := mul_le_mul_of_nonneg_left (ih2.trans hBL) he0
        -- `T' ≤ (1 - e) B(L)`
        have he' : e * (D.T' + 1) ≤ D.T' := by
          have : e * (1 + 1 / D.T') * D.T' ≤ 1 * D.T' := mul_le_mul_of_nonneg_right he hT.le
          have e2 : e * (1 + 1 / D.T') * D.T' = e * (D.T' + 1) := by field_simp
          linarith
        have hkey : D.T' ≤ (1 - e) * D.B L := by
          have h1e : 0 ≤ 1 - e := by
            have : e ≤ 1 := by
              have : e * 1 ≤ e * (1 + 1 / D.T') :=
                mul_le_mul_of_nonneg_left (by have : 0 < 1 / D.T' := (by positivity); linarith) he0
              linarith
            linarith
          calc D.T' ≤ (1 - e) * (D.T' * (D.T' + 2)) := by nlinarith
            _ ≤ (1 - e) * D.B L := mul_le_mul_of_nonneg_left hB0 h1e
        linarith
    · set ℓ := D.len i j
      have hℓ : D.θ / 2 ≤ ℓ := hD.half_θ_le_len hf
      have hlog : D.θ * (D.A * log (D.t i / D.t j)) ≤ ℓ := hD.mul_log_le_len hf
      -- the momentum drops at most by `e^{ℓ/(θA)}`
      have hstep : D.t i ≤ exp (ℓ / (D.θ * D.A)) * D.t j := by
        have h1 : log (D.t i / D.t j) ≤ ℓ / (D.θ * D.A) := by
          rw [le_div_iff₀ hθA]
          linarith
        have h2 : D.t i / D.t j ≤ exp (ℓ / (D.θ * D.A)) := by
          rw [← exp_log (div_pos hti htj)]
          exact exp_le_exp.2 h1
        rwa [div_le_iff₀ htj] at h2
      have hexpL : exp (ℓ / (D.θ * D.A)) * exp (L' / (D.θ * D.A)) ≤ exp (L / (D.θ * D.A)) := by
        rw [← exp_add]
        apply exp_le_exp.2
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hθA.le
      refine ⟨?_, ?_⟩
      · calc D.t i ≤ exp (ℓ / (D.θ * D.A)) * D.t j := hstep
          _ ≤ exp (ℓ / (D.θ * D.A)) * (exp (L' / (D.θ * D.A)) * D.t k) := by gcongr
          _ = exp (ℓ / (D.θ * D.A)) * exp (L' / (D.θ * D.A)) * D.t k := by ring
          _ ≤ exp (L / (D.θ * D.A)) * D.t k := by gcongr
      · have hjump : D.t i * dist (D.x j) (D.x k) ≤ exp (ℓ / (D.θ * D.A)) * D.B L' := by
          calc D.t i * dist (D.x j) (D.x k) ≤ exp (ℓ / (D.θ * D.A)) * D.t j * dist (D.x j) (D.x k) :=
                mul_le_mul_of_nonneg_right hstep dist_nonneg
            _ = exp (ℓ / (D.θ * D.A)) * (D.t j * dist (D.x j) (D.x k)) := by ring
            _ ≤ exp (ℓ / (D.θ * D.A)) * D.B L' := mul_le_mul_of_nonneg_left ih2 (exp_pos _).le
        set X := D.T' * (D.T' + 2)
        have hX : D.T' ≤ X := by
          show D.T' ≤ D.T' * (D.T' + 2)
          nlinarith
        set Y := exp (L / (D.θ * D.A))
        have hY : 1 ≤ Y := one_le_exp (div_nonneg (by linarith) hθA.le)
        have hBL' : exp (ℓ / (D.θ * D.A)) * D.B L' ≤ X * (1 + 2 * L' / D.θ) * Y := by
          unfold B
          calc exp (ℓ / (D.θ * D.A)) * (X * (1 + 2 * L' / D.θ) * exp (L' / (D.θ * D.A)))
              = X * (1 + 2 * L' / D.θ) * (exp (ℓ / (D.θ * D.A)) * exp (L' / (D.θ * D.A))) := by
                ring
            _ ≤ X * (1 + 2 * L' / D.θ) * Y := by
                have : 0 ≤ X * (1 + 2 * L' / D.θ) := by
                  have : 0 ≤ 2 * L' / D.θ := div_nonneg (by linarith) hD.θ_pos.le
                  have : 0 ≤ X := by positivity
                  positivity
                exact mul_le_mul_of_nonneg_left hexpL this
        have hgap : D.T' + X * (1 + 2 * L' / D.θ) * Y ≤ D.B L := by
          unfold B
          have hθ := hD.θ_pos
          have h1 : 1 ≤ 2 * (L - L') / D.θ := by
            rw [le_div_iff₀ hθ]
            linarith
          have h2 : X * (1 + 2 * L / D.θ) * Y - X * (1 + 2 * L' / D.θ) * Y =
              X * (2 * (L - L') / D.θ) * Y := by
            field_simp
            ring
          have h3 : D.T' ≤ X * (2 * (L - L') / D.θ) * Y := by
            have : X * 1 * 1 ≤ X * (2 * (L - L') / D.θ) * Y := by
              have hX0 : 0 ≤ X := by positivity
              gcongr
            linarith
          linarith
        linarith

end Path

section Heights

variable (hD : D.Hyp)
include hD

theorem q_set_nonempty (i : ι) :
    (10 * D.T') ∈ {L : ℝ | 0 ≤ L ∧ (10 * D.T' ≤ L ∨ ∃ l ∈ D.E, D.Path i l L)} :=
  ⟨by linarith [hD.T'_pos], Or.inl le_rfl⟩

omit hD in
theorem q_set_bddBelow (i : ι) :
    BddBelow {L : ℝ | 0 ≤ L ∧ (10 * D.T' ≤ L ∨ ∃ l ∈ D.E, D.Path i l L)} :=
  ⟨0, fun _ hL => hL.1⟩

theorem q_nonneg (i : ι) : 0 ≤ D.q i :=
  le_csInf ⟨_, q_set_nonempty hD i⟩ fun _ hL => hL.1

theorem q_le (i : ι) : D.q i ≤ 10 * D.T' :=
  csInf_le (q_set_bddBelow (D := D) i) (q_set_nonempty hD i)

theorem q_eq_zero {i : ι} (hi : i ∈ D.E) : D.q i = 0 :=
  le_antisymm (csInf_le (q_set_bddBelow (D := D) i) ⟨le_rfl, Or.inr ⟨i, hi, Path.refl i le_rfl⟩⟩)
    (q_nonneg hD i)

/-- The triangle inequality `q_i ≤ ℓ_ij + q_j` along an arrow. -/
theorem q_le_len_add {i j : ι} (harr : D.Arr i j) : D.q i ≤ D.len i j + D.q j := by
  have hlen := hD.len_nonneg i j
  have : D.q i - D.len i j ≤ D.q j := by
    refine le_csInf ⟨_, q_set_nonempty hD j⟩ fun L hL => ?_
    have hmem : D.len i j + L ∈ {L : ℝ | 0 ≤ L ∧ (10 * D.T' ≤ L ∨ ∃ l ∈ D.E, D.Path i l L)} := by
      refine ⟨by linarith [hL.1], ?_⟩
      rcases hL.2 with h10 | ⟨l, hl, hp⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨l, hl, Path.cons harr hp le_rfl⟩
    have := csInf_le (q_set_bddBelow (D := D) i) hmem
    unfold q
    linarith
  linarith

theorem q_le_of_path {i k : ι} {L : ℝ} (hp : D.Path i k L) : D.q i ≤ L + D.q k := by
  induction hp with
  | @refl i L hL => linarith
  | @cons i j k L L' hij _ hL ih =>
    have := q_le_len_add hD hij
    linarith

theorem exists_path_of_q_lt {i : ι} (hq : D.q i < 10 * D.T') :
    ∃ L < 10 * D.T', ∃ l ∈ D.E, D.Path i l L := by
  obtain ⟨L, hL, hLlt⟩ := exists_lt_of_csInf_lt ⟨_, q_set_nonempty hD i⟩ hq
  rcases hL.2 with h10 | ⟨l, hl, hp⟩
  · linarith
  · exact ⟨L, hLlt, l, hl, hp⟩

omit hD in
theorem h_nonneg (i : ι) : 0 ≤ D.h i := by
  unfold h
  split_ifs
  · exact (exp_pos _).le
  · exact le_rfl

theorem h_le_one (i : ι) : D.h i ≤ 1 := by
  unfold h
  split_ifs
  · rw [← exp_zero]
    exact exp_le_exp.2 (by linarith [q_le hD i])
  · exact zero_le_one

omit hD in
theorem h_pos_iff {i : ι} : 0 < D.h i ↔ 0 < D.q i := by
  unfold h
  split_ifs with hq
  · exact ⟨fun _ => hq, fun _ => exp_pos _⟩
  · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hq⟩

theorem h_eq_zero_of_mem {i : ι} (hi : i ∈ D.E) : D.h i = 0 := by
  unfold h
  rw [q_eq_zero hD hi, ite_eq_right (lt_irrefl 0)]

omit hD in
theorem h_mono {i j : ι} (hq : D.q i ≤ D.q j) : D.h i ≤ D.h j := by
  unfold h
  split_ifs with hi hj hj
  · exact exp_le_exp.2 (by linarith)
  · exact absurd (lt_of_lt_of_le hi hq) hj
  · exact (exp_pos _).le
  · exact le_rfl

theorem h_eq_one {i : ι} (hq : D.q i = 10 * D.T') : D.h i = 1 := by
  unfold h
  rw [hq, ite_eq_left (by linarith [hD.T'_pos]), sub_self, exp_zero]

/-- Fast arrows do not decrease the height (closure, L1942). -/
theorem h_le_of_fast {i j : ι} (harr : D.Arr i j) (hf : exp (1 / D.T') * D.t i < D.t j) :
    D.h i ≤ D.h j := by
  apply h_mono
  have := q_le_len_add hD harr
  unfold len at this
  rw [ite_eq_left hf, zero_add] at this
  exact this

/-- **One crossing** (L1950–1952). For an arrow `i → j` with `h_j > 0`,
`(h_i - h_j)_+ ≤ (e^{ℓ_ij} - 1) min(h_i, h_j)`. -/
theorem h_cross {i j : ι} (harr : D.Arr i j) (hj : 0 < D.h j) :
    max (D.h i - D.h j) 0 ≤ (exp (D.len i j) - 1) * min (D.h i) (D.h j) := by
  have hexp : 0 ≤ exp (D.len i j) - 1 := by
    have := one_le_exp (hD.len_nonneg i j)
    linarith
  rcases le_or_gt (D.h i) (D.h j) with hij | hij
  · rw [max_eq_right (by linarith)]
    exact mul_nonneg hexp (le_min (h_nonneg i) (h_nonneg j))
  · rw [max_eq_left (by linarith), min_eq_right hij.le]
    have hqi : 0 < D.q i := h_pos_iff.1 (hj.trans hij)
    have hqj : 0 < D.q j := h_pos_iff.1 hj
    have hi' : D.h i = exp (D.q i - 10 * D.T') := by unfold h; rw [ite_eq_left hqi]
    have hj' : D.h j = exp (D.q j - 10 * D.T') := by unfold h; rw [ite_eq_left hqj]
    have htri := q_le_len_add hD harr
    have : D.h i ≤ exp (D.len i j) * D.h j := by
      rw [hi', hj', ← exp_add]
      exact exp_le_exp.2 (by linarith)
    linarith

/-- A crossing into a site of height zero starts at height `≤ e^{ℓ_ij - 10T'}` (L1959–1960). -/
theorem h_le_of_h_eq_zero {i j : ι} (harr : D.Arr i j) (hj : D.h j = 0) :
    D.h i ≤ exp (D.len i j - 10 * D.T') := by
  have hqj : D.q j = 0 := by
    by_contra hne
    have := h_pos_iff.2 (lt_of_le_of_ne (q_nonneg hD j) (Ne.symm hne))
    linarith
  have htri := q_le_len_add hD harr
  unfold h
  split_ifs
  · exact exp_le_exp.2 (by linarith)
  · exact (exp_pos _).le

variable [Fintype ι]

/-- **The reachable weight** (L1942–1947). The sites with `q_i < 10T'` carry weight at most
`(4B(10T')/A + 1)² e^{10T' r/(θA)}/(1 - 2^{-r})` times the excluded weight. -/
theorem sum_q_lt_le :
    ∑ i ∈ univ.filter (fun i => D.q i < 10 * D.T'), D.t i ^ D.r ≤
      (4 * D.B (10 * D.T') / D.A + 1) ^ 2 * exp (10 * D.T' / (D.θ * D.A)) ^ D.r /
        (1 - 2 ^ (-D.r)) * ∑ l ∈ D.E, D.t l ^ D.r := by
  classical
  set S := univ.filter (fun i => D.q i < 10 * D.T')
  set t₀ : ι → ℝ := fun l => exp (10 * D.T' / (D.θ * D.A)) * D.t l
  set P := D.B (10 * D.T')
  let near : ι → ι → Prop := fun i l => D.t i ≤ t₀ l ∧ D.t i * dist (D.x i) (D.x l) ≤ P
  have hθA := hD.θA_pos
  have hnear : ∀ i ∈ S, ∃ l ∈ D.E, near i l := by
    intro i hi
    obtain ⟨L, hL, l, hl, hp⟩ := exists_path_of_q_lt hD (mem_filter.1 hi).2
    obtain ⟨h1, h2⟩ := hp.bound hD
    have hL0 := hp.nonneg hD
    refine ⟨l, hl, ?_, h2.trans (hD.B_mono hL0 hL.le)⟩
    calc D.t i ≤ exp (L / (D.θ * D.A)) * D.t l := h1
      _ ≤ t₀ l := by
          apply mul_le_mul_of_nonneg_right _ (hD.t_pos l).le
          exact exp_le_exp.2 (div_le_div_of_nonneg_right hL.le hθA.le)
  have step1 : ∑ i ∈ S, D.t i ^ D.r ≤
      ∑ i ∈ S, ∑ l ∈ D.E, if near i l then D.t i ^ D.r else 0 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨l, hl, hnl⟩ := hnear i hi
    have := single_le_sum (f := fun l => if near i l then D.t i ^ D.r else 0)
      (fun l _ => by split_ifs <;> [exact (rpow_pos_of_pos (hD.t_pos i) _).le; exact le_rfl]) hl
    simpa [hnl] using this
  rw [sum_comm] at step1
  refine step1.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [← sum_filter]
  have hdy := sum_rpow_le_of_dyadic (S.filter fun i => near i l) D.x D.t (D.x l)
    (t₀ := t₀ l) (P := P) (a := D.A) (r := D.r) (fun i _ => hD.t_pos i)
    (fun i hi => (mem_filter.1 hi).2.1) (mul_pos (exp_pos _) (hD.t_pos l))
    (fun i hi => (mem_filter.1 hi).2.2) hD.A_pos
    (fun i _ j _ hij => hD.sep i j hij) hD.r_pos
  refine hdy.trans (le_of_eq ?_)
  simp only [t₀]
  rw [mul_rpow (exp_pos _).le (hD.t_pos l).le]
  ring

/-- Every site reaches a terminal site along fast arrows. -/
theorem exists_terminal (i : ι) : ∃ τ, D.Terminal τ ∧ D.Path i τ 0 := by
  classical
  set R := univ.filter fun k => D.Path i k 0
  have hiR : i ∈ R := mem_filter.2 ⟨mem_univ _, Path.refl i le_rfl⟩
  obtain ⟨τ, hτR, hmax⟩ := R.exists_max_image D.t ⟨i, hiR⟩
  refine ⟨τ, fun j hτj => ?_, (mem_filter.1 hτR).2⟩
  by_contra hlt
  push Not at hlt
  have hlen : D.len τ j = 0 := by unfold len; rw [ite_eq_left hlt]
  have hτj' : D.Path τ j 0 := Path.cons hτj (Path.refl j le_rfl) (by rw [hlen]; norm_num)
  have hij : D.Path i j 0 := by
    simpa using Path.trans (mem_filter.1 hτR).2 hτj'
  have := hmax j (mem_filter.2 ⟨mem_univ _, hij⟩)
  have h1 : D.t τ ≤ exp (1 / D.T') * D.t τ := by
    have := one_le_exp (by have := hD.T'_pos; positivity : (0 : ℝ) ≤ 1 / D.T')
    nlinarith [hD.t_pos τ]
  linarith

omit [Fintype ι] in
open Classical in
/-- The sites reaching `τ` along fast arrows carry weight at most
`(4B(0)/A + 1)² t_τ^r/(1 - 2^{-r})`. -/
theorem sum_path_zero_le (τ : ι) (S : Finset ι) :
    ∑ i ∈ S.filter (fun i => D.Path i τ 0), D.t i ^ D.r ≤
      (4 * D.B 0 / D.A + 1) ^ 2 * D.t τ ^ D.r / (1 - 2 ^ (-D.r)) := by
  classical
  refine sum_rpow_le_of_dyadic _ D.x D.t (D.x τ) (fun i _ => hD.t_pos i) (fun i hi => ?_)
    (hD.t_pos τ) (fun i hi => ((mem_filter.1 hi).2.bound hD).2) hD.A_pos
    (fun i _ j _ hij => hD.sep i j hij) hD.r_pos
  have := ((mem_filter.1 hi).2.bound hD).1
  simpa using this

end Heights

end Data

end LTSmallExp.Selection.CutAux
