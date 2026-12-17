import LTSmallExp.Selection.Cut.Graph
import LTSmallExp.Selection.Cut.Average

/-!
# Boundary cost and nominal gain of the directed cut

Paper, Section 11, L1928–1931 and L1948–1971; blueprint `docs/blueprint/selection.md` §3.2
(C5)–(C7).

The boundary cost `bdry` and the nominal gain `gnom` are those of `(cut)` (`boundary`, `Gnom` in
`Selection/Cut.lean`) for generic parameters. Both are written as pair forms in the sense of
`Cut/Average.lean`:

* `bdry F` is the cut form of the weights `α_ij = 𝟙_{i → j} t_i^r e^{-2 t_i |x_i - x_j|}`;
* `gnom F` dominates the joint form of `β_ij`, the halved near term of `{i, j}` plus, for a
  downward far arrow `i → j` (`t_i > e^{d/2} t_j`), the far term of `j` with witness `i` divided
  by the multiplicity bound `N₁ = (2T'²/A² + 1)²` of such witnesses (`jointForm_le_gnom`). This
  replaces the maximum in the far term by an average, which is what the crossing estimates use
  ("multiplicity at `j`", L1957–1958).

`coeff_le` is the estimate of one crossing (L1948–1960): for an arrow `i → j`,
`α_ij (h_i - h_j)_+ ≤ e^{1 - 9T'} t_i^r 𝟙_{i → j non-fast} + 8θ β_ij min(h_i, h_j)`.
Upward and level arrows are paid by the near term since `vs ≤ 1`; downward arrows satisfy
`α_ij e^{A s} ≤ t_j^r e^{-2v} e^{-vs/2}` (here the separation `v ≥ A ≥ 2r` is used, which the
paper leaves implicit) and are paid by the near term (`s ≤ d/2`) or the far term of `j`
(`s > d/2`, with `e^{-Ad/4}` absorbing the polynomial losses). `sum_coeff_le` sums this; the
non-fast exits of a site are at most `N₀ = (2T' e^{1/T'}/A + 1)²` by packing.

The constants `N₂` and `c₇` enter the lower bound in every trial (L1963–1970,
`Cut/Lower.lean`): each terminal site of `F_u` has an exit, which contributes at least
`c₇ t_τ^r` to the boundary or to the gain, and the terminal sites carry at least `1/N₂` of the
weight of `F_u`.
-/

open Finset Real

noncomputable section

namespace LTSmallExp.Selection.CutAux

/-- `L(v)² = e^{-2v}/(1 + v)` (L1180). -/
def lsq (v : ℝ) : ℝ :=
  exp (-(2 * v)) / (1 + v)

theorem lsq_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ lsq v := by
  unfold lsq
  positivity

/-- `L(v)² ≥ e^{-2V}/(1 + V)` for `0 ≤ v ≤ V`. -/
theorem lsq_ge {v V : ℝ} (hv : 0 ≤ v) (hvV : v ≤ V) : exp (-(2 * V)) / (1 + V) ≤ lsq v := by
  unfold lsq
  have h1 : exp (-(2 * V)) ≤ exp (-(2 * v)) := exp_le_exp.2 (by linarith)
  exact div_le_div₀ (exp_pos _).le h1 (by linarith) (by linarith)

namespace Data

variable {ι : Type*} (D : Data ι)

/-- The slower distance `v_ij = min(t_i, t_j) |x_i - x_j|`. -/
def sd (i j : ι) : ℝ :=
  min (D.t i) (D.t j) * dist (D.x i) (D.x j)

/-- The gap `s_ij = |log(t_i/t_j)|`. -/
def gp (i j : ι) : ℝ :=
  |log (D.t i / D.t j)|

open Classical in
/-- The near term `min(t_i,t_j)^r L(v)² v/(1 + vs)` when `s ≤ d/2` and `v ≤ T'`. -/
def near (i j : ι) : ℝ :=
  if D.gp i j ≤ D.d / 2 ∧ D.sd i j ≤ D.T' then
    min (D.t i) (D.t j) ^ D.r * lsq (D.sd i j) * (D.sd i j / (1 + D.sd i j * D.gp i j))
  else 0

open Classical in
/-- The far witness `max_{j ∈ F, t_j > e^{d/2} t_i, v_ij ≤ T'} L(v_ij)²/(1 + s_ij)`. -/
def far (F : Finset ι) (i : ι) : ℝ :=
  (((F.filter fun j => exp (D.d / 2) * D.t i < D.t j ∧ D.sd i j ≤ D.T').sup
    fun j => (lsq (D.sd i j) / (1 + D.gp i j)).toNNReal : NNReal) : ℝ)

open Classical in
/-- The boundary cost `∑_{i ∈ F, j ∉ F, i → j} t_i^r e^{-2 t_i |x_i - x_j|}`. -/
def bdry [Fintype ι] (F : Finset ι) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ univ \ F,
    if D.Arr i j then D.t i ^ D.r * exp (-(2 * (D.t i * dist (D.x i) (D.x j)))) else 0

open Classical in
/-- The nominal gain. -/
def gnom (F : Finset ι) : ℝ :=
  (1 / 2) * ∑ i ∈ F, ∑ j ∈ F.erase i, D.near i j + D.lam * ∑ i ∈ F, D.t i ^ D.r * D.far F i

open Classical in
/-- The cut weight of a pair. -/
def α (i j : ι) : ℝ :=
  if D.Arr i j then D.t i ^ D.r * exp (-(2 * (D.t i * dist (D.x i) (D.x j)))) else 0

/-- The multiplicity bound for the faster far witnesses of a site. -/
def N₁ : ℝ :=
  (2 * D.T' ^ 2 / D.A ^ 2 + 1) ^ 2

/-- The multiplicity bound for the non-fast exits of a site. -/
def N₀ : ℝ :=
  (2 * D.T' * exp (1 / D.T') / D.A + 1) ^ 2

/-- The weight ratio of the sites reaching a terminal site along fast arrows. -/
def N₂ : ℝ :=
  (4 * D.B 0 / D.A + 1) ^ 2 / (1 - 2 ^ (-D.r))

/-- The contribution of one terminal site, in units of its weight. -/
def c₇ : ℝ :=
  exp (-(2 * D.T')) * min 1 (min (D.A / D.T' / (4 * (1 + D.T')))
    (D.lam / D.N₁ * (D.A / D.T') / ((1 + D.T') * (1 + D.T' / D.A))))

open Classical in
/-- The joint weight of a pair: the halved near term plus the averaged far term of `j` with
witness `i`. -/
def β (i j : ι) : ℝ :=
  (if i ≠ j then D.near i j / 2 else 0) +
    if D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i then
      D.lam / D.N₁ * (D.t j ^ D.r * (lsq (D.sd j i) / (1 + D.gp j i)))
    else 0

variable {D}

theorem sd_comm (i j : ι) : D.sd i j = D.sd j i := by
  unfold sd
  rw [min_comm, dist_comm]

theorem gp_comm (i j : ι) : D.gp i j = D.gp j i := by
  unfold gp
  rw [← abs_neg, ← log_inv, inv_div]

theorem gp_nonneg (i j : ι) : 0 ≤ D.gp i j :=
  abs_nonneg _

theorem far_nonneg (F : Finset ι) (i : ι) : 0 ≤ D.far F i :=
  NNReal.coe_nonneg _

theorem bdry_eq [Fintype ι] (F : Finset ι) : D.bdry F = cutForm D.α F :=
  rfl

section Hyp

variable (hD : D.Hyp)
include hD

theorem sd_nonneg (i j : ι) : 0 ≤ D.sd i j :=
  mul_nonneg (le_min (hD.t_pos i).le (hD.t_pos j).le) dist_nonneg

theorem near_nonneg (i j : ι) : 0 ≤ D.near i j := by
  unfold near
  split_ifs
  · have h1 := sd_nonneg hD i j
    have h2 := gp_nonneg (D := D) i j
    have h3 : 0 ≤ min (D.t i) (D.t j) ^ D.r :=
      rpow_nonneg (le_min (hD.t_pos i).le (hD.t_pos j).le) _
    have h4 : 0 ≤ D.sd i j / (1 + D.sd i j * D.gp i j) := by positivity
    exact mul_nonneg (mul_nonneg h3 (lsq_nonneg h1)) h4
  · exact le_rfl

omit hD in
theorem N₁_pos : 0 < D.N₁ := by
  unfold N₁
  positivity

theorem α_nonneg (i j : ι) : 0 ≤ D.α i j := by
  unfold α
  split_ifs
  · exact mul_nonneg (rpow_nonneg (hD.t_pos i).le _) (exp_pos _).le
  · exact le_rfl

theorem β_nonneg (i j : ι) : 0 ≤ D.β i j := by
  unfold β
  apply add_nonneg
  · split_ifs
    · exact div_nonneg (near_nonneg hD i j) zero_le_two
    · exact le_rfl
  · split_ifs
    · have := sd_nonneg hD j i
      have := gp_nonneg (D := D) j i
      have := hD.lam_pos
      have := N₁_pos (D := D)
      have := lsq_nonneg (sd_nonneg hD j i)
      have := rpow_nonneg (hD.t_pos j).le D.r
      positivity
    · exact le_rfl

theorem gnom_nonneg (F : Finset ι) : 0 ≤ D.gnom F := by
  unfold gnom
  apply add_nonneg
  · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => near_nonneg hD i j)
  · exact mul_nonneg hD.lam_pos.le
      (sum_nonneg fun i _ => mul_nonneg (rpow_nonneg (hD.t_pos i).le _) (far_nonneg F i))

/-- For an arrow `i → j` with `t_j < t_i`, the gap is at most `T'/A`. -/
theorem gp_le_of_lt {i j : ι} (harr : D.Arr i j) (hlt : D.t j < D.t i) :
    D.gp i j ≤ D.T' / D.A := by
  have hl : 0 < log (D.t i / D.t j) :=
    log_pos ((one_lt_div (hD.t_pos j)).2 hlt)
  have h := hD.mul_max_log_le harr
  rw [max_eq_right hl.le] at h
  unfold gp
  rw [abs_of_pos hl, le_div_iff₀ hD.A_pos]
  linarith

/-- The momentum ratio across an arrow of the slower endpoint: `min(t_i, t_j) ≥ (A/T') t_i`. -/
theorem min_ge {i j : ι} (harr : D.Arr i j) : D.A / D.T' * D.t i ≤ min (D.t i) (D.t j) := by
  have hT := hD.T'_pos
  have hAT : D.A / D.T' ≤ 1 := (div_le_one hT).2 hD.A_le
  refine le_min ?_ ?_
  · nlinarith [hD.t_pos i]
  · have := hD.le_of_arr harr
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    linarith

/-- `x^r ≥ (A/T') y^r` whenever `x ≥ (A/T') y`. -/
theorem rpow_ge {a b : ℝ} (hb : 0 < b) (hab : D.A / D.T' * b ≤ a) :
    D.A / D.T' * b ^ D.r ≤ a ^ D.r := by
  have hT := hD.T'_pos
  have hAT0 : 0 < D.A / D.T' := div_pos hD.A_pos hT
  have hAT : D.A / D.T' ≤ 1 := (div_le_one hT).2 hD.A_le
  calc D.A / D.T' * b ^ D.r ≤ (D.A / D.T') ^ D.r * b ^ D.r := by
        gcongr
        simpa using rpow_le_rpow_of_exponent_ge hAT0 hAT hD.r_le
    _ = (D.A / D.T' * b) ^ D.r := (mul_rpow hAT0.le hb.le).symm
    _ ≤ a ^ D.r := rpow_le_rpow (mul_pos hAT0 hb).le hab hD.r_pos.le

omit hD in
theorem α_eq {i j : ι} (harr : D.Arr i j) :
    D.α i j = D.t i ^ D.r * exp (-(2 * (D.t i * dist (D.x i) (D.x j)))) := by
  unfold α
  rw [ite_eq_left harr]

omit hD in
theorem near_eq {i j : ι} (h : D.gp i j ≤ D.d / 2 ∧ D.sd i j ≤ D.T') :
    D.near i j =
      min (D.t i) (D.t j) ^ D.r * lsq (D.sd i j) * (D.sd i j / (1 + D.sd i j * D.gp i j)) := by
  unfold near
  rw [ite_eq_left h]

theorem β_ge_near {i j : ι} (hij : i ≠ j) : D.near i j / 2 ≤ D.β i j := by
  unfold β
  rw [ite_eq_left hij]
  apply le_add_of_nonneg_right
  split_ifs
  · have := sd_nonneg hD j i
    have := gp_nonneg (D := D) j i
    have := hD.lam_pos
    have := N₁_pos (D := D)
    have := lsq_nonneg (sd_nonneg hD j i)
    have := rpow_nonneg (hD.t_pos j).le D.r
    positivity
  · exact le_rfl

theorem β_ge_far {i j : ι} (harr : D.Arr i j) (hfar : exp (D.d / 2) * D.t j < D.t i) :
    D.lam / D.N₁ * (D.t j ^ D.r * (lsq (D.sd j i) / (1 + D.gp j i))) ≤ D.β i j := by
  unfold β
  rw [ite_eq_left (show D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i from ⟨harr, hfar⟩)]
  apply le_add_of_nonneg_left
  split_ifs
  · exact div_nonneg (near_nonneg hD i j) zero_le_two
  · exact le_rfl

/-- **Upward and level crossings** (L1951): for a non-fast arrow `i → j` with `t_i ≤ t_j`,
`α_ij ≤ 4 near(i, j)`, since `s ≤ 1/T' ≤ d/2`, `vs ≤ 1` and `v ≥ A ≥ 1`. -/
theorem α_le_near_up {i j : ι} (harr : D.Arr i j) (hle : D.t i ≤ D.t j)
    (hnf : D.t j ≤ exp (1 / D.T') * D.t i) : D.α i j ≤ 4 * D.near i j := by
  have hti := hD.t_pos i
  have htj := hD.t_pos j
  have hT := hD.T'_pos
  have hsd : D.sd i j = D.t i * dist (D.x i) (D.x j) := by
    unfold sd
    rw [min_eq_left hle]
  have hv1 : 1 ≤ D.sd i j := hD.one_le_A.trans (hD.sep i j harr.1)
  have hvT : D.sd i j ≤ D.T' := hsd ▸ harr.2
  have hgp : D.gp i j ≤ 1 / D.T' := by
    unfold gp
    have h1 : log (D.t i / D.t j) ≤ 0 := log_nonpos (div_pos hti htj).le ((div_le_one htj).2 hle)
    rw [abs_of_nonpos h1, ← log_inv, inv_div]
    calc log (D.t j / D.t i) ≤ log (exp (1 / D.T')) :=
          log_le_log (div_pos htj hti) ((div_le_iff₀ hti).2 hnf)
      _ = 1 / D.T' := log_exp _
  have hgp0 := gp_nonneg (D := D) i j
  rw [near_eq ⟨hgp.trans hD.inv_le, hvT⟩, α_eq harr, min_eq_left hle, ← hsd]
  set v := D.sd i j
  set s := D.gp i j
  have hvs : v * s ≤ 1 := by
    calc v * s ≤ D.T' * (1 / D.T') :=
          mul_le_mul hvT hgp hgp0 hT.le
      _ = 1 := by field_simp
  have hP : 0 ≤ D.t i ^ D.r * exp (-(2 * v)) := mul_nonneg (rpow_nonneg hti.le _) (exp_pos _).le
  have hfrac : 1 / 4 ≤ v / ((1 + v) * (1 + v * s)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have e : D.t i ^ D.r * lsq v * (v / (1 + v * s)) =
      D.t i ^ D.r * exp (-(2 * v)) * (v / ((1 + v) * (1 + v * s))) := by
    unfold lsq
    field_simp
  rw [e]
  nlinarith

/-- **The downward inequality** (L1953–1955):
`α_ij e^{A s} ≤ t_j^r e^{-2v} e^{-vs/2}` for an arrow `i → j` with `t_j < t_i`,
`s = log(t_i/t_j)`, `v = t_j |x_i - x_j|`. It uses `e^s - 1 ≥ s` and `r + A ≤ 3v/2`, i.e. the
separation `v ≥ A` and `2r ≤ A`. -/
theorem α_down {i j : ι} (harr : D.Arr i j) (hlt : D.t j < D.t i) :
    D.α i j * exp (D.A * log (D.t i / D.t j)) ≤
      D.t j ^ D.r * exp (-(2 * D.sd i j)) * exp (-(D.sd i j * log (D.t i / D.t j) / 2)) := by
  have hti := hD.t_pos i
  have htj := hD.t_pos j
  set s := log (D.t i / D.t j) with hs
  have hs0 : 0 < s := log_pos ((one_lt_div htj).2 hlt)
  have hsd : D.sd i j = D.t j * dist (D.x i) (D.x j) := by
    unfold sd
    rw [min_eq_right hlt.le]
  set v := D.sd i j
  have hvA : D.A ≤ v := hD.sep i j harr.1
  have hexps : exp s = D.t i / D.t j := exp_log (div_pos hti htj)
  have hti_eq : D.t i = D.t j * exp s := by
    rw [hexps]
    field_simp
  have hdist : D.t i * dist (D.x i) (D.x j) = exp s * v := by
    rw [hsd, hti_eq]
    ring
  have hpow : D.t i ^ D.r = D.t j ^ D.r * exp (s * D.r) := by
    rw [hti_eq, mul_rpow htj.le (exp_pos s).le, ← exp_mul]
  rw [α_eq harr, hdist, hpow]
  have hexp_s : s + 1 ≤ exp s := add_one_le_exp s
  have hkey : s * D.r + -(2 * (exp s * v)) + D.A * s ≤ -(2 * v) + -(v * s / 2) := by
    have hr := hD.two_r_le
    have hv0 : 0 ≤ v := le_trans hD.A_pos.le hvA
    nlinarith
  calc D.t j ^ D.r * exp (s * D.r) * exp (-(2 * (exp s * v))) * exp (D.A * s)
      = D.t j ^ D.r * exp (s * D.r + -(2 * (exp s * v)) + D.A * s) := by
        rw [exp_add, exp_add]
        ring
    _ ≤ D.t j ^ D.r * exp (-(2 * v) + -(v * s / 2)) := by
        gcongr
    _ = D.t j ^ D.r * exp (-(2 * v)) * exp (-(v * s / 2)) := by
        rw [exp_add]
        ring

/-- **Downward crossings with small gap** (L1956): for `t_j < t_i` and `s ≤ d/2`,
`t_j^r e^{-2v} e^{-vs/2} ≤ 4 near(i, j)`, since `(1 + vs) e^{-vs/2} ≤ 2` and `v ≥ 1`. -/
theorem down_le_near {i j : ι} (harr : D.Arr i j) (hlt : D.t j < D.t i)
    (hs : D.gp i j ≤ D.d / 2) :
    D.t j ^ D.r * exp (-(2 * D.sd i j)) * exp (-(D.sd i j * log (D.t i / D.t j) / 2)) ≤
      4 * D.near i j := by
  have hti := hD.t_pos i
  have htj := hD.t_pos j
  have hl : 0 < log (D.t i / D.t j) := log_pos ((one_lt_div htj).2 hlt)
  have hgp : D.gp i j = log (D.t i / D.t j) := abs_of_pos hl
  have hsd : D.sd i j = D.t j * dist (D.x i) (D.x j) := by
    unfold sd
    rw [min_eq_right hlt.le]
  have hvT : D.sd i j ≤ D.T' := by
    rw [hsd]
    exact le_trans (mul_le_mul_of_nonneg_right hlt.le dist_nonneg) harr.2
  have hv1 : 1 ≤ D.sd i j := hD.one_le_A.trans (hD.sep i j harr.1)
  rw [near_eq ⟨hs, hvT⟩, min_eq_right hlt.le, hgp]
  set v := D.sd i j
  set s := log (D.t i / D.t j)
  have hvs : 0 ≤ v * s := mul_nonneg (by linarith) hl.le
  have he : 1 + v * s ≤ 2 * exp (v * s / 2) := by
    have := add_one_le_exp (v * s / 2)
    linarith
  have hexp : exp (-(v * s / 2)) * exp (v * s / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hfrac : exp (-(v * s / 2)) ≤ 4 * (v / ((1 + v) * (1 + v * s))) := by
    have h1 : exp (-(v * s / 2)) * (1 + v * s) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left he (exp_pos (-(v * s / 2))).le
      nlinarith
    rw [show 4 * (v / ((1 + v) * (1 + v * s))) = 4 * v / ((1 + v) * (1 + v * s)) by ring,
      le_div_iff₀ (by positivity)]
    have h2 : 0 < exp (-(v * s / 2)) := exp_pos _
    nlinarith
  have hP : 0 ≤ D.t j ^ D.r * exp (-(2 * v)) := mul_nonneg (rpow_nonneg htj.le _) (exp_pos _).le
  have e : D.t j ^ D.r * lsq v * (v / (1 + v * s)) =
      D.t j ^ D.r * exp (-(2 * v)) * (v / ((1 + v) * (1 + v * s))) := by
    unfold lsq
    field_simp
  rw [e]
  nlinarith

/-- **Downward crossings with large gap** (L1957–1958): for `t_i > e^{d/2} t_j`,
`t_j^r e^{-2v} e^{-vs/2}` is at most the averaged far term of `j` with witness `i`, provided
`e^{-Ad/4} (1 + T')(1 + T'/A) ≤ gλ/N₁`. -/
theorem down_le_far {i j : ι} (harr : D.Arr i j) (hfar' : exp (D.d / 2) * D.t j < D.t i)
    (hfar : exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤ D.lam / D.N₁) :
    D.t j ^ D.r * exp (-(2 * D.sd i j)) * exp (-(D.sd i j * log (D.t i / D.t j) / 2)) ≤
      D.lam / D.N₁ * (D.t j ^ D.r * (lsq (D.sd j i) / (1 + D.gp j i))) := by
  have hti := hD.t_pos i
  have htj := hD.t_pos j
  have hd := hD.d_pos
  have hlt : D.t j < D.t i := by
    have : D.t j ≤ exp (D.d / 2) * D.t j := by
      have := one_le_exp (by positivity : (0 : ℝ) ≤ D.d / 2)
      nlinarith
    linarith
  have hl : 0 < log (D.t i / D.t j) := log_pos ((one_lt_div htj).2 hlt)
  have hsbig : D.d / 2 < log (D.t i / D.t j) := by
    rw [lt_log_iff_exp_lt (div_pos hti htj), lt_div_iff₀ htj]
    exact hfar'
  have hgp : D.gp j i = log (D.t i / D.t j) := by
    rw [← gp_comm]
    exact abs_of_pos hl
  have hsd : D.sd i j = D.t j * dist (D.x i) (D.x j) := by
    unfold sd
    rw [min_eq_right hlt.le]
  have hvT : D.sd i j ≤ D.T' := by
    rw [hsd]
    exact le_trans (mul_le_mul_of_nonneg_right hlt.le dist_nonneg) harr.2
  have hvA : D.A ≤ D.sd i j := hD.sep i j harr.1
  have hsT : log (D.t i / D.t j) ≤ D.T' / D.A := by
    have := gp_le_of_lt hD harr hlt
    unfold gp at this
    rwa [abs_of_pos hl] at this
  rw [sd_comm j i, hgp]
  set v := D.sd i j
  set s := log (D.t i / D.t j)
  have hA := hD.A_pos
  have hv0 : 0 ≤ v := hA.le.trans hvA
  -- `e^{-vs/2} ≤ e^{-Ad/4}`
  have h1 : exp (-(v * s / 2)) ≤ exp (-(D.A * D.d / 4)) := by
    apply exp_le_exp.2
    have : D.A * (D.d / 2) ≤ v * s := mul_le_mul hvA hsbig.le (by positivity) hv0
    linarith
  have hT := hD.T'_pos
  have h2 : exp (-(v * s / 2)) * (1 + v) * (1 + s) ≤ D.lam / D.N₁ := by
    refine le_trans ?_ hfar
    have h3 : 0 ≤ exp (-(D.A * D.d / 4)) * (1 + D.T') := by positivity
    exact mul_le_mul (mul_le_mul h1 (by linarith) (by linarith) (exp_pos _).le) (by linarith)
      (by linarith) h3
  have hP : 0 ≤ D.t j ^ D.r * exp (-(2 * v)) := mul_nonneg (rpow_nonneg htj.le _) (exp_pos _).le
  have e : D.t j ^ D.r * (lsq v / (1 + s)) =
      D.t j ^ D.r * exp (-(2 * v)) / ((1 + v) * (1 + s)) := by
    unfold lsq
    field_simp
  rw [e, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc D.t j ^ D.r * exp (-(2 * v)) * exp (-(v * s / 2)) * ((1 + v) * (1 + s))
      = D.t j ^ D.r * exp (-(2 * v)) * (exp (-(v * s / 2)) * (1 + v) * (1 + s)) := by ring
    _ ≤ D.t j ^ D.r * exp (-(2 * v)) * (D.lam / D.N₁) := mul_le_mul_of_nonneg_left h2 hP
    _ = D.lam / D.N₁ * (D.t j ^ D.r * exp (-(2 * v))) := by ring

/-- **The coefficient of a non-fast crossing** (L1952–1958): `α_ij e^{A log₊(t_i/t_j)} ≤ 8 β_ij`
for a non-fast arrow `i → j`. -/
theorem α_mul_le_β {i j : ι} (harr : D.Arr i j) (hnf : D.t j ≤ exp (1 / D.T') * D.t i)
    (hfar : exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤ D.lam / D.N₁) :
    D.α i j * exp (D.A * max 0 (log (D.t i / D.t j))) ≤ 8 * D.β i j := by
  have hti := hD.t_pos i
  have htj := hD.t_pos j
  rcases le_or_gt (D.t i) (D.t j) with hle | hlt
  · have hl : log (D.t i / D.t j) ≤ 0 := log_nonpos (div_pos hti htj).le ((div_le_one htj).2 hle)
    rw [max_eq_left hl, mul_zero, exp_zero, mul_one]
    have h1 := α_le_near_up hD harr hle hnf
    have h2 := β_ge_near hD harr.1
    linarith
  · have hl : 0 < log (D.t i / D.t j) := log_pos ((one_lt_div htj).2 hlt)
    rw [max_eq_right hl.le]
    have hdown := α_down hD harr hlt
    by_cases hs : D.gp i j ≤ D.d / 2
    · have h1 := down_le_near hD harr hlt hs
      have h2 := β_ge_near hD harr.1
      linarith
    · push Not at hs
      have hfar' : exp (D.d / 2) * D.t j < D.t i := by
        have hgp : D.gp i j = log (D.t i / D.t j) := abs_of_pos hl
        rw [hgp] at hs
        have := (lt_log_iff_exp_lt (div_pos hti htj)).1 hs
        rwa [lt_div_iff₀ htj] at this
      have h1 := down_le_far hD harr hfar' hfar
      have h2 := β_ge_far hD harr hfar'
      have h3 := β_nonneg hD i j
      linarith

open Classical in
/-- **One crossing, all cases** (L1948–1960). -/
theorem coeff_le {i j : ι}
    (hfar : exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤ D.lam / D.N₁) :
    D.α i j * max (D.h i - D.h j) 0 ≤
      exp (1 - 9 * D.T') * (if D.Arr i j ∧ D.t j ≤ exp (1 / D.T') * D.t i then D.t i ^ D.r
        else 0) + 8 * D.θ * (D.β i j * min (D.h i) (D.h j)) := by
  classical
  have hθ := hD.θ_pos
  have hR : 0 ≤ 8 * D.θ * (D.β i j * min (D.h i) (D.h j)) :=
    mul_nonneg (by linarith) (mul_nonneg (β_nonneg hD i j) (le_min (h_nonneg i) (h_nonneg j)))
  have hR' : 0 ≤ exp (1 - 9 * D.T') * (if D.Arr i j ∧ D.t j ≤ exp (1 / D.T') * D.t i then
      D.t i ^ D.r else 0) := by
    apply mul_nonneg (exp_pos _).le
    split_ifs
    · exact rpow_nonneg (hD.t_pos i).le _
    · exact le_rfl
  by_cases harr : D.Arr i j
  · by_cases hf : exp (1 / D.T') * D.t i < D.t j
    · rw [max_eq_right (by linarith [h_le_of_fast hD harr hf]), mul_zero]
      linarith
    · have hnf : D.t j ≤ exp (1 / D.T') * D.t i := not_lt.1 hf
      rw [ite_eq_left ⟨harr, hnf⟩]
      by_cases hj0 : D.h j = 0
      · -- crossing into a site of height zero
        have hhi := h_le_of_h_eq_zero hD harr hj0
        have hlen := hD.len_le harr
        have h1 : exp (-(2 * (D.t i * dist (D.x i) (D.x j)))) ≤ 1 :=
          exp_le_one_iff.2 (by nlinarith [hD.t_pos i, dist_nonneg (x := D.x i) (y := D.x j)])
        have h2 : D.h i ≤ exp (1 - 9 * D.T') :=
          hhi.trans (exp_le_exp.2 (by linarith))
        have h3 : 0 ≤ D.t i ^ D.r := rpow_nonneg (hD.t_pos i).le _
        have hL : D.α i j * max (D.h i - D.h j) 0 ≤ exp (1 - 9 * D.T') * D.t i ^ D.r := by
          rw [hj0, sub_zero, max_eq_left (h_nonneg i), α_eq harr]
          calc D.t i ^ D.r * exp (-(2 * (D.t i * dist (D.x i) (D.x j)))) * D.h i
              ≤ D.t i ^ D.r * 1 * exp (1 - 9 * D.T') := by
                gcongr
                exact h_nonneg i
            _ = exp (1 - 9 * D.T') * D.t i ^ D.r := by ring
        exact hL.trans (le_add_of_nonneg_right hR)
      · have hj : 0 < D.h j := lt_of_le_of_ne (h_nonneg j) (Ne.symm hj0)
        have hc := h_cross hD harr hj
        rw [hD.exp_len hf, add_sub_cancel_left] at hc
        have hkey := α_mul_le_β hD harr hnf hfar
        have hmin : 0 ≤ min (D.h i) (D.h j) := le_min (h_nonneg i) (h_nonneg j)
        have hα := α_nonneg hD i j
        have hE : 0 ≤ exp (D.A * max 0 (log (D.t i / D.t j))) := (exp_pos _).le
        calc D.α i j * max (D.h i - D.h j) 0
            ≤ D.α i j * (D.θ * exp (D.A * max 0 (log (D.t i / D.t j))) *
                min (D.h i) (D.h j)) := mul_le_mul_of_nonneg_left hc hα
          _ = D.θ * (D.α i j * exp (D.A * max 0 (log (D.t i / D.t j)))) *
                min (D.h i) (D.h j) := by ring
          _ ≤ D.θ * (8 * D.β i j) * min (D.h i) (D.h j) := by gcongr
          _ = 8 * D.θ * (D.β i j * min (D.h i) (D.h j)) := by ring
          _ ≤ _ := le_add_of_nonneg_left (by
              apply mul_nonneg (exp_pos _).le
              exact rpow_nonneg (hD.t_pos i).le _)
  · have : D.α i j = 0 := by
      unfold α
      rw [ite_eq_right harr]
    rw [this, zero_mul]
    linarith

variable [Fintype ι]

open Classical in
/-- At most `N₀` non-fast exits per site. -/
theorem card_exits_le (i : ι) :
    ((univ.filter fun j => D.Arr i j ∧ D.t j ≤ exp (1 / D.T') * D.t i).card : ℝ) ≤ D.N₀ := by
  have hti := hD.t_pos i
  have hT := hD.T'_pos
  have hA := hD.A_pos
  have hE := exp_pos (1 / D.T')
  have h := card_le_of_separated (univ.filter fun j => D.Arr i j ∧ D.t j ≤ exp (1 / D.T') * D.t i)
    D.x (D.x i) (R := D.T' / D.t i) (ρ := D.A / (exp (1 / D.T') * D.t i)) (by positivity)
    (fun j hj => by
      obtain ⟨-, harr, -⟩ := mem_filter.1 hj
      rw [dist_comm, le_div_iff₀ hti, mul_comm]
      exact harr.2)
    (fun j hj j' hj' hjj' => by
      obtain ⟨-, -, hj2⟩ := mem_filter.1 hj
      have h1 := hD.sep j j' hjj'
      have h2 : min (D.t j) (D.t j') * dist (D.x j) (D.x j') ≤
          exp (1 / D.T') * D.t i * dist (D.x j) (D.x j') :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hj2) dist_nonneg
      rw [div_le_iff₀ (by positivity), mul_comm]
      linarith)
  refine h.trans (le_of_eq ?_)
  unfold N₀
  congr 2
  field_simp

open Classical in
/-- **The expected boundary** (L1948–1962), in terms of the averages:
`∑ α_ij (h_i - h_j)_+ ≤ 8θ ∑ β_ij min(h_i, h_j) + e^{1 - 9T'} N₀ m`. -/
theorem sum_coeff_le
    (hfar : exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤ D.lam / D.N₁) :
    ∑ i, ∑ j, D.α i j * max (D.h i - D.h j) 0 ≤
      8 * D.θ * ∑ i, ∑ j, D.β i j * min (D.h i) (D.h j) +
        exp (1 - 9 * D.T') * D.N₀ * ∑ i, D.t i ^ D.r := by
  classical
  have h1 : ∀ i, ∑ j, D.α i j * max (D.h i - D.h j) 0 ≤
      exp (1 - 9 * D.T') * D.N₀ * D.t i ^ D.r +
        8 * D.θ * ∑ j, D.β i j * min (D.h i) (D.h j) := by
    intro i
    calc ∑ j, D.α i j * max (D.h i - D.h j) 0
        ≤ ∑ j, (exp (1 - 9 * D.T') * (if D.Arr i j ∧ D.t j ≤ exp (1 / D.T') * D.t i then
            D.t i ^ D.r else 0) + 8 * D.θ * (D.β i j * min (D.h i) (D.h j))) :=
          sum_le_sum fun j _ => coeff_le hD hfar
      _ = exp (1 - 9 * D.T') * (((univ.filter fun j => D.Arr i j ∧
            D.t j ≤ exp (1 / D.T') * D.t i).card : ℝ) * D.t i ^ D.r) +
            8 * D.θ * ∑ j, D.β i j * min (D.h i) (D.h j) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ exp (1 - 9 * D.T') * (D.N₀ * D.t i ^ D.r) +
            8 * D.θ * ∑ j, D.β i j * min (D.h i) (D.h j) := by
          gcongr
          · exact rpow_nonneg (hD.t_pos i).le _
          · exact card_exits_le hD i
      _ = exp (1 - 9 * D.T') * D.N₀ * D.t i ^ D.r +
            8 * D.θ * ∑ j, D.β i j * min (D.h i) (D.h j) := by ring
  calc ∑ i, ∑ j, D.α i j * max (D.h i - D.h j) 0
      ≤ ∑ i, (exp (1 - 9 * D.T') * D.N₀ * D.t i ^ D.r +
          8 * D.θ * ∑ j, D.β i j * min (D.h i) (D.h j)) := sum_le_sum fun i _ => h1 i
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring

omit [Fintype ι] in
open Classical in
/-- At most `N₁` faster far witnesses `i → j` with `t_i > e^{d/2} t_j` per site `j`. -/
theorem card_far_le (F : Finset ι) (j : ι) :
    ((F.filter fun i => D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i).card : ℝ) ≤ D.N₁ := by
  have htj := hD.t_pos j
  have hT := hD.T'_pos
  have hA := hD.A_pos
  have hd := hD.d_pos
  have hge : ∀ i ∈ F.filter (fun i => D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i),
      D.t j ≤ D.t i := by
    intro i hi
    obtain ⟨-, -, h2⟩ := mem_filter.1 hi
    have := one_le_exp (by positivity : (0 : ℝ) ≤ D.d / 2)
    nlinarith
  have h := card_le_of_separated (F.filter fun i => D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i)
    D.x (D.x j) (R := D.T' / D.t j) (ρ := D.A ^ 2 / (D.T' * D.t j)) (by positivity)
    (fun i hi => by
      obtain ⟨-, harr, -⟩ := mem_filter.1 hi
      rw [le_div_iff₀ htj, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right (hge i hi) dist_nonneg) harr.2)
    (fun i hi i' hi' hii' => by
      obtain ⟨-, harr, -⟩ := mem_filter.1 hi
      have h1 := hD.sep i i' hii'
      have h2 : min (D.t i) (D.t i') * dist (D.x i) (D.x i') ≤
          D.t i * dist (D.x i) (D.x i') :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
      have h3 := hD.le_of_arr harr
      rw [div_le_iff₀ (by positivity)]
      have h4 : D.A * D.A ≤ D.A * (D.t i * dist (D.x i) (D.x i')) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hA.le
      have h5 : D.A * (D.t i * dist (D.x i) (D.x i')) ≤ D.T' * D.t j * dist (D.x i) (D.x i') := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 dist_nonneg
      nlinarith)
  refine h.trans (le_of_eq ?_)
  unfold N₁
  congr 2
  field_simp

omit [Fintype ι] hD in
/-- A faster far witness `i ∈ F` of `j` bounds the far term of `j` from below. -/
theorem le_far {F : Finset ι} {i j : ι} (hi : i ∈ F) (harr : D.Arr i j)
    (hfar : exp (D.d / 2) * D.t j < D.t i) : lsq (D.sd j i) / (1 + D.gp j i) ≤ D.far F j := by
  classical
  unfold far
  have hsd : D.sd j i ≤ D.T' := by
    unfold sd
    rw [dist_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg) harr.2
  have hmem : i ∈ F.filter (fun k => exp (D.d / 2) * D.t j < D.t k ∧ D.sd j k ≤ D.T') :=
    mem_filter.2 ⟨hi, hfar, hsd⟩
  calc lsq (D.sd j i) / (1 + D.gp j i) ≤ ((lsq (D.sd j i) / (1 + D.gp j i)).toNNReal : ℝ) :=
        Real.le_coe_toNNReal _
    _ ≤ _ := NNReal.coe_le_coe.2
        (Finset.le_sup (f := fun k => (lsq (D.sd j k) / (1 + D.gp j k)).toNNReal) hmem)

omit [Fintype ι] in
/-- The joint form of `β` is dominated by the nominal gain. -/
theorem jointForm_le_gnom (F : Finset ι) : jointForm D.β F ≤ D.gnom F := by
  classical
  unfold jointForm gnom
  have hsplit : ∀ i j, D.β i j = (if i ≠ j then D.near i j / 2 else 0) +
      (if D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i then
        D.lam / D.N₁ * (D.t j ^ D.r * (lsq (D.sd j i) / (1 + D.gp j i))) else 0) := fun _ _ => rfl
  simp_rw [hsplit, sum_add_distrib]
  gcongr ?_ + ?_
  · -- the near parts agree
    apply le_of_eq
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, filter_ne, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · -- the far part: an average over at most `N₁` witnesses
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter]
    set S := F.filter fun i => D.Arr i j ∧ exp (D.d / 2) * D.t j < D.t i
    have htr : 0 ≤ D.t j ^ D.r := rpow_nonneg (hD.t_pos j).le _
    have hκ : 0 ≤ D.lam / D.N₁ := div_nonneg hD.lam_pos.le (N₁_pos (D := D)).le
    have hfar0 := far_nonneg (D := D) F j
    calc ∑ i ∈ S, D.lam / D.N₁ * (D.t j ^ D.r * (lsq (D.sd j i) / (1 + D.gp j i)))
        ≤ ∑ i ∈ S, D.lam / D.N₁ * (D.t j ^ D.r * D.far F j) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hiF, harr, hfar⟩ := mem_filter.1 hi
          have := le_far hiF harr hfar
          gcongr
      _ = (S.card : ℝ) * (D.lam / D.N₁ * (D.t j ^ D.r * D.far F j)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ D.N₁ * (D.lam / D.N₁ * (D.t j ^ D.r * D.far F j)) := by
          gcongr
          exact card_far_le hD F j
      _ = D.lam * (D.t j ^ D.r * D.far F j) := by
          have := N₁_pos (D := D)
          field_simp

end Hyp

end Data

end LTSmallExp.Selection.CutAux
