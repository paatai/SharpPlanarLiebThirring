import LTSmallExp.Selection.Packing
import LTSmallExp.Selection.Cut.Generic
import LTSmallExp.Selection.Cut.Scales

/-!
# Selection by a directed cut

Paper, Section 11, "Selection by a directed cut", L1918–1972; the statement `(cut)` is
L1918–1931.

A nonempty finite list of sites `x_i ∈ ℝ²` with nominal momenta `t_i > 0` is given, with slower
separation `min(t_i, t_j) |x_i - x_j| ≥ a₀ J` (`i ≠ j`) and an excluded set of weight at most
`e^{-b₀ J} m`, `m = ∑ t_i^r`. Arrows `i → j` join `i ≠ j` with `t_i |x_i - x_j| ≤ T' = 5T`.
`(cut)` produces a nonempty selection `F` avoiding the exclusions, closed under the fast arrows
(`i ∈ F`, `i → j`, `t_j > e^{1/T'} t_i` imply `j ∈ F`), whose boundary cost
`𝔅(F) = ∑_{i ∈ F, j ∉ F, i → j} t_i^r e^{-2 t_i |x_i - x_j|}` is at most `C (T/J²) G_nom(F)`.

The nominal gain `G_nom(F)` is the formula of `G_*` (L1182–1186) on `F` with the nominal
momenta, threshold `d/2` in place of `d`, and pairs restricted to `v ≤ T'` (L1930–1931):
with `v_ij = min(t_i, t_j) |x_i - x_j|`, `s_ij = |log(t_i/t_j)|`, `L(v)² = e^{-2v}/(1+v)`,

  `G_nom(F) = ∑_{i<j ∈ F, s_ij ≤ d/2, v_ij ≤ T'} min(t_i,t_j)^r L(v_ij)² v_ij/(1 + v_ij s_ij)`
  `         + g λ ∑_{i ∈ F} t_i^r max_{j ∈ F, t_j > e^{d/2} t_i, v_ij ≤ T'} L(v_ij)²/(1 + s_ij)`

(zero for an empty maximum). In the near sum the factor `min(v, 1/s)` of the paper is replaced
by the smaller `v/(1 + v s)` (`v/(1+vs) ≤ min(v, 1/s) ≤ 2v/(1+vs)`), which only strengthens
`(cut)` and avoids the convention `1/0 = ∞`.

Scales (L156–163, with `T = T₀`, `d = d₀'` as restored in Section 6, L985): `r = 2g`,
`J = g^{-1/20}`, `T = g^{-29/500}`, `T' = 5T`, `d = g^{3/100}`, `λ = g^M`.

## Proof (L1932–1972)

If some allowed vertex has no exit, take it alone. Otherwise put `θ = C₀ T'/J²`, give length
zero to the fast arrows (`t_j > e^{1/T'} t_i`) and length `ℓ_ij = log(1 + θ e^{a₀ J log₊(t_i/t_j)})`
to the other arrows; let `q_i` be the shortest length of a path from `i` to an exclusion, capped
at `10T'`, and `h_i = 𝟙_{q_i > 0} e^{q_i - 10T'}`. The selections `F_u = {i : h_i > u}`,
`0 ≤ u < 1`, are closed (`q_i ≤ ℓ_ij + q_j`), avoid the exclusions and keep weight `≥ m/2`
(paths of length `≤ 10T'` have at most `20T'/θ` positive steps and total log decrease at most
`D = 20T'/(a₀ J θ)`; dyadic packing). A crossing `i ∈ F_u`, `j ∉ F_u` has probability at most
`(e^{ℓ_ij} - 1) min(h_i, h_j)`, and `min(h_i, h_j)` is the probability that both are selected;
upward crossings are paid by the near gain, downward ones by the near gain (`s ≤ d/2`) or by the
far gain of `j` (`s > d/2`, with the factor `e^{-a₀ J d/4}`), crossings into exclusions have
`h_i ≤ e^{-9T'+1}`. Hence `E 𝔅(F_u) ≤ C θ E G_nom(F_u) + e^{-8T'} m`, and `𝔅(F_u) + G_nom(F_u)
≥ e^{-3T'} m` for every `u` (follow fast arrows to terminal vertices, each of which has a
positive-length exit). The uniform `u` is replaced by the average over the finitely many
selections `F_u`.
-/

open Finset Real

noncomputable section

namespace LTSmallExp

namespace Selection

/-- `J = g^{-.050}` (L156). -/
def scaleJ (g : ℝ) : ℝ := g ^ (-(1 / 20 : ℝ))

/-- `T = T₀ = g^{-.058}` (L158, L985). -/
def scaleT (g : ℝ) : ℝ := g ^ (-(29 / 500 : ℝ))

/-- `T' = 5T` (L1923). -/
def scaleT' (g : ℝ) : ℝ := 5 * scaleT g

/-- `d = d₀' = g^{.030}` (L158, L985). -/
def scaleD (g : ℝ) : ℝ := g ^ (3 / 100 : ℝ)

/-- `L(v)² = e^{-2v}/(1 + v)`, where `L(v) = e^{-v}/√(1 + v)` (L1180). -/
def Lsq (v : ℝ) : ℝ := exp (-(2 * v)) / (1 + v)

variable {ι : Type*}

/-- The slower distance `v_ij = min(t_i, t_j) |x_i - x_j|` (L1179). -/
def slowDist (x : ι → Plane) (t : ι → ℝ) (i j : ι) : ℝ :=
  min (t i) (t j) * dist (x i) (x j)

/-- The gap `s_ij = |log(t_i/t_j)|` (L1179). -/
def gap (t : ι → ℝ) (i j : ι) : ℝ :=
  |log (t i / t j)|

/-- The arrow `i → j`: `i ≠ j` and `t_i |x_i - x_j| ≤ T'` (L1922–1923). -/
def Arrow (g : ℝ) (x : ι → Plane) (t : ι → ℝ) (i j : ι) : Prop :=
  i ≠ j ∧ t i * dist (x i) (x j) ≤ scaleT' g

open Classical in
/-- The boundary cost `𝔅(F) = ∑_{i ∈ F, j ∉ F, i → j} t_i^r e^{-2 t_i |x_i - x_j|}` (L1928). -/
def boundary [Fintype ι] (g : ℝ) (x : ι → Plane) (t : ι → ℝ) (F : Finset ι) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ univ \ F,
    if Arrow g x t i j then t i ^ (2 * g) * exp (-(2 * (t i * dist (x i) (x j)))) else 0

open Classical in
/-- The near term of a pair in `G_nom`: `min(t_i,t_j)^r L(v)² v/(1 + v s)` when `s ≤ d/2` and
`v ≤ T'`, zero otherwise. -/
def nearTerm (g : ℝ) (x : ι → Plane) (t : ι → ℝ) (i j : ι) : ℝ :=
  if gap t i j ≤ scaleD g / 2 ∧ slowDist x t i j ≤ scaleT' g then
    min (t i) (t j) ^ (2 * g) * Lsq (slowDist x t i j) *
      (slowDist x t i j / (1 + slowDist x t i j * gap t i j))
  else 0

open Classical in
/-- The far witness of `i` in `F`: `max_{j ∈ F, t_j > e^{d/2} t_i, v_ij ≤ T'} L(v_ij)²/(1 + s_ij)`,
zero for an empty maximum. -/
def farMax (g : ℝ) (x : ι → Plane) (t : ι → ℝ) (F : Finset ι) (i : ι) : ℝ :=
  (((F.filter fun j => exp (scaleD g / 2) * t i < t j ∧ slowDist x t i j ≤ scaleT' g).sup
    fun j => (Lsq (slowDist x t i j) / (1 + gap t i j)).toNNReal : NNReal) : ℝ)

open Classical in
/-- The nominal gain `G_nom(F)` (L1930–1931): the near sum over unordered pairs of `F` plus
`g λ ∑_{i ∈ F} t_i^r` times the far witness, `λ = g^M`. -/
def Gnom (g M : ℝ) (x : ι → Plane) (t : ι → ℝ) (F : Finset ι) : ℝ :=
  (1 / 2) * ∑ i ∈ F, ∑ j ∈ F.erase i, nearTerm g x t i j +
    g * g ^ M * ∑ i ∈ F, t i ^ (2 * g) * farMax g x t F i

/-- **`(cut)`** (L1918–1931). For fixed `a₀, b₀ > 0` and `M ≥ 0` there are `C` and `g₀ > 0` such
that for `0 < g < g₀`, every nonempty finite list of sites with slower separation `≥ a₀ J` and
every excluded set `E` of weight `≤ e^{-b₀ J} m` admit a nonempty selection `F` disjoint from `E`,
closed under the fast arrows, with `𝔅(F) ≤ C (T/J²) G_nom(F)`. The constants do not depend on the
list or on its size. -/
theorem cut {a₀ b₀ M : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
      ∀ (ι : Type) [Fintype ι] (x : ι → Plane) (t : ι → ℝ) (E : Finset ι),
        Nonempty ι → (∀ i, 0 < t i) →
        (∀ i j, i ≠ j → a₀ * scaleJ g ≤ slowDist x t i j) →
        ∑ i ∈ E, t i ^ (2 * g) ≤ exp (-(b₀ * scaleJ g)) * ∑ i, t i ^ (2 * g) →
        ∃ F : Finset ι, F.Nonempty ∧ Disjoint F E ∧
          (∀ i ∈ F, ∀ j, Arrow g x t i j → exp (1 / scaleT' g) * t i < t j → j ∈ F) ∧
          boundary g x t F ≤ C * (scaleT g / scaleJ g ^ 2) * Gnom g M x t F := by
  set C₀ : ℝ := 120 / (a₀ * b₀) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨50 * C₀, by positivity, ?_⟩
  obtain ⟨g₀, hg₀, hfacts⟩ : ∃ g₀ : ℝ, 0 < g₀ ∧
      ∀ g ∈ Set.Ioo (0 : ℝ) g₀, CutAux.Facts a₀ b₀ C₀ M g :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (CutAux.eventually_facts ha₀ hb₀ hC₀0 hM)
  refine ⟨g₀, hg₀, fun g hg hgg₀ ι _ x t E hne ht hsep hE => ?_⟩
  have hf := hfacts g ⟨hg, hgg₀⟩
  have := hne
  have hJ : 0 < scaleJ g := rpow_pos_of_pos hg _
  have hT' : 0 < scaleT' g := mul_pos (by norm_num) (rpow_pos_of_pos hg _)
  let D : CutAux.Data ι :=
    ⟨x, t, E, scaleT' g, a₀ * scaleJ g, C₀ * scaleT' g / scaleJ g ^ 2, scaleD g, 2 * g,
      g * g ^ M⟩
  have hD : D.Hyp :=
    { t_pos := ht
      sep := hsep
      one_le_A := hf.one_le_A
      A_le := hf.A_le
      θ_pos := by
        show 0 < C₀ * scaleT' g / scaleJ g ^ 2
        positivity
      θ_le := hf.θ_le
      r_pos := by
        show 0 < 2 * g
        positivity
      r_le := hf.two_le
      two_r_le := hf.two_r_le
      d_pos := rpow_pos_of_pos hg _
      d_le := hf.d_le
      inv_le := hf.inv_le
      lam_pos := by
        show 0 < g * g ^ M
        positivity }
  have hfar := CutAux.Data.hfar_of_poly hD hf.one_le_W hf.T_le_W hf.lam_W hf.far
  have hsmall :=
    CutAux.Data.hsmall_of_poly hD hf.one_le_W hf.T_le_W hf.θ_W hf.r_W hf.lam_W hf.small
  have hm : 0 ≤ ∑ i, t i ^ (2 * g) := sum_nonneg fun i _ => (rpow_pos_of_pos (ht i) _).le
  have h6 : 2 * 253 ^ 2 * (g ^ (-(M + 2))) ^ 9 * exp (30 * D.T' / (D.θ * D.A)) *
      ∑ l ∈ D.E, D.t l ^ D.r ≤ ∑ i, D.t i ^ D.r := by
    have e1 : 30 * D.T' / (D.θ * D.A) = b₀ * scaleJ g / 4 := by
      show 30 * scaleT' g / (C₀ * scaleT' g / scaleJ g ^ 2 * (a₀ * scaleJ g)) = _
      rw [hC₀]
      field_simp
      ring
    have e2 : exp (b₀ * scaleJ g / 4) * exp (-(b₀ * scaleJ g)) =
        exp (-(3 * b₀ / 4 * scaleJ g)) := by
      rw [← exp_add]
      ring_nf
    have hW : 0 ≤ 2 * 253 ^ 2 * (g ^ (-(M + 2))) ^ 9 * exp (b₀ * scaleJ g / 4) := by positivity
    rw [e1]
    calc 2 * 253 ^ 2 * (g ^ (-(M + 2))) ^ 9 * exp (b₀ * scaleJ g / 4) * ∑ l ∈ E, t l ^ (2 * g)
        ≤ 2 * 253 ^ 2 * (g ^ (-(M + 2))) ^ 9 * exp (b₀ * scaleJ g / 4) *
            (exp (-(b₀ * scaleJ g)) * ∑ i, t i ^ (2 * g)) :=
          mul_le_mul_of_nonneg_left hE hW
      _ = 2 * 253 ^ 2 * (g ^ (-(M + 2))) ^ 9 * exp (-(3 * b₀ / 4 * scaleJ g)) *
            ∑ i, t i ^ (2 * g) := by
          rw [← e2]
          ring
      _ ≤ 1 * ∑ i, t i ^ (2 * g) := mul_le_mul_of_nonneg_right hf.E hm
      _ = ∑ i, t i ^ (2 * g) := one_mul _
  have hEc := CutAux.Data.hE_of_poly hD hf.one_le_W hf.T_le_W hf.θ_W hf.r_W h6
  obtain ⟨F, hFne, hFE, hFcl, hFb⟩ := CutAux.Data.exists_cut hD hfar hEc hsmall
  refine ⟨F, hFne, hFE, hFcl, ?_⟩
  have e3 : boundary g x t F = D.bdry F := rfl
  have e4 : Gnom g M x t F = D.gnom F := rfl
  have e5 : 50 * C₀ * (scaleT g / scaleJ g ^ 2) = 10 * D.θ := by
    show _ = 10 * (C₀ * scaleT' g / scaleJ g ^ 2)
    unfold scaleT'
    ring
  rw [e3, e4, e5]
  exact hFb

end Selection

end LTSmallExp
