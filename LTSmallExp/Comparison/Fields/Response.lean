import LTSmallExp.Comparison.Fields.OneSite
import LTSmallExp.Comparison.Fields.Response.Dual
import LTSmallExp.Comparison.Fields.Response.Comparable
import LTSmallExp.Comparison.Elementary
import LTSmallExp.Comparison.TraceExp.SummationPole
import LTFixedRank.Spectral.FreeResolvent
import LTFixedRank.Shallow.Budget.Scale

/-!
# The response of the fast sites (paper, Section 8, lines 1354–1373)

For a finite set `S` of fast sites with cores `C_j` the weight is `q = g Σ_{j ∈ S} μ_j⁰`,
`μ_j⁰ = C_j/∫C_j` (`fastWeight`), and the response energy of a field `u` at momentum `k` is

  `E_{k,q}(u) = inf_{v ∈ H¹} (‖∇v‖² + k²‖v‖² + ∫ q (u − v)²)`            (`respEnergy`)

(line 1357). The infimum is attained at `v = G_{k,q}(qu)`, `G_{k,q} = (−Δ + k² + q)⁻¹` (line 1358,
`respMin`). For `s ∈ H⁻¹` the solution `G_{k,q} s ∈ H¹` of the weak equation with the form
`respForm k q = ⟪∇·, ∇·⟫ + k²⟪·, ·⟫ + ∫ q · ·` is `formSolve (respForm k q) s` (Lax–Milgram), and
`G_k s = formSolve (innerU k) s`.

* (E1) `respMin_spec`: the Euler–Lagrange equation of the minimizer and
  `E_{k,q}(u) = ⟨qu, u⟩ − ⟨qu, G_{k,q}qu⟩` (lines 1357–1358); `respEnergy_formSolve`:
  `E_{k,q}(G_k s) = ⟨s, G_k s⟩ − ⟨s, G_{k,q}s⟩` (line 1556).
* Elementary bounds: `respEnergy_nonneg`, `respEnergy_le` (competitors), `respEnergy_le_integral`,
  monotonicity in the weight (`respEnergy_mono_weight`, used for `E_{1,q}(u) ≤ E_1(u)`, line 1378)
  and in the momentum (`respEnergy_mono_mom`, `respEnergy_le_mul_mom`).

## The energies `e_{iℓ}` and `e_i` (lines 1360–1363)
For a configuration and a band `κ`, in physical units, `e_{iℓ} = Config.respBand g κ u` is the
response energy at momentum `κ` of the field `u = u_i^*` against the cores of all fast sites of the
band, and `e_i = Config.respSelf g i u` is the response energy at momentum `p_i` against the cores
with `p_j > e^{4d} p_i`, for the same physical pole field (line 1363). The response energy is
invariant under dilations (with `q` transformed as a density), so `e_{iℓ}` is the band-unit quantity
`E_1(u_i^*)` of the paper. Of the pole field only the bounds of (F1) and (F3) are used; they are
collected, in dilation invariant form, in `PoleFieldBounds`, and
`SiteVector.poleField_bounds` provides them for the pole field of a site vector.

## (gain) (lines 1364–1373)
* `gain_core`: for `i` active in the band `κ`,
  `A⁻¹(e_i + g Σ L(v_ij)²) ≤ e_{iℓ} ≤ A(e_i + g Σ L(v_ij)²)`, the sum over the fast sites `j` of
  the band with `s_ij ≤ 4d` (`gainSum`), with `A` depending only on the constants of the pole field
  bounds and of the core bounds.
* `gain_witness_core`: `e_i ≥ c L(v_ij)²/(g⁻¹ + s_ij)` for `p_j > e^{4d} p_i`.
These are stated for abstract site data with the core bounds `CoreBounds` (they also cover the
compact case, `p_i = t_i`), and for configurations (`Config.gain`, `Config.gain_witness`);
`coreBounds_of_template` derives the core bounds from the template bounds.

Proof plan (blueprint `docs/blueprint/comparison.md`, §4.5).
* (E1): Lax–Milgram for `respForm k q` (coercive for `q ≥ 0`); the minimizer `v` satisfies
  `respForm(v, w) = ∫ q u w`, whence `E = ‖v‖_k² + ∫ q(u − v)² = ∫ q u² − ∫ q u v`. For `u = G_k s`
  the minimizer is `G_k s − G_{k,q} s` and `u − v = G_{k,q} s`.
* (gain), first part. The fast set of the band is the disjoint union of the fast set of `e_i` and
  the comparable sites `e^{2d}κ < p_j ≤ e^{4d}p_i`, and `e^{−2d} ≤ κ/p_i ≤ e^{2d}`, so the momenta
  differ by a factor `e^{±2d}`. Comparable sites are separated by `≥ 2/κ`; on the disjoint disks
  `B(x_j, 1/κ)`, cutoffs and the form bound `∫ Y f² ≤ ‖Y‖_p L₁^{1/p} ‖f‖²_{H¹}` (Hölder and the
  Sobolev bound, `LTFixedRank.ExteriorBound.formV_le_lpNorm`, at unit momentum after dilation)
  with the native `L^p` bound of `μ_j⁰` give `g Σ_j ∫ v² dμ_j⁰ ≤ C ‖v‖_κ²` with an absolute `C`
  (here `g L₁^{1/p} = O(1)`; on test functions, then on `H¹` by Fatou). On the supports of the
  comparable cores
  `u ≍ L(v_ij)`, by the pole field bounds (the cores have radius `≤ 1/(100 p_j)` and the centers are
  at distance `≥ S₀/p_j`). The triangle inequality in `L²(q)` gives both bounds.
* (gain), second part. `E ≥ inf_v (‖v‖² + g (A_j(u − v))²) ≥ g (A_j u)²/(1 + g N)` with
  `A_j w = ∫ w dμ_j⁰` (Jensen) and `N = ‖A_j‖²_{H⁻¹} = ⟨μ_j⁰, G_{p_i} μ_j⁰⟩`
  (`exists_H1_freeKernel_conv_sqrt`); `K₀(t) ≤ log(2/t) + C` for `t ≤ 2` and the `L^Q` norm of
  `log₊(1/|·|)` against the native `L^p` bound give `N ≤ C(g⁻¹ + s_ij)` (line 1373), and
  `A_j u ≥ c L(v_ij)` by the lower pole field bound.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1 rescale H1 toL2 grad innerU formV FormBounded)
open LTFixedRank.Exps (p r Q)

/-! ### The response energy and the resolvents of the fast weight -/

/-- The response energy `E_{k,q}(u) = inf_{v ∈ H¹} (‖∇v‖² + k²‖v‖² + ∫ q (u − v)²)` (paper, line
1357). For `q ≥ 0` the family is bounded below by `0`; when moreover `q` is form bounded and
`∫ q u² < ∞` all the integrals converge, so this is the honest infimum. -/
def respEnergy (k : ℝ) (q u : Plane → ℝ) : ℝ :=
  ⨅ v : H1, (innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2)

open Classical in
/-- The solution `v ∈ H¹` of `B(v, w) = s(w)` for all `w ∈ H¹`, for a coercive bounded bilinear
form `B` and `s ∈ H⁻¹` (Lax–Milgram); `0` if `B` is not coercive. -/
def formSolve (B : H1 →L[ℝ] H1 →L[ℝ] ℝ) (s : H1 →L[ℝ] ℝ) : H1 :=
  if h : IsCoercive B then
    h.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H1).symm s)
  else 0

/-- The form `⟪∇v, ∇w⟫ + k²⟪v, w⟫ + ∫ q v w` of `−Δ + k² + q` on `H¹` (paper, line 1358). -/
def respForm (k : ℝ) (q : Plane → ℝ) : H1 →L[ℝ] H1 →L[ℝ] ℝ := innerU k + formV q

open Classical in
/-- The minimizer `v = G_{k,q}(qu)` of the response energy (paper, line 1358): the solution of
`⟪∇v, ∇w⟫ + k²⟪v, w⟫ + ∫ q v w = ∫ q u w` for all `w ∈ H¹`; `0` if `w ↦ ∫ q u w` is not a bounded
functional on `H¹`. -/
def respMin (k : ℝ) (q u : Plane → ℝ) : H1 :=
  if h : ∃ s : H1 →L[ℝ] ℝ, ∀ w : H1, s w = ∫ y, q y * u y * toL2 w y then
    formSolve (respForm k q) h.choose
  else 0

/-- Lax–Milgram: `formSolve B s` solves `B(v, w) = s(w)` for coercive `B`. -/
theorem formSolve_spec {B : H1 →L[ℝ] H1 →L[ℝ] ℝ} (hB : IsCoercive B) (s : H1 →L[ℝ] ℝ)
    (w : H1) : B (formSolve B s) w = s w := by
  simp only [formSolve, hB, ↓reduceDIte]
  rw [← IsCoercive.continuousLinearEquivOfBilin_apply hB]
  simp [InnerProductSpace.toDual_symm_apply]

/-- The competitors have nonnegative energy for `q ≥ 0`. -/
theorem respTerm_nonneg {k : ℝ} {q : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) (v : H1) :
    0 ≤ innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2 := by
  rw [LTFixedRank.innerU_self]
  exact add_nonneg (by positivity)
    (integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _))

theorem bddBelow_respTerm {k : ℝ} {q : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) :
    BddBelow (Set.range fun v : H1 => innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact respTerm_nonneg hq0 u v⟩

/-- The response energy of a nonnegative weight is nonnegative. -/
theorem respEnergy_nonneg {k : ℝ} {q : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) :
    0 ≤ respEnergy k q u :=
  le_ciInf fun v => respTerm_nonneg hq0 u v

/-- Every `v ∈ H¹` is a competitor for the response energy (paper, line 1357). -/
theorem respEnergy_le {k : ℝ} {q : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) (v : H1) :
    respEnergy k q u ≤ innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2 :=
  ciInf_le (bddBelow_respTerm hq0 u) v

/-- The competitor `v = 0`: `E_{k,q}(u) ≤ ∫ q u²`. -/
theorem respEnergy_le_integral {k : ℝ} {q : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) :
    respEnergy k q u ≤ ∫ y, q y * u y ^ 2 := by
  refine (respEnergy_le hq0 u 0).trans (le_of_eq ?_)
  simp only [map_zero, zero_add]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with y hy
  rw [hy, Pi.zero_apply, sub_zero]

/-- Monotonicity in the weight: `E_{k,q}(u) ≤ E_{k,q'}(u)` for `0 ≤ q ≤ q'` (paper, line 1378:
`E_{1,q}(u) ≤ E_1(u)` for a subset of the fast sites). -/
theorem respEnergy_mono_weight {k : ℝ} {q q' u : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y)
    (hqq' : ∀ y, q y ≤ q' y) (hq'm : Measurable q') (hq' : FormBounded q')
    (hum : AEStronglyMeasurable u volume) (hq'u : Integrable fun y => q' y * u y ^ 2) :
    respEnergy k q u ≤ respEnergy k q' u := by
  have hq'0 : ∀ y, 0 ≤ q' y := fun y => (hq0 y).trans (hqq' y)
  refine ciInf_mono (bddBelow_respTerm hq0 u) fun v => add_le_add le_rfl ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hq0 y) (sq_nonneg _))
    ?_ (Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hqq' y) (sq_nonneg _))
  refine Integrable.mono' ((hq'u.const_mul 2).add ((hq'.1 v v).const_mul 2))
    (hq'm.aestronglyMeasurable.mul ((hum.sub (Lp.aestronglyMeasurable _)).pow 2))
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq'0 y) (sq_nonneg _)), Pi.add_apply]
  nlinarith [mul_nonneg (hq'0 y) (sq_nonneg (u y + toL2 v y))]

/-- Monotonicity in the momentum: `E_{k,q} ≤ E_{k',q}` for `0 ≤ k ≤ k'`. -/
theorem respEnergy_mono_mom {k k' : ℝ} (hk : 0 ≤ k) (hkk' : k ≤ k') {q : Plane → ℝ}
    (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) :
    respEnergy k q u ≤ respEnergy k' q u := by
  refine ciInf_mono (bddBelow_respTerm hq0 u) fun v => add_le_add ?_ le_rfl
  rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self]
  have := pow_le_pow_left₀ hk hkk' 2
  gcongr

/-- Bounded changes of the momentum give equivalent energies (paper, line 1371):
`E_{k',q} ≤ (k'/k)² E_{k,q}` for `0 < k ≤ k'`. -/
theorem respEnergy_le_mul_mom {k k' : ℝ} (hk : 0 < k) (hkk' : k ≤ k') {q : Plane → ℝ}
    (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) :
    respEnergy k' q u ≤ (k' / k) ^ 2 * respEnergy k q u := by
  have ha : 1 ≤ (k' / k) ^ 2 := one_le_pow₀ ((one_le_div hk).2 hkk')
  have hk2 : k' ^ 2 = (k' / k) ^ 2 * k ^ 2 := by field_simp
  unfold respEnergy
  rw [Real.mul_iInf_of_nonneg (by positivity)]
  refine ciInf_mono (bddBelow_respTerm hq0 u) fun v => ?_
  rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self, hk2]
  have h0 : 0 ≤ ∫ y, q y * (u y - toL2 v y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _)
  have h1 := sq_nonneg ‖grad v‖
  have h2 := mul_nonneg (sq_nonneg k) (sq_nonneg ‖toL2 v‖)
  nlinarith

/-! ### (E1) -/

section E1

variable {k : ℝ} {q u : Plane → ℝ}

theorem formV_self_nonneg_of_nonneg (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q) (v : H1) :
    0 ≤ formV q v v := by
  rw [LTFixedRank.formV_apply hq]
  exact integral_nonneg fun y => by rw [mul_assoc]; exact mul_nonneg (hq0 y) (mul_self_nonneg _)

theorem respForm_apply (k : ℝ) (q : Plane → ℝ) (v w : H1) :
    respForm k q v w = innerU k v w + formV q v w := by
  simp only [respForm, add_apply]

theorem respForm_comm (k : ℝ) (q : Plane → ℝ) (v w : H1) : respForm k q v w = respForm k q w v := by
  rw [respForm_apply, respForm_apply, LTFixedRank.innerU_comm, LTFixedRank.formV_comm]

theorem respForm_self_nonneg (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q) (v : H1) :
    0 ≤ respForm k q v v := by
  rw [respForm_apply, LTFixedRank.innerU_self]
  have := formV_self_nonneg_of_nonneg hq0 hq v
  positivity

/-- `−Δ + k² + q` is coercive on `H¹` for `k > 0` and `q ≥ 0`. -/
theorem isCoercive_respForm (hk : 0 < k) (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q) :
    IsCoercive (respForm k q) := by
  refine ⟨min 1 (k ^ 2), lt_min one_pos (by positivity), fun v => ?_⟩
  have h1 := LTFixedRank.innerU_self_ge k v
  have h2 := formV_self_nonneg_of_nonneg hq0 hq v
  rw [respForm_apply]
  nlinarith

theorem integrable_weight_mul (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q)
    (hum : AEStronglyMeasurable u volume) (hqu : Integrable fun y => q y * u y ^ 2) (w : H1) :
    Integrable fun y => q y * u y * toL2 w y := by
  refine (hqu.add (hq.1 w w)).mono' ((hqm.aestronglyMeasurable.mul hum).mul
    (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  have h1 := mul_nonneg (hq0 y) (sq_nonneg (u y + toL2 w y))
  have h2 := mul_nonneg (hq0 y) (sq_nonneg (u y - toL2 w y))
  constructor <;> nlinarith

theorem abs_weight_mul_le {f : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y) {t : ℝ} (ht : 0 < t) (y : Plane) :
    |q y * u y * f y| ≤ t / 2 * (q y * u y ^ 2) + 1 / (2 * t) * (q y * f y * f y) := by
  have h1 := div_nonneg (mul_nonneg (hq0 y) (sq_nonneg (t * u y + f y)))
    (show (0 : ℝ) ≤ 2 * t by positivity)
  have h2 := div_nonneg (mul_nonneg (hq0 y) (sq_nonneg (t * u y - f y)))
    (show (0 : ℝ) ≤ 2 * t by positivity)
  have e1 : q y * (t * u y + f y) ^ 2 / (2 * t) = t / 2 * (q y * u y ^ 2) +
      1 / (2 * t) * (q y * f y * f y) + q y * u y * f y := by
    field_simp; ring
  have e2 : q y * (t * u y - f y) ^ 2 / (2 * t) = t / 2 * (q y * u y ^ 2) +
      1 / (2 * t) * (q y * f y * f y) - q y * u y * f y := by
    field_simp; ring
  rw [abs_le]
  constructor <;> linarith

theorem integrable_weight_sub_sq (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q)
    (hum : AEStronglyMeasurable u volume) (hqu : Integrable fun y => q y * u y ^ 2) (v : H1) :
    Integrable fun y => q y * (u y - toL2 v y) ^ 2 :=
  Integrable.mono' ((hqu.const_mul 2).add ((hq.1 v v).const_mul 2))
    (hqm.aestronglyMeasurable.mul ((hum.sub (Lp.aestronglyMeasurable _)).pow 2))
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 y) (sq_nonneg _)), Pi.add_apply]
      nlinarith [mul_nonneg (hq0 y) (sq_nonneg (u y + toL2 v y))])

/-- `|∫ q u f| ≤ (t/2) ∫ q u² + (2t)⁻¹ ∫ q f²` for `q ≥ 0` and `t > 0`. -/
theorem abs_integral_weight_mul_le {f : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y)
    (hqu : Integrable fun y => q y * u y ^ 2) (hqf : Integrable fun y => q y * f y * f y)
    (hquf : Integrable fun y => q y * u y * f y) {t : ℝ} (ht : 0 < t) :
    |∫ y, q y * u y * f y| ≤
      t / 2 * (∫ y, q y * u y ^ 2) + 1 / (2 * t) * ∫ y, q y * f y * f y := by
  have i1 : Integrable fun y => t / 2 * (q y * u y ^ 2) := hqu.const_mul (t / 2)
  have i2 : Integrable fun y => 1 / (2 * t) * (q y * f y * f y) := hqf.const_mul (1 / (2 * t))
  have i3 : Integrable fun y => t / 2 * (q y * u y ^ 2) + 1 / (2 * t) * (q y * f y * f y) :=
    i1.add i2
  have hpt := abs_weight_mul_le (u := u) (f := f) hq0 ht
  have h1 : ∫ y, |q y * u y * f y| ≤
      ∫ y, (t / 2 * (q y * u y ^ 2) + 1 / (2 * t) * (q y * f y * f y)) :=
    integral_mono hquf.abs i3 hpt
  have h2 : ∫ y, (t / 2 * (q y * u y ^ 2) + 1 / (2 * t) * (q y * f y * f y)) =
      t / 2 * (∫ y, q y * u y ^ 2) + 1 / (2 * t) * ∫ y, q y * f y * f y := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  exact (abs_integral_le_integral_abs.trans h1).trans h2.le

/-- `w ↦ ∫ q u w` is a bounded functional on `H¹` for a nonnegative form bounded weight `q` with
`∫ q u² < ∞`. -/
theorem exists_weight_functional (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q)
    (hum : AEStronglyMeasurable u volume) (hqu : Integrable fun y => q y * u y ^ 2) :
    ∃ s : H1 →L[ℝ] ℝ, ∀ w : H1, s w = ∫ y, q y * u y * toL2 w y := by
  have hint := integrable_weight_mul hqm hq0 hq hum hqu
  obtain ⟨Cq, hCq⟩ := hq.2
  let ℓ : H1 →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ y, q y * u y * toL2 w y
      map_add' := fun w w' => by
        rw [← integral_add (hint w) (hint w')]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (toL2 w) (toL2 w')] with y hy
        rw [map_add, hy, Pi.add_apply]; ring
      map_smul' := fun c w => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (toL2 w)] with y hy
        rw [map_smul, hy, Pi.smul_apply, smul_eq_mul]; ring }
  have hℓ : ∀ w, ℓ w = ∫ y, q y * u y * toL2 w y := fun w => rfl
  have hbound : ∀ w : H1, ‖ℓ w‖ ≤ ((∫ y, q y * u y ^ 2) + |Cq|) / 2 * ‖w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have ht : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hI := abs_integral_weight_mul_le hq0 hqu (hq.1 w w) (hint w) ht
    have hC : ∫ y, q y * toL2 w y * toL2 w y ≤ |Cq| * ‖w‖ ^ 2 := by
      calc _ ≤ |∫ y, q y * toL2 w y * toL2 w y| := le_abs_self _
        _ ≤ Cq * ‖w‖ * ‖w‖ := hCq w w
        _ ≤ |Cq| * ‖w‖ ^ 2 := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le)
              ht.le
    rw [Real.norm_eq_abs, hℓ]
    calc |∫ y, q y * u y * toL2 w y|
        ≤ ‖w‖ / 2 * (∫ y, q y * u y ^ 2) + 1 / (2 * ‖w‖) * (|Cq| * ‖w‖ ^ 2) :=
          hI.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC (by positivity)))
      _ = ((∫ y, q y * u y ^ 2) + |Cq|) / 2 * ‖w‖ := by field_simp
  exact ⟨ℓ.mkContinuous _ hbound, hℓ⟩

/-- The competitor energy is the quadratic functional `B(v, v) − 2 ∫ q u v + ∫ q u²` of the form
`B = respForm k q`. -/
theorem respTerm_eq (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q)
    (hum : AEStronglyMeasurable u volume) (hqu : Integrable fun y => q y * u y ^ 2) (v : H1) :
    innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2 =
      respForm k q v v - 2 * (∫ y, q y * u y * toL2 v y) + ∫ y, q y * u y ^ 2 := by
  have hint := integrable_weight_mul hqm hq0 hq hum hqu v
  have i1 : Integrable fun y => q y * u y ^ 2 - 2 * (q y * u y * toL2 v y) :=
    hqu.sub (hint.const_mul 2)
  have i2 : Integrable fun y => 2 * (q y * u y * toL2 v y) := hint.const_mul 2
  have e : ∫ y, q y * (u y - toL2 v y) ^ 2 = (∫ y, q y * u y ^ 2) -
      2 * (∫ y, q y * u y * toL2 v y) + ∫ y, q y * toL2 v y * toL2 v y := by
    have h1 : ∫ y, q y * (u y - toL2 v y) ^ 2 = ∫ y, ((q y * u y ^ 2 -
        2 * (q y * u y * toL2 v y)) + q y * toL2 v y * toL2 v y) := by
      congr 1; funext y; ring
    rw [h1, integral_add i1 (hq.1 v v), integral_sub hqu i2, integral_const_mul]
  rw [e, respForm_apply, LTFixedRank.formV_apply hq]
  ring

/-- A solution `v₀` of the Euler–Lagrange equation `B(v₀, w) = ∫ q u w` attains the response
energy, and `E_{k,q}(u) = ∫ q u² − ∫ q u v₀`. -/
theorem respEnergy_eq_of_forall (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q)
    (hum : AEStronglyMeasurable u volume) (hqu : Integrable fun y => q y * u y ^ 2) {v₀ : H1}
    (hv₀ : ∀ w : H1, respForm k q v₀ w = ∫ y, q y * u y * toL2 w y) :
    respEnergy k q u = innerU k v₀ v₀ + ∫ y, q y * (u y - toL2 v₀ y) ^ 2 ∧
      respEnergy k q u = (∫ y, q y * u y ^ 2) - ∫ y, q y * u y * toL2 v₀ y := by
  have hJ := respTerm_eq (k := k) hqm hq0 hq hum hqu
  have hmin : respEnergy k q u = innerU k v₀ v₀ + ∫ y, q y * (u y - toL2 v₀ y) ^ 2 := by
    refine le_antisymm (respEnergy_le hq0 u v₀) (le_ciInf fun v => ?_)
    rw [hJ v, hJ v₀, ← hv₀ v, ← hv₀ v₀]
    have h := respForm_self_nonneg (k := k) hq0 hq (v - v₀)
    simp only [map_sub, sub_apply] at h
    rw [respForm_comm k q v v₀] at h
    linarith
  refine ⟨hmin, ?_⟩
  rw [hmin, hJ v₀, hv₀ v₀]
  ring

end E1

/-- **(E1)**, first part (paper, lines 1357–1358): for `k > 0`, a measurable form bounded weight
`q ≥ 0` and `∫ q u² < ∞`, the minimizer `v = G_{k,q}(qu)` solves
`⟪∇v, ∇w⟫ + k²⟪v, w⟫ + ∫ q v w = ∫ q u w`, attains the infimum, and
`E_{k,q}(u) = ⟨qu, u⟩ − ⟨qu, G_{k,q} qu⟩`. -/
theorem respMin_spec {k : ℝ} (hk : 0 < k) {q u : Plane → ℝ} (hqm : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q) (hum : AEStronglyMeasurable u volume)
    (hqu : Integrable fun y => q y * u y ^ 2) :
    (∀ w : H1, respForm k q (respMin k q u) w = ∫ y, q y * u y * toL2 w y) ∧
    respEnergy k q u = innerU k (respMin k q u) (respMin k q u) +
      ∫ y, q y * (u y - toL2 (respMin k q u) y) ^ 2 ∧
    respEnergy k q u = (∫ y, q y * u y ^ 2) - ∫ y, q y * u y * toL2 (respMin k q u) y := by
  have hex := exists_weight_functional hqm hq0 hq hum hqu
  have hEL : ∀ w : H1, respForm k q (respMin k q u) w = ∫ y, q y * u y * toL2 w y := by
    intro w
    simp only [respMin, hex, ↓reduceDIte]
    rw [formSolve_spec (isCoercive_respForm hk hq0 hq)]
    exact hex.choose_spec w
  obtain ⟨h1, h2⟩ := respEnergy_eq_of_forall hqm hq0 hq hum hqu hEL
  exact ⟨hEL, h1, h2⟩

/-- **(E1)**, second part (paper, line 1556): `E_{k,q}(G_k s) = ⟨s, G_k s⟩ − ⟨s, G_{k,q} s⟩` for
`s ∈ H⁻¹`, `k > 0` and a measurable form bounded weight `q ≥ 0`. -/
theorem respEnergy_formSolve {k : ℝ} (hk : 0 < k) {q : Plane → ℝ} (hqm : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hq : FormBounded q) (s : H1 →L[ℝ] ℝ) :
    respEnergy k q (toL2 (formSolve (innerU k) s)) =
      s (formSolve (innerU k) s) - s (formSolve (respForm k q) s) := by
  set U := formSolve (innerU k) s
  set W := formSolve (respForm k q) s
  have hU : ∀ w, innerU k U w = s w := formSolve_spec (LTFixedRank.isCoercive_innerU hk) s
  have hW : ∀ w, respForm k q W w = s w := formSolve_spec (isCoercive_respForm hk hq0 hq) s
  have hqu : Integrable fun y => q y * (toL2 U : Plane → ℝ) y ^ 2 :=
    (hq.1 U U).congr (Eventually.of_forall fun y => by ring)
  have hEL : ∀ w : H1, respForm k q (U - W) w = ∫ y, q y * (toL2 U : Plane → ℝ) y * toL2 w y := by
    intro w
    rw [map_sub, sub_apply, hW, respForm_apply, hU,
      LTFixedRank.formV_apply hq]
    ring
  obtain ⟨-, h2⟩ := respEnergy_eq_of_forall hqm hq0 hq (Lp.aestronglyMeasurable _) hqu hEL
  have e1 : ∫ y, q y * (toL2 U : Plane → ℝ) y ^ 2 = formV q U U := by
    rw [LTFixedRank.formV_apply hq]; congr 1; funext y; ring
  have e2 : ∫ y, q y * (toL2 U : Plane → ℝ) y * toL2 (U - W) y = formV q U (U - W) :=
    (LTFixedRank.formV_apply hq U (U - W)).symm
  rw [h2, e1, e2, map_sub, ← hW U, ← hU W, respForm_apply, LTFixedRank.innerU_comm k W U,
    LTFixedRank.formV_comm q W U]
  ring

/-! ### Fast weights, fast sets and the comparable-site term -/

section Sets

variable {ι : Type*} [Fintype ι]

/-- The weight `q = g Σ_{j ∈ S} μ_j⁰` of a set `S` of fast sites with cores `C_j`,
`μ_j⁰ = C_j/∫C_j` (paper, line 1356). -/
def fastWeight (g : ℝ) (C : ι → Plane → ℝ) (S : Finset ι) (y : Plane) : ℝ :=
  g * ∑ j ∈ S, dens (C j) y

open Classical in
/-- The fast sites of the band `κ` for the poles `p_j`: `z_j = log(p_j/κ) > 2d` (paper, line
1204). -/
def bandFastSet (d κ : ℝ) (pl : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun j => 2 * d < Real.log (pl j / κ)

open Classical in
/-- The fast set `{j : p_j > e^{4d} p_i}` of the energy `e_i` (paper, line 1363). -/
def selfFastSet (d : ℝ) (pl : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => Real.exp (4 * d) * pl i < pl j

open Classical in
/-- The comparable-site term `g Σ L(v_ij)²` of (gain), over the fast sites `j` of the band `κ`
with `s_ij ≤ 4d` (paper, line 1365). -/
def gainSum (g d κ : ℝ) (pl : ι → ℝ) (x : ι → Plane) (i : ι) : ℝ :=
  g * ∑ j ∈ (bandFastSet d κ pl).filter (fun j => sgap pl i j ≤ 4 * d),
    Lfun (vdist pl x i j) ^ 2

end Sets

/-! ### Core bounds and pole field bounds -/

/-- Bounds on a core `C` about `x` with momentum `a` and constant `M` (paper, lines 1124–1131,
1206 and 1252): `C` is measurable, nonnegative, of positive mass, supported within `1/(100a)` of
`x`, and in units of `a` about `x` its density `C/∫C` has `L^p` norm at most `M`. -/
structure CoreBounds (g M a : ℝ) (x : Plane) (C : Plane → ℝ) : Prop where
  pos : 0 < a
  meas : Measurable C
  nonneg : ∀ y, 0 ≤ C y
  mass_pos : 0 < mass C
  supp : ∀ y, C y ≠ 0 → dist y x ≤ 1 / (100 * a)
  eLpNorm_le : eLpNorm (dens (rescale a x C)) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal M

/-- Bounds for the pole field `u = u_i^*` of a site with pole `a` and center `x`, with constants
`c₁, C₁` and threshold `R₀` (paper, (F3) at line 1247 and (F1) at lines 1243–1244 at the pole):
`u` is a.e. strongly measurable and bounded, `u ≥ c₁ L(a|y − x|)` everywhere, and
`|u| ≤ C₁ L(a|y − x|)` where `a|y − x| ≥ R₀`. They are invariant under dilations. -/
structure PoleFieldBounds (c₁ C₁ R₀ a : ℝ) (x : Plane) (u : Plane → ℝ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable u volume
  bdd : ∃ B : ℝ, ∀ y, |u y| ≤ B
  ge : ∀ y, c₁ * Lfun (a * dist y x) ≤ u y
  le_far : ∀ y, R₀ ≤ a * dist y x → |u y| ≤ C₁ * Lfun (a * dist y x)

/-- The pole field bounds under the change of variables `y ↦ s(y − x)`, `s > 0`: if `u` has the
bounds with pole `a` and center `x₀`, then `u(s(· − x))` has them with pole `s a` and center
`x + s⁻¹x₀`. A pole field in the units of its site transfers in this way to physical units. -/
theorem PoleFieldBounds.comp_affine {c₁ C₁ R₀ a : ℝ} {x₀ : Plane} {u : Plane → ℝ}
    (h : PoleFieldBounds c₁ C₁ R₀ a x₀ u) {s : ℝ} (hs : 0 < s) (x : Plane) :
    PoleFieldBounds c₁ C₁ R₀ (s * a) (x + s⁻¹ • x₀) (fun y => u (s • (y - x))) := by
  have hd : ∀ y, a * dist (s • (y - x)) x₀ = s * a * dist y (x + s⁻¹ • x₀) := by
    intro y
    have e : s • (y - x) - x₀ = s • (y - (x + s⁻¹ • x₀)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hs.le]; ring
  have hqmp : QuasiMeasurePreserving (fun y : Plane => s • (y - x)) volume volume :=
    (Measure.quasiMeasurePreserving_smul volume hs.ne').comp
      (measurePreserving_sub_right volume x).quasiMeasurePreserving
  obtain ⟨B, hB⟩ := h.bdd
  exact ⟨h.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp, ⟨B, fun y => hB _⟩,
    fun y => by rw [← hd y]; exact h.ge _, fun y hy => by rw [← hd y] at hy ⊢; exact h.le_far _ hy⟩

theorem dens_eq_zero {C : Plane → ℝ} {y : Plane} (hy : C y = 0) : dens C y = 0 := by
  simp [dens, hy]

namespace CoreBounds

variable {g M a : ℝ} {x : Plane} {C : Plane → ℝ}

theorem integrable (h : CoreBounds g M a x C) : Integrable C := by
  by_contra hC
  have h0 := h.mass_pos
  rw [mass, integral_undef hC] at h0
  exact lt_irrefl _ h0

theorem dens_nonneg (h : CoreBounds g M a x C) (y : Plane) : 0 ≤ dens C y :=
  div_nonneg (h.nonneg y) h.mass_pos.le

theorem measurable_dens (h : CoreBounds g M a x C) : Measurable (dens C) :=
  h.meas.div_const _

theorem integrable_dens (h : CoreBounds g M a x C) : Integrable (dens C) :=
  h.integrable.div_const _

theorem integral_dens (h : CoreBounds g M a x C) : ∫ y, dens C y = 1 := by
  simp only [dens]
  rw [integral_div]
  exact div_self h.mass_pos.ne'

theorem lintegral_dens (h : CoreBounds g M a x C) : ∫⁻ y, ENNReal.ofReal (dens C y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_dens
    (Eventually.of_forall h.dens_nonneg), h.integral_dens, ENNReal.ofReal_one]

theorem dens_rescale (h : CoreBounds g M a x C) :
    dens (rescale a x C) = rescale a x (dens C) := by
  funext y
  simp only [dens, LTFixedRank.rescale, mass_rescale h.pos]
  ring

/-- The density is in `Lᵖ` in physical units. -/
theorem memLp_dens (h : CoreBounds g M a x C) (hg : 0 < g) :
    MemLp (dens C) (ENNReal.ofReal (1 + g)) := by
  have hm : Measurable (rescale a x (dens C)) := measurable_rescale' x h.measurable_dens
  have h1 : MemLp (rescale a x (dens C)) (ENNReal.ofReal (1 + g)) := by
    rw [memLp_iff, ← h.dens_rescale]
    exact h.eLpNorm_le.trans_lt ENNReal.ofReal_lt_top
  have h2 := LTFixedRank.Cells.memLp_rescale hg (inv_pos.2 h.pos) (-(a • x)) hm
    (fun y => mul_nonneg (by positivity) (h.dens_nonneg _)) h1
  rwa [rescale_inv_rescale' h.pos.ne'] at h2

end CoreBounds

section FastWeight

variable {ι : Type*} {g M : ℝ} {pl : ι → ℝ} {x : ι → Plane} {C : ι → Plane → ℝ}

theorem fastWeight_nonneg (hg : 0 ≤ g) (hC : ∀ j, CoreBounds g M (pl j) (x j) (C j))
    (S : Finset ι) (y : Plane) : 0 ≤ fastWeight g C S y :=
  mul_nonneg hg (Finset.sum_nonneg fun j _ => (hC j).dens_nonneg y)

theorem measurable_fastWeight (hC : ∀ j, CoreBounds g M (pl j) (x j) (C j)) (S : Finset ι) :
    Measurable (fastWeight g C S) :=
  measurable_const.mul (Finset.measurable_sum _ fun j _ => (hC j).measurable_dens)

theorem integrable_fastWeight (hC : ∀ j, CoreBounds g M (pl j) (x j) (C j)) (S : Finset ι) :
    Integrable (fastWeight g C S) :=
  (integrable_finsetSum _ fun j _ => (hC j).integrable_dens).const_mul g

theorem formBounded_fastWeight (hg : 0 < g) (hC : ∀ j, CoreBounds g M (pl j) (x j) (C j))
    (S : Finset ι) : FormBounded (fastWeight g C S) :=
  LTFixedRank.formBounded_of_memLp hg (measurable_fastWeight hC S)
    ((memLp_finsetSum _ fun j _ => (hC j).memLp_dens hg).const_mul g)

theorem mul_dens_le_fastWeight (hg : 0 ≤ g) (hC : ∀ j, CoreBounds g M (pl j) (x j) (C j))
    {S : Finset ι} {j : ι} (hj : j ∈ S) (y : Plane) : g * dens (C j) y ≤ fastWeight g C S y :=
  mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j' => dens (C j') y)
    (fun j' _ => (hC j').dens_nonneg y) hj) hg

end FastWeight

theorem Lfun_pos {v : ℝ} (hv : 0 ≤ v) : 0 < Lfun v :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by linarith))

theorem Lfun_le_of_le {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) : Lfun w ≤ Lfun v := by
  unfold Lfun
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
    (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- `L(v + δ) ≥ L(v)/2` for `v ≥ 0` and `0 ≤ δ ≤ 1/3`. -/
theorem half_Lfun_le_add {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3) :
    Lfun v / 2 ≤ Lfun (v + δ) := by
  unfold Lfun
  have hS : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  have hS' : 0 < Real.sqrt (1 + (v + δ)) := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.sqrt (1 + (v + δ)) ≤ Real.sqrt (1 + v) * (1 + δ) := by
    have e : (Real.sqrt (1 + v) * (1 + δ)) ^ 2 = (1 + v) * (1 + δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    calc Real.sqrt (1 + (v + δ)) ≤ Real.sqrt ((Real.sqrt (1 + v) * (1 + δ)) ^ 2) :=
          Real.sqrt_le_sqrt (by
            rw [e]; nlinarith [mul_nonneg hv hδ, mul_nonneg (mul_nonneg hv hδ) hδ, sq_nonneg δ])
      _ = Real.sqrt (1 + v) * (1 + δ) := Real.sqrt_sq (by positivity)
  have h2 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have h3 : Real.exp (-(v + δ)) = Real.exp (-v) * Real.exp (-δ) := by
    rw [neg_add, Real.exp_add]
  have hE := Real.exp_pos (-v)
  rw [h3, div_div, div_le_div_iff₀ (by positivity) hS']
  calc Real.exp (-v) * Real.sqrt (1 + (v + δ)) ≤ Real.exp (-v) * (Real.sqrt (1 + v) * (1 + δ)) :=
        mul_le_mul_of_nonneg_left h1 hE.le
    _ ≤ Real.exp (-v) * Real.exp (-δ) * (Real.sqrt (1 + v) * 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hE.le
        nlinarith

/-- The core bounds from the template bounds (paper, lines 1124–1131 and (B1) at line 1206):
there is an absolute `M` such that for small `g`, a nonnegative measurable core which in units of
`t` about `x` has the template bounds (price up to three, radius `e^{-β/g}`, tolerance
`ν ≤ 1/2`) has the core bounds with every momentum `a` with `|log(a/t)| ≤ 1/10`. -/
theorem coreBounds_of_template : ∃ M : ℝ, 0 < M ∧ ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (a t : ℝ) (x : Plane) (C : Plane → ℝ), 0 < t → Measurable C →
      (∀ y, 0 ≤ C y) → TemplateBounds g ν β 3 (rescale t x C) → 0 < a →
      |Real.log (a / t)| ≤ 1 / 10 → CoreBounds g M a x C := by
  obtain ⟨c, hc, hL⟩ := LTFixedRank.L1_lower
  refine ⟨(3 * Real.exp 1 / c + 1) / (2 * Real.pi), by positivity, fun β ν hβ hν hν2 => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (β / 300) by positivity)] with g hg'
  obtain ⟨hg, hg1'⟩ := hg'
  have hg1 : g ≤ 1 := hg1'.trans (min_le_left _ _)
  have hgβ : g ≤ β / 300 := hg1'.trans (min_le_right _ _)
  intro a t x C ht hCm hC0 hT ha hat
  have hℓ := abs_le.1 hat
  have hat' : a / t = Real.exp (Real.log (a / t)) := (Real.exp_log (div_pos ha ht)).symm
  have hmass : 2 * Real.pi * g ≤ mass C := by
    have h1 := hT.abs_mass_sub_le
    rw [mass_rescale ht] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : ν * (4 * Real.pi * g) ≤ 1 / 2 * (4 * Real.pi * g) :=
      mul_le_mul_of_nonneg_right hν2 (by positivity)
    linarith
  have hmpos : 0 < mass C := lt_of_lt_of_le (by positivity) hmass
  refine ⟨ha, hCm, hC0, hmpos, fun y hy => ?_, ?_⟩
  · have hz : t • (y - x) ∈ closedBall (0 : Plane) (Real.exp (-β / g)) := by
      refine hT.support_subset (Function.mem_support.2 ?_)
      simp only [rescale]
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
      exact mul_ne_zero (by positivity) hy
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm] at hz
    have he : Real.exp (-β / g) ≤ g / β := by
      have := OneSiteBasic.exp_neg_inv_le (div_pos hg hβ)
      rwa [one_div_div, ← neg_div] at this
    have hexp : Real.exp (Real.log (a / t)) ≤ 3 := by
      have h1 : Real.exp (Real.log (a / t)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      have h2 := Real.exp_one_lt_d9
      norm_num at h2
      linarith
    have hat3 : a / t ≤ 3 := by rw [hat']; exact hexp
    rw [le_div_iff₀ (by positivity)]
    calc dist y x * (100 * a) = 100 * (a / t) * (t * dist y x) := by field_simp
      _ ≤ 100 * 3 * (g / β) :=
          mul_le_mul (by linarith) (hz.trans he) (by positivity) (by positivity)
      _ ≤ 1 := by
          rw [mul_div_assoc', div_le_one hβ]
          linarith
  · set V := rescale t x C
    have hWV : rescale a x C = rescale (a / t) 0 V := by
      funext y
      simp only [V, rescale, zero_add, smul_smul]
      rw [show t⁻¹ * (a / t)⁻¹ = a⁻¹ by field_simp]
      field_simp
    have hVm : Measurable V := hT.admissible.1
    have hV0 : ∀ y, 0 ≤ V y := hT.admissible.2.1
    have hVp : MemLp V (ENNReal.ofReal (p g)) := hT.admissible.2.2.1
    have hWp : MemLp (rescale a x C) (ENNReal.ofReal (p g)) := by
      rw [hWV]; exact LTFixedRank.Budget.memLp_rescale hVp hVm (div_pos ha ht)
    have hW0 : ∀ y, 0 ≤ rescale a x C y := fun y => mul_nonneg (by positivity) (hC0 _)
    have hpriceW : price g (rescale a x C) ≤ 3 * Real.exp 1 := by
      have h1 : price g (rescale a x C) = a ^ (-r g) * price g C := price_rescale ha x hC0
      have h2 : price g V = t ^ (-r g) * price g C := price_rescale ht x hC0
      have h4 : a ^ (-r g) = Real.exp (-(r g) * Real.log (a / t)) * t ^ (-r g) := by
        rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ht, ← Real.exp_add,
          Real.log_div ha.ne' ht.ne']
        congr 1
        ring
      have h5 : Real.exp (-(r g) * Real.log (a / t)) ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        have hr : r g = 2 * g := rfl
        rw [hr]
        nlinarith
      rw [h1, h4, mul_assoc, ← h2]
      calc Real.exp (-(r g) * Real.log (a / t)) * price g V ≤ Real.exp 1 * 3 :=
            mul_le_mul h5 hT.price_le (price_nonneg hV0) (Real.exp_pos 1).le
        _ = 3 * Real.exp 1 := by ring
    have hWL : eLpNorm (rescale a x C) (ENNReal.ofReal (p g)) volume ≤
        ENNReal.ofReal ((3 * Real.exp 1 / c + 1) * g) := by
      rw [hWp.eLpNorm_eq_integral_rpow_norm (by simpa using OneSiteBasic.p_pos hg)
        ENNReal.ofReal_ne_top, OneSiteBasic.toReal_ofReal_p hg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint : ∫ y, ‖rescale a x C y‖ ^ (1 + g) = ∫ y, rescale a x C y ^ p g := by
        congr 1; funext y; rw [Real.norm_of_nonneg (hW0 y)]; rfl
      rw [hint]
      have hprice := hpriceW
      rw [price_eq] at hprice
      have hL1 := hL g hg hg1
      have hI0 : 0 ≤ ∫ y, rescale a x C y ^ p g :=
        integral_nonneg fun y => Real.rpow_nonneg (hW0 y) _
      have hI : ∫ y, rescale a x C y ^ p g ≤ 3 * Real.exp 1 * g / c := by
        have h1 : c / g * ∫ y, rescale a x C y ^ p g ≤ 3 * Real.exp 1 :=
          le_trans (mul_le_mul_of_nonneg_right hL1 hI0) hprice
        rw [le_div_iff₀ hc]
        rw [div_mul_eq_mul_div, div_le_iff₀ hg] at h1
        linarith
      calc (∫ y, rescale a x C y ^ p g) ^ (1 + g)⁻¹ ≤ (3 * Real.exp 1 * g / c) ^ (1 + g)⁻¹ :=
            Real.rpow_le_rpow hI0 hI (by positivity)
        _ ≤ 3 * Real.exp 1 * g / c + g := OneSiteBasic.rpow_inv_one_add_le (by positivity) hg
        _ = (3 * Real.exp 1 / c + 1) * g := by ring
    rw [OneSiteBasic.eLpNorm_dens, mass_rescale ha, abs_of_pos (inv_pos.2 hmpos)]
    calc ENNReal.ofReal (mass C)⁻¹ * eLpNorm (rescale a x C) (ENNReal.ofReal (p g)) volume
        ≤ ENNReal.ofReal (mass C)⁻¹ * ENNReal.ofReal ((3 * Real.exp 1 / c + 1) * g) := by
          gcongr
      _ = ENNReal.ofReal ((mass C)⁻¹ * ((3 * Real.exp 1 / c + 1) * g)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (mass C)⁻¹ * ((3 * Real.exp 1 / c + 1) * g)
              ≤ (2 * Real.pi * g)⁻¹ * ((3 * Real.exp 1 / c + 1) * g) := by gcongr
            _ = (3 * Real.exp 1 / c + 1) / (2 * Real.pi) := by field_simp

/-! ### (gain) for abstract site data -/

section GainCore

variable {ι : Type*} [Fintype ι] {pl : ι → ℝ} {d κ : ℝ} {i : ι}

omit [Fintype ι] in
theorem sgap_eq_log_of_lt {pl : ι → ℝ} {i j : ι} (hpi : 0 < pl i) (hij : pl i < pl j) :
    sgap pl i j = Real.log (pl j / pl i) := by
  unfold sgap
  rw [show pl i / pl j = (pl j / pl i)⁻¹ by rw [inv_div], Real.log_inv, abs_neg,
    abs_of_pos (Real.log_pos ((one_lt_div hpi).2 hij))]

theorem log_div_eq_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a / c) = Real.log (a / b) + Real.log (b / c) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-- `a² ≤ 2b²` for `|log(a/b)| ≤ 2d`, `d ≤ 1/10`. -/
theorem sq_le_two_mul_sq_of_abs_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hd1 : d ≤ 1 / 10)
    (h : |Real.log (a / b)| ≤ 2 * d) : a ^ 2 ≤ 2 * b ^ 2 := by
  have h1 : a / b ≤ Real.exp (1 / 5) := by
    rw [← Real.log_le_iff_le_exp (div_pos ha hb)]
    linarith [(abs_le.1 h).2]
  have h2 : Real.exp (1 / 5) ^ 2 ≤ 2 := by
    rw [← Real.exp_nat_mul]
    have h := Real.log_two_gt_d9
    calc Real.exp ((2 : ℕ) * (1 / 5)) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by push_cast; linarith)
      _ = 2 := Real.exp_log two_pos
  have h3 : (a / b) ^ 2 ≤ 2 := (pow_le_pow_left₀ (by positivity) h1 2).trans h2
  rw [div_pow, div_le_iff₀ (by positivity)] at h3
  linarith

/-- The fast sites `j` of the band with `s_ij ≤ 4d`, for `i` active in the band: `p_i < p_j ≤
e^{4d} p_i`, `κ < p_j ≤ 2κ` and `p_j ≤ 2 p_i`. -/
theorem comparable_bounds (hpl : ∀ j, 0 < pl j) (hκ : 0 < κ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10)
    (hi : |Real.log (pl i / κ)| ≤ 2 * d) {j : ι} (hjB : j ∈ bandFastSet d κ pl)
    (hjs : sgap pl i j ≤ 4 * d) :
    pl i < pl j ∧ pl j ≤ Real.exp (4 * d) * pl i ∧ κ < pl j ∧ pl j ≤ 2 * κ ∧ pl j ≤ 2 * pl i := by
  have hzj : 2 * d < Real.log (pl j / κ) := by simpa [bandFastSet] using hjB
  have hpi := hpl i
  have hpj := hpl j
  have hli := abs_le.1 hi
  have e1 := log_div_eq_add hpj hpi hκ
  have hpos : 0 < Real.log (pl j / pl i) := by linarith
  have hij : pl i < pl j := by
    by_contra h
    have := Real.log_nonpos (by positivity) ((div_le_one hpi).2 (not_lt.1 h))
    linarith
  have hs := sgap_eq_log_of_lt hpi hij
  have hlog2 := Real.log_two_gt_d9
  refine ⟨hij, ?_, ?_, ?_, ?_⟩
  · rw [← div_le_iff₀ hpi, ← Real.log_le_iff_le_exp (div_pos hpj hpi)]
    linarith
  · have h := (Real.lt_log_iff_exp_lt (div_pos hpj hκ)).1 hzj
    have h1 : 1 ≤ Real.exp (2 * d) := Real.one_le_exp (by positivity)
    rw [lt_div_iff₀ hκ] at h
    nlinarith
  · have h : pl j / κ < 2 := (Real.log_lt_log_iff (div_pos hpj hκ) two_pos).1 (by linarith)
    rw [div_lt_iff₀ hκ] at h
    linarith
  · have h : pl j / pl i < 2 := (Real.log_lt_log_iff (div_pos hpj hpi) two_pos).1 (by linarith)
    rw [div_lt_iff₀ hpi] at h
    linarith

/-- For `i` active in the band, the weight of the band is the weight of the fast set of `e_i`
plus the weight of the comparable sites. -/
theorem fastWeight_band_eq (hpl : ∀ j, 0 < pl j) (hκ : 0 < κ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10)
    (hi : |Real.log (pl i / κ)| ≤ 2 * d) {T : Finset ι}
    (hT : ∀ j, j ∈ T ↔ j ∈ bandFastSet d κ pl ∧ sgap pl i j ≤ 4 * d) (g : ℝ)
    (C : ι → Plane → ℝ) (y : Plane) :
    fastWeight g C (bandFastSet d κ pl) y =
      fastWeight g C (selfFastSet d pl i) y + fastWeight g C T y := by
  classical
  have hpi := hpl i
  have hli := abs_le.1 hi
  have hdisj : Disjoint (selfFastSet d pl i) T := by
    refine Finset.disjoint_left.2 fun j hjS hjT => ?_
    have h1 : Real.exp (4 * d) * pl i < pl j := by simpa [selfFastSet] using hjS
    have h2 := (comparable_bounds hpl hκ hd0 hd1 hi ((hT j).1 hjT).1 ((hT j).1 hjT).2).2.1
    linarith
  have hU : bandFastSet d κ pl = selfFastSet d pl i ∪ T := by
    ext j
    have hpj := hpl j
    have e1 := log_div_eq_add hpj hpi hκ
    rw [Finset.mem_union, hT j]
    constructor
    · intro hjB
      by_cases hjS : Real.exp (4 * d) * pl i < pl j
      · exact Or.inl (by simpa [selfFastSet] using hjS)
      · refine Or.inr ⟨hjB, ?_⟩
        have hzj : 2 * d < Real.log (pl j / κ) := by simpa [bandFastSet] using hjB
        have hij : pl i < pl j := by
          by_contra h
          have := Real.log_nonpos (by positivity) ((div_le_one hpi).2 (not_lt.1 h))
          linarith
        rw [sgap_eq_log_of_lt hpi hij, Real.log_le_iff_le_exp (div_pos hpj hpi),
          div_le_iff₀ hpi]
        linarith
    · rintro (hjS | ⟨hjB, -⟩)
      · have h1 : Real.exp (4 * d) * pl i < pl j := by simpa [selfFastSet] using hjS
        have h2 : 4 * d < Real.log (pl j / pl i) := by
          rw [Real.lt_log_iff_exp_lt (div_pos hpj hpi), lt_div_iff₀ hpi]
          exact h1
        simp only [bandFastSet, Finset.mem_filter, Finset.mem_univ, true_and]
        linarith
      · exact hjB
  simp only [fastWeight, hU, Finset.sum_union hdisj, mul_add]

omit [Fintype ι] in
theorem integral_fastWeight_mul {g : ℝ} {C : ι → Plane → ℝ} (S : Finset ι) {f : Plane → ℝ}
    (hf : ∀ j ∈ S, Integrable fun y => dens (C j) y * f y) :
    ∫ y, fastWeight g C S y * f y = g * ∑ j ∈ S, ∫ y, dens (C j) y * f y := by
  rw [← integral_finsetSum S hf, ← integral_const_mul]
  congr 1
  funext y
  simp only [fastWeight, mul_assoc, Finset.sum_mul]

omit [Fintype ι] in
/-- On the core of a comparable site the pole field of `i` is comparable to `L(v_ij)`. -/
theorem pole_on_comparable_core {c₁ C₁ R₀ : ℝ} {x : ι → Plane} {u : Plane → ℝ}
    (hu : PoleFieldBounds c₁ C₁ R₀ (pl i) (x i) u) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) {j : ι}
    (hpi : 0 < pl i) (hij : pl i < pl j) (hji : pl j ≤ 2 * pl i)
    (hsep : 2 * |R₀| + 6 ≤ pl j * dist (x j) (x i)) {y : Plane}
    (hy : dist y (x j) ≤ 1 / (100 * pl j)) :
    c₁ / 2 * Lfun (vdist pl x i j) ≤ u y ∧ |u y| ≤ 2 * C₁ * Lfun (vdist pl x i j) := by
  have hpj : 0 < pl j := hpi.trans hij
  have hv : vdist pl x i j = pl i * dist (x j) (x i) := by
    unfold vdist; rw [min_eq_left hij.le, dist_comm]
  set v := vdist pl x i j
  have h1 : pl i * dist y (x j) ≤ 1 / 100 := by
    calc pl i * dist y (x j) ≤ pl j * (1 / (100 * pl j)) :=
          mul_le_mul hij.le hy dist_nonneg hpj.le
      _ = 1 / 100 := by field_simp
  have ht1 : dist y (x i) ≤ dist y (x j) + dist (x j) (x i) := dist_triangle _ _ _
  have ht2 : dist (x j) (x i) ≤ dist y (x j) + dist y (x i) := dist_triangle_left _ _ _
  have hup : pl i * dist y (x i) ≤ v + 1 / 100 := by
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left ht1 hpi.le]
  have hlo : v - 1 / 100 ≤ pl i * dist y (x i) := by
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left ht2 hpi.le]
  have hvR : |R₀| + 3 ≤ v := by
    rw [hv]
    have : pl j * dist (x j) (x i) ≤ 2 * (pl i * dist (x j) (x i)) := by
      nlinarith [mul_le_mul_of_nonneg_right hji (dist_nonneg : 0 ≤ dist (x j) (x i))]
    linarith
  have hR := le_abs_self R₀
  have hR0 := abs_nonneg R₀
  have hv0 : 0 ≤ v := by linarith
  have hD0 : 0 ≤ pl i * dist y (x i) := mul_nonneg hpi.le dist_nonneg
  refine ⟨?_, ?_⟩
  · calc c₁ / 2 * Lfun v = c₁ * (Lfun v / 2) := by ring
      _ ≤ c₁ * Lfun (v + 1 / 100) :=
          mul_le_mul_of_nonneg_left (half_Lfun_le_add hv0 (by norm_num) (by norm_num)) hc₁.le
      _ ≤ c₁ * Lfun (pl i * dist y (x i)) :=
          mul_le_mul_of_nonneg_left (Lfun_le_of_le hD0 hup) hc₁.le
      _ ≤ u y := hu.ge y
  · have hfar : R₀ ≤ pl i * dist y (x i) := by linarith
    have hv' : 0 ≤ v - 1 / 100 := by linarith
    calc |u y| ≤ C₁ * Lfun (pl i * dist y (x i)) := hu.le_far y hfar
      _ ≤ C₁ * Lfun (v - 1 / 100) := mul_le_mul_of_nonneg_left (Lfun_le_of_le hv' hlo) hC₁.le
      _ ≤ C₁ * (2 * Lfun v) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₁.le
          have h := half_Lfun_le_add hv' (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num)
          rw [sub_add_cancel] at h
          linarith
      _ = 2 * C₁ * Lfun v := by ring

/-- The upper bound of (gain) for abstract weights: if `∫ q' v² ≤ C ‖v‖²_κ` and
`‖v‖²_κ ≤ 2‖v‖²_k` for `v ∈ H¹`, then `E_{κ,q+q'}(u) ≤ 2(1 + 2C) E_{k,q}(u) + 2 ∫ q' u²`. -/
theorem respEnergy_add_le {k C : ℝ} {q q' u : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y)
    (hqm : Measurable q) (hqF : FormBounded q) (hq'0 : ∀ y, 0 ≤ q' y) (hq'm : Measurable q')
    (hq'F : FormBounded q') (hum : AEStronglyMeasurable u volume)
    (hqu : Integrable fun y => q y * u y ^ 2) (hq'u : Integrable fun y => q' y * u y ^ 2)
    (hC : 0 ≤ C) (hG : ∀ v : H1, ∫ y, q' y * toL2 v y ^ 2 ≤ C * innerU κ v v)
    (hmom : ∀ v : H1, innerU κ v v ≤ 2 * innerU k v v) :
    respEnergy κ (fun y => q y + q' y) u ≤
      2 * (1 + 2 * C) * respEnergy k q u + 2 * ∫ y, q' y * u y ^ 2 := by
  set X := ∫ y, q' y * u y ^ 2
  have hA : 0 < 2 * (1 + 2 * C) := by positivity
  have hq''0 : ∀ y, 0 ≤ q y + q' y := fun y => add_nonneg (hq0 y) (hq'0 y)
  suffices h : (respEnergy κ (fun y => q y + q' y) u - 2 * X) / (2 * (1 + 2 * C)) ≤
      respEnergy k q u by
    rw [div_le_iff₀ hA] at h; linarith
  refine le_ciInf fun v => ?_
  rw [div_le_iff₀ hA]
  have i1 := integrable_weight_sub_sq hqm hq0 hqF hum hqu v
  have i2 := integrable_weight_sub_sq hq'm hq'0 hq'F hum hq'u v
  have i3 : Integrable fun y => q' y * toL2 v y ^ 2 :=
    (hq'F.1 v v).congr (Eventually.of_forall fun y => by simp only; ring)
  have e : ∫ y, (q y + q' y) * (u y - toL2 v y) ^ 2 =
      (∫ y, q y * (u y - toL2 v y) ^ 2) + ∫ y, q' y * (u y - toL2 v y) ^ 2 := by
    rw [← integral_add i1 i2]; congr 1; funext y; ring
  have h2 : ∫ y, q' y * (u y - toL2 v y) ^ 2 ≤ 2 * X + 2 * ∫ y, q' y * toL2 v y ^ 2 := by
    have i4 : Integrable fun y => 2 * (q' y * u y ^ 2) + 2 * (q' y * toL2 v y ^ 2) :=
      (hq'u.const_mul 2).add (i3.const_mul 2)
    have h3 : ∫ y, q' y * (u y - toL2 v y) ^ 2 ≤
        ∫ y, (2 * (q' y * u y ^ 2) + 2 * (q' y * toL2 v y ^ 2)) := by
      refine integral_mono i2 i4 fun y => ?_
      simp only
      nlinarith [mul_nonneg (hq'0 y) (sq_nonneg (u y + toL2 v y))]
    rw [integral_add (hq'u.const_mul 2) (i3.const_mul 2), integral_const_mul,
      integral_const_mul] at h3
    exact h3
  have hE := respEnergy_le (k := κ) hq''0 u v
  rw [e] at hE
  have hG' := hG v
  have hm := hmom v
  have hV0 : 0 ≤ innerU κ v v := innerU_self_nonneg κ v
  have hJ0 : 0 ≤ ∫ y, q y * (u y - toL2 v y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _)
  have h5 : C * innerU κ v v ≤ C * (2 * innerU k v v) := mul_le_mul_of_nonneg_left hm hC
  have h6 : 0 ≤ C * ∫ y, q y * (u y - toL2 v y) ^ 2 := mul_nonneg hC hJ0
  nlinarith

/-- The comparable part of the lower bound of (gain): if `∫ q' v² ≤ C ‖v‖²_κ` for `v ∈ H¹`,
then `∫ q' u² ≤ (1 + C) E_{κ,q+q'}(u)`. -/
theorem integral_mul_sq_le_respEnergy {C : ℝ} {q q' u : Plane → ℝ} (hq0 : ∀ y, 0 ≤ q y)
    (hqm : Measurable q) (hqF : FormBounded q) (hq'0 : ∀ y, 0 ≤ q' y) (hq'm : Measurable q')
    (hq'F : FormBounded q') (hum : AEStronglyMeasurable u volume)
    (hqu : Integrable fun y => q y * u y ^ 2) (hq'u : Integrable fun y => q' y * u y ^ 2)
    (hC : 0 < C) (hG : ∀ v : H1, ∫ y, q' y * toL2 v y ^ 2 ≤ C * innerU κ v v) :
    ∫ y, q' y * u y ^ 2 ≤ (1 + C) * respEnergy κ (fun y => q y + q' y) u := by
  set X := ∫ y, q' y * u y ^ 2
  have hC1 : 0 < 1 + C := by linarith
  suffices h : X / (1 + C) ≤ respEnergy κ (fun y => q y + q' y) u by
    rw [div_le_iff₀ hC1] at h; linarith
  refine le_ciInf fun v => ?_
  have i1 := integrable_weight_sub_sq hqm hq0 hqF hum hqu v
  have i2 := integrable_weight_sub_sq hq'm hq'0 hq'F hum hq'u v
  have i3 : Integrable fun y => q' y * toL2 v y ^ 2 :=
    (hq'F.1 v v).congr (Eventually.of_forall fun y => by simp only; ring)
  have key : ∀ a b : ℝ, a ^ 2 / (1 + C) - b ^ 2 / C ≤ (a - b) ^ 2 := by
    intro a b
    rw [div_sub_div _ _ hC1.ne' hC.ne', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (C * a - (1 + C) * b)]
  have i4 : Integrable fun y => q' y * u y ^ 2 / (1 + C) - q' y * toL2 v y ^ 2 / C :=
    (hq'u.div_const _).sub (i3.div_const _)
  have h1 : X / (1 + C) - (∫ y, q' y * toL2 v y ^ 2) / C ≤
      ∫ y, q' y * (u y - toL2 v y) ^ 2 := by
    rw [← integral_div, ← integral_div, ← integral_sub (hq'u.div_const _) (i3.div_const _)]
    refine integral_mono i4 i2 fun y => ?_
    have h := mul_le_mul_of_nonneg_left (key (u y) (toL2 v y)) (hq'0 y)
    simp only
    calc q' y * u y ^ 2 / (1 + C) - q' y * toL2 v y ^ 2 / C =
        q' y * (u y ^ 2 / (1 + C) - toL2 v y ^ 2 / C) := by ring
      _ ≤ _ := h
  have h2 : ∫ y, q' y * (u y - toL2 v y) ^ 2 ≤ ∫ y, (q y + q' y) * (u y - toL2 v y) ^ 2 := by
    refine integral_mono i2 ((i1.add i2).congr (Eventually.of_forall fun y => by
      simp only [Pi.add_apply]; ring)) fun y => ?_
    simp only
    nlinarith [mul_nonneg (hq0 y) (sq_nonneg (u y - toL2 v y))]
  have h3 : (∫ y, q' y * toL2 v y ^ 2) / C ≤ innerU κ v v := by
    rw [div_le_iff₀ hC]; linarith [hG v]
  linarith

/-- `E_{k,q}(u) ≤ 2 E_{κ,q}(u)` for `k² ≤ 2κ²`. -/
theorem respEnergy_le_two_mul {k : ℝ} (hkκ : k ^ 2 ≤ 2 * κ ^ 2) {q : Plane → ℝ}
    (hq0 : ∀ y, 0 ≤ q y) (u : Plane → ℝ) : respEnergy k q u ≤ 2 * respEnergy κ q u := by
  suffices h : respEnergy k q u / 2 ≤ respEnergy κ q u by linarith
  refine le_ciInf fun v => ?_
  rw [div_le_iff₀ two_pos]
  refine (respEnergy_le hq0 u v).trans ?_
  rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self]
  have h0 : 0 ≤ ∫ y, q y * (u y - toL2 v y) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hq0 y) (sq_nonneg _)
  have h1 := sq_nonneg ‖grad v‖
  have h2 : k ^ 2 * ‖toL2 v‖ ^ 2 ≤ 2 * κ ^ 2 * ‖toL2 v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hkκ (sq_nonneg _)
  nlinarith

/-- `g L₁^{1/p} ≤ max(C, 1)` for `0 < g ≤ 1` and `L₁ ≤ C/g`. -/
theorem mul_L1_rpow_le {g CL : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hL : L1 g ≤ CL / g) :
    g * L1 g ^ (1 / p g) ≤ max CL 1 := by
  have hL0 : 0 ≤ L1 g := ENNReal.toReal_nonneg
  have hp : 0 < 1 / p g := by have := LTFixedRank.Exps.p_pos hg; positivity
  have hp1 : 1 / p g ≤ 1 := by
    rw [div_le_one (LTFixedRank.Exps.p_pos hg)]
    simp only [LTFixedRank.Exps.p]; linarith
  rcases le_or_gt (L1 g) 1 with h1 | h1
  · have h2 : L1 g ^ (1 / p g) ≤ 1 := Real.rpow_le_one hL0 h1 hp.le
    have h3 : g * L1 g ^ (1 / p g) ≤ g * 1 := mul_le_mul_of_nonneg_left h2 hg.le
    exact (h3.trans (by linarith)).trans (le_max_right _ _)
  · have h2 : L1 g ^ (1 / p g) ≤ L1 g := by
      have := Real.rpow_le_rpow_of_exponent_le h1.le hp1
      simpa using this
    have h5 : g * L1 g ≤ CL := by rw [le_div_iff₀ hg] at hL; linarith
    exact ((mul_le_mul_of_nonneg_left h2 hg.le).trans h5).trans (le_max_left _ _)

end GainCore

/-- **(gain)**, comparison of the energies (paper, lines 1364–1371), for sites with poles `p_j`,
centers `x_j` and cores `C_j` with the core bounds, pairwise separated by
`max(p_j, p_j')|x_j − x_j'| ≥ S₀`: for `0 ≤ d ≤ 1/10`, a band `κ` in which `i` is active
(`|log(p_i/κ)| ≤ 2d`) and a field `u` with the pole field bounds of the site `i`,
`A⁻¹(e_i + g Σ L(v_ij)²) ≤ e_{iℓ} ≤ A(e_i + g Σ L(v_ij)²)`, where `e_{iℓ} = E_κ(u)` for the fast
sites of the band, `e_i = E_{p_i}(u)` for the sites with `p_j > e^{4d}p_i`, and the sum is over the
fast sites of the band with `s_ij ≤ 4d`. The constant `A` depends only on `c₁, C₁, M`. -/
theorem gain_core : ∀ c₁ C₁ R₀ M : ℝ, 0 < c₁ → 0 < C₁ → 0 < M → ∃ A S₀ : ℝ, 1 ≤ A ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (pl : ι → ℝ) (x : ι → Plane)
      (C : ι → Plane → ℝ), (∀ j, CoreBounds g M (pl j) (x j) (C j)) →
      (∀ j j', j ≠ j' → S₀ ≤ max (pl j) (pl j') * dist (x j) (x j')) →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 10 → ∀ κ : ℝ, 0 < κ → ∀ i : ι, |Real.log (pl i / κ)| ≤ 2 * d →
      ∀ u : Plane → ℝ, PoleFieldBounds c₁ C₁ R₀ (pl i) (x i) u →
        A⁻¹ * (respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) u +
            gainSum g d κ pl x i) ≤ respEnergy κ (fastWeight g C (bandFastSet d κ pl)) u ∧
          respEnergy κ (fastWeight g C (bandFastSet d κ pl)) u ≤
            A * (respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) u +
              gainSum g d κ pl x i) := by
  intro c₁ C₁ R₀ M hc₁ hC₁ hM
  obtain ⟨K, hK, hG1⟩ := sum_integral_mul_sq_le.{0}
  obtain ⟨CL, hCL, hL1⟩ := LTFixedRank.L1_upper
  set CT : ℝ := K * M * max CL 1 with hCTdef
  have hCT : 0 < CT := by positivity
  set A : ℝ := 2 * (1 + 2 * CT) + 8 * C₁ ^ 2 + 2 + 4 * (1 + CT) / c₁ ^ 2 with hAdef
  have hB1 : 0 ≤ 8 * C₁ ^ 2 := by positivity
  have hB2 : 0 ≤ 4 * (1 + CT) / c₁ ^ 2 := by positivity
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith
  refine ⟨A, 2 * |R₀| + 6, hA1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ pl x C hC hsep d hd0 hd1 κ hκ i hi u hu
  have hpl : ∀ j, 0 < pl j := fun j => (hC j).pos
  have hpi := hpl i
  set T := (bandFastSet d κ pl).filter (fun j => sgap pl i j ≤ 4 * d) with hTdef
  have hT : ∀ j, j ∈ T ↔ j ∈ bandFastSet d κ pl ∧ sgap pl i j ≤ 4 * d :=
    fun j => Finset.mem_filter
  have hgain : gainSum g d κ pl x i = g * ∑ j ∈ T, Lfun (vdist pl x i j) ^ 2 := by
    unfold gainSum
    congr 2
  have hcomp : ∀ j ∈ T, pl i < pl j ∧ pl j ≤ Real.exp (4 * d) * pl i ∧ κ < pl j ∧
      pl j ≤ 2 * κ ∧ pl j ≤ 2 * pl i := fun j hj =>
    comparable_bounds hpl hκ hd0 hd1 hi ((hT j).1 hj).1 ((hT j).1 hj).2
  set S := selfFastSet d pl i
  set qS := fastWeight g C S with hqSdef
  set qT := fastWeight g C T with hqTdef
  have hqB : fastWeight g C (bandFastSet d κ pl) = fun y => qS y + qT y :=
    funext fun y => fastWeight_band_eq hpl hκ hd0 hd1 hi hT g C y
  have hqS0 : ∀ y, 0 ≤ qS y := fastWeight_nonneg hg0.le hC S
  have hqT0 : ∀ y, 0 ≤ qT y := fastWeight_nonneg hg0.le hC T
  have hqSm : Measurable qS := measurable_fastWeight hC S
  have hqTm : Measurable qT := measurable_fastWeight hC T
  have hqSF : FormBounded qS := formBounded_fastWeight hg0 hC S
  have hqTF : FormBounded qT := formBounded_fastWeight hg0 hC T
  obtain ⟨Bu, hBu⟩ := hu.bdd
  have hum := hu.aestronglyMeasurable
  have hu2 : ∀ᵐ y ∂volume, ‖u y ^ 2‖ ≤ Bu ^ 2 := Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBu y) 2
  have hqSu : Integrable fun y => qS y * u y ^ 2 :=
    (integrable_fastWeight hC S).mul_bdd (hum.pow 2) hu2
  have hqTu : Integrable fun y => qT y * u y ^ 2 :=
    (integrable_fastWeight hC T).mul_bdd (hum.pow 2) hu2
  have hsepT : ∀ j ∈ T, 2 * |R₀| + 6 ≤ pl j * dist (x j) (x i) := by
    intro j hj
    have hij := (hcomp j hj).1
    have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have h := hsep i j hne
    rwa [max_eq_right hij.le, dist_comm] at h
  -- the form bound of the comparable sites
  have hG : ∀ v : H1, ∫ y, qT y * toL2 v y ^ 2 ≤ CT * innerU κ v v := by
    intro v
    have hint : ∀ j ∈ T, Integrable fun y => dens (C j) y * toL2 v y ^ 2 := fun j _ =>
      ((LTFixedRank.formBounded_of_memLp hg0 (hC j).measurable_dens
        ((hC j).memLp_dens hg0)).1 v v).congr (Eventually.of_forall fun y => by simp only; ring)
    have hsum := hG1 g hg0 T pl x (fun j => dens (C j)) κ M hκ hM.le
      (fun j hj => ⟨hpl j, (hcomp j hj).2.2.2.1⟩) (fun j _ => (hC j).measurable_dens)
      (fun j _ => (hC j).dens_nonneg)
      (fun j hj y hy => by
        have hCy : C j y ≠ 0 := fun h => hy (dens_eq_zero h)
        refine ((hC j).supp y hCy).trans ?_
        have := (hcomp j hj).2.2.1
        exact one_div_le_one_div_of_le (by positivity) (by linarith))
      (fun j _ => by rw [← (hC j).dens_rescale]; exact (hC j).eLpNorm_le)
      (fun j hj j' hj' hne => by
        have h := hsep j j' hne
        have h1 : max (pl j) (pl j') ≤ 2 * κ :=
          max_le (hcomp j hj).2.2.2.1 (hcomp j' hj').2.2.2.1
        have h2 : 2 * |R₀| + 6 ≤ 2 * κ * dist (x j) (x j') :=
          h.trans (mul_le_mul_of_nonneg_right h1 dist_nonneg)
        rw [div_le_iff₀ hκ]
        linarith [abs_nonneg R₀])
      v
    rw [integral_fastWeight_mul T hint]
    have hgL := mul_L1_rpow_le hg0 hg1 (hL1 g hg0 hg1)
    have hV0 : 0 ≤ innerU κ v v := innerU_self_nonneg κ v
    calc g * ∑ j ∈ T, ∫ y, dens (C j) y * toL2 v y ^ 2
        ≤ g * (K * M * L1 g ^ (1 / p g) * innerU κ v v) :=
          mul_le_mul_of_nonneg_left hsum hg0.le
      _ = K * M * (g * L1 g ^ (1 / p g)) * innerU κ v v := by ring
      _ ≤ K * M * max CL 1 * innerU κ v v := by gcongr
  -- the pole field on the comparable cores
  have hG2 : c₁ ^ 2 / 4 * gainSum g d κ pl x i ≤ ∫ y, qT y * u y ^ 2 ∧
      ∫ y, qT y * u y ^ 2 ≤ 4 * C₁ ^ 2 * gainSum g d κ pl x i := by
    have hint : ∀ j ∈ T, Integrable fun y => dens (C j) y * u y ^ 2 := fun j _ =>
      (hC j).integrable_dens.mul_bdd (hum.pow 2) hu2
    rw [integral_fastWeight_mul T hint, hgain]
    have hj : ∀ j ∈ T, (c₁ / 2 * Lfun (vdist pl x i j)) ^ 2 ≤ ∫ y, dens (C j) y * u y ^ 2 ∧
        ∫ y, dens (C j) y * u y ^ 2 ≤ (2 * C₁ * Lfun (vdist pl x i j)) ^ 2 := by
      intro j hj
      have hb : ∀ y, dens (C j) y * (c₁ / 2 * Lfun (vdist pl x i j)) ^ 2 ≤
            dens (C j) y * u y ^ 2 ∧
          dens (C j) y * u y ^ 2 ≤ dens (C j) y * (2 * C₁ * Lfun (vdist pl x i j)) ^ 2 := by
        intro y
        by_cases hy : C j y = 0
        · simp [dens_eq_zero hy]
        obtain ⟨h1, h2⟩ := pole_on_comparable_core hu hc₁ hC₁ hpi (hcomp j hj).1
          (hcomp j hj).2.2.2.2 (hsepT j hj) ((hC j).supp y hy)
        have hL0 : 0 ≤ c₁ / 2 * Lfun (vdist pl x i j) :=
          mul_nonneg (by positivity) (Lfun_pos (mul_nonneg (le_min hpi.le (hpl j).le)
            dist_nonneg : 0 ≤ vdist pl x i j)).le
        refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 h1 2)
          ((hC j).dens_nonneg y), ?_⟩
        refine mul_le_mul_of_nonneg_left ?_ ((hC j).dens_nonneg y)
        rw [← sq_abs (u y)]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have e : ∀ c : ℝ, ∫ y, dens (C j) y * c = c := fun c => by
        rw [integral_mul_const, (hC j).integral_dens, one_mul]
      refine ⟨?_, ?_⟩
      · rw [← e ((c₁ / 2 * Lfun (vdist pl x i j)) ^ 2)]
        exact integral_mono ((hC j).integrable_dens.mul_const _) (hint j hj) fun y => (hb y).1
      · rw [← e ((2 * C₁ * Lfun (vdist pl x i j)) ^ 2)]
        exact integral_mono (hint j hj) ((hC j).integrable_dens.mul_const _) fun y => (hb y).2
    constructor
    · calc c₁ ^ 2 / 4 * (g * ∑ j ∈ T, Lfun (vdist pl x i j) ^ 2)
          = g * ∑ j ∈ T, (c₁ / 2 * Lfun (vdist pl x i j)) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ g * ∑ j ∈ T, ∫ y, dens (C j) y * u y ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hjT => (hj j hjT).1) hg0.le
    · calc g * ∑ j ∈ T, ∫ y, dens (C j) y * u y ^ 2
          ≤ g * ∑ j ∈ T, (2 * C₁ * Lfun (vdist pl x i j)) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hjT => (hj j hjT).2) hg0.le
        _ = 4 * C₁ ^ 2 * (g * ∑ j ∈ T, Lfun (vdist pl x i j) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  -- the momenta `κ` and `p_i`
  have hmom : ∀ v : H1, innerU κ v v ≤ 2 * innerU (pl i) v v := by
    intro v
    have hκi : κ ^ 2 ≤ 2 * pl i ^ 2 := by
      refine sq_le_two_mul_sq_of_abs_log_le hκ hpi hd1 ?_
      rw [show κ / pl i = (pl i / κ)⁻¹ by rw [inv_div], Real.log_inv, abs_neg]
      exact hi
    rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self]
    have := mul_le_mul_of_nonneg_right hκi (sq_nonneg ‖toL2 v‖)
    nlinarith [sq_nonneg ‖grad v‖]
  have hiκ : pl i ^ 2 ≤ 2 * κ ^ 2 := sq_le_two_mul_sq_of_abs_log_le hpi hκ hd1 hi
  -- the energies
  have hEB : respEnergy κ (fastWeight g C (bandFastSet d κ pl)) u =
      respEnergy κ (fun y => qS y + qT y) u := by rw [hqB]
  rw [hEB]
  have hq0 : ∀ y, 0 ≤ qS y + qT y := fun y => add_nonneg (hqS0 y) (hqT0 y)
  have hG0 : 0 ≤ gainSum g d κ pl x i := by
    rw [hgain]; exact mul_nonneg hg0.le (Finset.sum_nonneg fun j _ => sq_nonneg _)
  set ES := respEnergy (pl i) qS u with hESdef
  set EB := respEnergy κ (fun y => qS y + qT y) u with hEBdef
  set G := gainSum g d κ pl x i with hGdef
  have hES0 : 0 ≤ ES := respEnergy_nonneg hqS0 u
  have hEB0 : 0 ≤ EB := respEnergy_nonneg hq0 u
  have hup : EB ≤ 2 * (1 + 2 * CT) * ES + 2 * ∫ y, qT y * u y ^ 2 :=
    respEnergy_add_le hqS0 hqSm hqSF hqT0 hqTm hqTF hum hqSu hqTu hCT.le hG hmom
  have hlo1 : ES ≤ 2 * EB := by
    have h1 : ES ≤ 2 * respEnergy κ qS u := respEnergy_le_two_mul hiκ hqS0 u
    have h2 : respEnergy κ qS u ≤ EB := by
      have hm : Measurable fun y => qS y + qT y := hqSm.add hqTm
      have hF : FormBounded fun y => qS y + qT y := by
        rw [← hqB]; exact formBounded_fastWeight hg0 hC _
      have hi' : Integrable fun y => (qS y + qT y) * u y ^ 2 :=
        (hqSu.add hqTu).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
      exact respEnergy_mono_weight hqS0 (fun y => le_add_of_nonneg_right (hqT0 y)) hm hF hum hi'
    linarith
  have hlo2 : ∫ y, qT y * u y ^ 2 ≤ (1 + CT) * EB :=
    integral_mul_sq_le_respEnergy hqS0 hqSm hqSF hqT0 hqTm hqTF hum hqSu hqTu hCT hG
  have hA0 : 0 < A := by linarith
  constructor
  · rw [inv_mul_le_iff₀ hA0]
    have hGle : G ≤ 4 * (1 + CT) / c₁ ^ 2 * EB := by
      have h := hG2.1.trans hlo2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h1 : 0 ≤ 2 * (1 + 2 * CT) * EB := by positivity
    have h2 : 0 ≤ 8 * C₁ ^ 2 * EB := by positivity
    rw [hAdef]
    nlinarith
  · have h1 : 0 ≤ (A - 2 * (1 + 2 * CT)) * ES := mul_nonneg (by rw [hAdef]; linarith) hES0
    have h2 : 0 ≤ (A - 8 * C₁ ^ 2) * G := mul_nonneg (by rw [hAdef]; linarith) hG0
    have h3 := hG2.2
    nlinarith

/-- **(gain)**, the individual witness (paper, lines 1366 and 1372–1373), for sites with the core
bounds: if `p_j > e^{4d} p_i` and `u` has the pole field bounds of the site `i`, then
`e_i ≥ c' L(v_ij)²/(g⁻¹ + s_ij)`, with `c'` depending only on `c₁` and `M`. -/
theorem gain_witness_core : ∀ c₁ C₁ R₀ M : ℝ, 0 < c₁ → 0 < M → ∃ c' : ℝ, 0 < c' ∧
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (pl : ι → ℝ) (x : ι → Plane)
      (C : ι → Plane → ℝ), (∀ j, CoreBounds g M (pl j) (x j) (C j)) →
      ∀ d : ℝ, 0 ≤ d → ∀ i j : ι, Real.exp (4 * d) * pl i < pl j →
      ∀ u : Plane → ℝ, PoleFieldBounds c₁ C₁ R₀ (pl i) (x i) u →
        c' * Lfun (vdist pl x i j) ^ 2 / (g⁻¹ + sgap pl i j) ≤
          respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) u := by
  intro c₁ C₁ R₀ M hc₁ hM
  obtain ⟨K, hK, hrow⟩ := lintegral_freeKernel_le
  set A₀ : ℝ := (2 * M * K + 2) / (2 * Real.pi) with hA₀def
  have hA₀ : 0 < A₀ := by positivity
  refine ⟨c₁ ^ 2 / (4 * (1 + A₀)), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ pl x C hC d hd i j hij u hu
  have hpi := (hC i).pos
  have hpj := (hC j).pos
  have hij' : pl i < pl j :=
    lt_of_le_of_lt (le_mul_of_one_le_left hpi.le (Real.one_le_exp (by positivity))) hij
  set S := selfFastSet d pl i
  have hjS : j ∈ S := by simp [S, selfFastSet, hij]
  set μ := dens (C j) with hμdef
  have hμ0 : ∀ y, 0 ≤ μ y := (hC j).dens_nonneg
  have hμm : Measurable μ := (hC j).measurable_dens
  have hμi : Integrable μ := (hC j).integrable_dens
  have hμ1 : ∫ y, μ y = 1 := (hC j).integral_dens
  have hμp : MemLp μ (ENNReal.ofReal (1 + g)) := (hC j).memLp_dens hg0
  have hμF : FormBounded μ := LTFixedRank.formBounded_of_memLp hg0 hμm hμp
  set q := fastWeight g C S
  have hq0 : ∀ y, 0 ≤ q y := fastWeight_nonneg hg0.le hC S
  have hqm : Measurable q := measurable_fastWeight hC S
  have hqF : FormBounded q := formBounded_fastWeight hg0 hC S
  have hqi : Integrable q := integrable_fastWeight hC S
  obtain ⟨Bu, hBu⟩ := hu.bdd
  have hum := hu.aestronglyMeasurable
  have hu2 : ∀ᵐ y ∂volume, ‖u y ^ 2‖ ≤ Bu ^ 2 := Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBu y) 2
  have hqu : Integrable fun y => q y * u y ^ 2 := hqi.mul_bdd (hum.pow 2) hu2
  have hμu : Integrable fun y => μ y * u y :=
    hμi.mul_bdd hum (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hBu y)
  have hμu2 : Integrable fun y => μ y * u y ^ 2 := hμi.mul_bdd (hum.pow 2) hu2
  have hs0 : 0 ≤ Real.log (pl j / pl i) := Real.log_nonneg ((one_le_div hpi).2 hij'.le)
  have hsg : sgap pl i j = Real.log (pl j / pl i) := by
    unfold sgap
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hpj).2 hij'.le)),
      ← Real.log_inv, inv_div]
  -- the dual bound with `N = (2π)⁻¹ (M K Q + s + 2)`
  set N : ℝ := (2 * Real.pi)⁻¹ * (M * (K * Q g) + Real.log (pl j / pl i) + 2) with hNdef
  have hN0 : 0 < N := by
    have hQ0 := LTFixedRank.Exps.Q_pos hg0
    have h0 : 0 ≤ M * (K * Q g) := by positivity
    exact mul_pos (by positivity) (by linarith)
  have hrow' := hrow g hg0 (pl i) (pl j) M hpi hij'.le hM.le (x j) μ hμm hμ0
    (hC j).lintegral_dens.le (by rw [← (hC j).dens_rescale]; exact (hC j).eLpNorm_le)
  have hdual : ∀ v : H1, (∫ y, μ y * toL2 v y) ^ 2 ≤ N * innerU (pl i) v v := by
    intro v
    have h := sq_integral_le_of_row hg0 hpi hμm hμ0 hμp hμi hN0.le hrow' v
    rwa [hμ1, mul_one] at h
  have hNle : N ≤ A₀ * (g⁻¹ + sgap pl i j) := by
    rw [hsg]
    have hQ : Q g ≤ 2 * g⁻¹ := by
      simp only [LTFixedRank.Exps.Q]
      rw [div_le_iff₀ hg0, mul_assoc, inv_mul_cancel₀ hg0.ne']
      linarith
    have hg1' : (1 : ℝ) ≤ g⁻¹ := one_le_inv_iff₀.2 ⟨hg0, hg1⟩
    have hMK : M * (K * Q g) ≤ 2 * M * K * g⁻¹ := by
      have h := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ M * K)
      nlinarith
    have hπ : 0 < 2 * Real.pi := by positivity
    have e1 : N = (M * (K * Q g) + Real.log (pl j / pl i) + 2) / (2 * Real.pi) := by
      rw [hNdef, inv_mul_eq_div]
    have e2 : A₀ * (g⁻¹ + Real.log (pl j / pl i)) =
        (2 * M * K + 2) * (g⁻¹ + Real.log (pl j / pl i)) / (2 * Real.pi) := by
      rw [hA₀def, div_mul_eq_mul_div]
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    nlinarith [mul_nonneg (by positivity : 0 ≤ M * K) hs0]
  -- the pole field on the core `C_j`: `∫ μ u ≥ (c₁/2) L(v_ij)`
  set L := Lfun (vdist pl x i j)
  have hv0 : 0 ≤ vdist pl x i j := mul_nonneg (le_min hpi.le hpj.le) dist_nonneg
  have hL0 : 0 < L := Lfun_pos hv0
  set a := ∫ y, μ y * u y
  have ha : c₁ / 2 * L ≤ a := by
    have hpt : ∀ y, μ y * (c₁ / 2 * L) ≤ μ y * u y := by
      intro y
      by_cases hy : C j y = 0
      · simp [μ, dens_eq_zero hy]
      refine mul_le_mul_of_nonneg_left ?_ (hμ0 y)
      have hd1 := (hC j).supp y hy
      have hv : pl i * dist y (x i) ≤ vdist pl x i j + 1 / 100 := by
        have hmin : min (pl i) (pl j) = pl i := min_eq_left hij'.le
        unfold vdist
        rw [hmin]
        have htri : dist y (x i) ≤ dist y (x j) + dist (x i) (x j) := by
          calc dist y (x i) ≤ dist y (x j) + dist (x j) (x i) := dist_triangle _ _ _
            _ = _ := by rw [dist_comm (x j)]
        have h1 : pl i * dist y (x j) ≤ 1 / 100 := by
          calc pl i * dist y (x j) ≤ pl j * (1 / (100 * pl j)) :=
                mul_le_mul hij'.le hd1 dist_nonneg hpj.le
            _ = 1 / 100 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left htri hpi.le]
      calc c₁ / 2 * L = c₁ * (L / 2) := by ring
        _ ≤ c₁ * Lfun (vdist pl x i j + 1 / 100) :=
            mul_le_mul_of_nonneg_left (half_Lfun_le_add hv0 (by norm_num) (by norm_num)) hc₁.le
        _ ≤ c₁ * Lfun (pl i * dist y (x i)) :=
            mul_le_mul_of_nonneg_left (Lfun_le_of_le (by positivity) hv) hc₁.le
        _ ≤ u y := hu.ge y
    calc c₁ / 2 * L = ∫ y, μ y * (c₁ / 2 * L) := by rw [integral_mul_const, hμ1, one_mul]
      _ ≤ a := integral_mono (hμi.mul_const _) hμu hpt
  have ha0 : 0 ≤ a := (by positivity : (0 : ℝ) ≤ c₁ / 2 * L).trans ha
  -- the energy: `E ≥ g a² / (1 + g N)`
  have hE : g * a ^ 2 / (1 + g * N) ≤ respEnergy (pl i) q u := by
    refine le_ciInf fun v => ?_
    set b := ∫ y, μ y * toL2 v y
    set V := innerU (pl i) v v
    have hV0 : 0 ≤ V := innerU_self_nonneg _ v
    have hbV : b ^ 2 ≤ N * V := hdual v
    have hμv : Integrable fun y => μ y * toL2 v y := by
      have h := integrable_weight_mul (u := fun _ => (1 : ℝ)) hμm hμ0 hμF
        aestronglyMeasurable_const (by simpa using hμi) v
      exact h.congr (Eventually.of_forall fun y => by simp)
    have i1 : Integrable fun y => μ y * (u y - toL2 v y) :=
      (hμu.sub hμv).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
    have i2 : Integrable fun y => μ y * (u y - toL2 v y) ^ 2 :=
      integrable_weight_sub_sq hμm hμ0 hμF hum hμu2 v
    have i3 : Integrable fun y => q y * (u y - toL2 v y) ^ 2 :=
      integrable_weight_sub_sq hqm hq0 hqF hum hqu v
    have i4 : Integrable fun y => g * (μ y * (u y - toL2 v y) ^ 2) := i2.const_mul g
    have h1 : g * ∫ y, μ y * (u y - toL2 v y) ^ 2 ≤ ∫ y, q y * (u y - toL2 v y) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono i4 i3 fun y => ?_
      simp only
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_dens_le_fastWeight hg0.le hC hjS y) (sq_nonneg _)
    have h2 : (a - b) ^ 2 ≤ ∫ y, μ y * (u y - toL2 v y) ^ 2 := by
      have e : ∫ y, μ y * (u y - toL2 v y) = a - b := by
        rw [← integral_sub hμu hμv]
        congr 1
        funext y
        ring
      rw [← e]
      exact sq_integral_le_integral_sq hμ0 hμi hμ1 i1 i2
    have h3 : V + g * (a - b) ^ 2 ≤ V + ∫ y, q y * (u y - toL2 v y) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 hg0.le
      linarith
    refine le_trans ?_ h3
    rw [div_le_iff₀ (by positivity)]
    have f1 : b ^ 2 * (1 + g * N) ≤ N * V * (1 + g * N) :=
      mul_le_mul_of_nonneg_right hbV (by positivity)
    have f2 : 0 ≤ ((1 + g * N) * b - g * N * a) ^ 2 := sq_nonneg _
    have key : 0 ≤ N * ((V + g * (a - b) ^ 2) * (1 + g * N) - g * a ^ 2) := by
      nlinarith [f1, f2]
    have := (mul_nonneg_iff_of_pos_left hN0).1 key
    linarith
  -- the constants
  have hsg0 : 0 ≤ sgap pl i j := abs_nonneg _
  have hden : 1 + g * N ≤ (1 + A₀) * (g * (g⁻¹ + sgap pl i j)) := by
    have h := mul_le_mul_of_nonneg_left hNle hg0.le
    have e : g * (g⁻¹ + sgap pl i j) = 1 + g * sgap pl i j := by
      rw [mul_add, mul_inv_cancel₀ hg0.ne']
    rw [e]
    have e' : g * (A₀ * (g⁻¹ + sgap pl i j)) = A₀ * (1 + g * sgap pl i j) := by
      rw [← e]; ring
    rw [e'] at h
    nlinarith [mul_nonneg hg0.le hsg0]
  have hgs : 0 < g⁻¹ + sgap pl i j := by positivity
  calc c₁ ^ 2 / (4 * (1 + A₀)) * L ^ 2 / (g⁻¹ + sgap pl i j)
      = g * (c₁ / 2 * L) ^ 2 / ((1 + A₀) * (g * (g⁻¹ + sgap pl i j))) := by
        field_simp
        ring
    _ ≤ g * a ^ 2 / (1 + g * N) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2) hg0.le)
          (by positivity) hden
    _ ≤ respEnergy (pl i) q u := hE

/-! ### The energies of a configuration -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- The fast set `{j : p_j > e^{4d} p_i}`, `d = d₀'`, of the energy `e_i` (paper, line 1363). -/
def selfFast (i : ι) : Finset ι := selfFastSet (Scales.d₀' g) (cfg.pl g) i

/-- `e_{iℓ} = E_κ(u)` for the pole field `u = u_i^*` in the band `κ` (paper, line 1361): the
response energy at momentum `κ` against the cores of all fast sites of the band. -/
def respBand (κ : ℝ) (u : Plane → ℝ) : ℝ :=
  respEnergy κ (fastWeight g (cfg.C g) (cfg.fast g κ)) u

/-- `e_i = E_{p_i}(u)` for the pole field `u = u_i^*` (paper, lines 1362–1363): the response
energy at momentum `p_i` against the cores of the sites with `p_j > e^{4d} p_i`. -/
def respSelf (i : ι) (u : Plane → ℝ) : ℝ :=
  respEnergy (cfg.pl g i) (fastWeight g (cfg.C g) (cfg.selfFast g i)) u

open Classical in
/-- The comparable-site term `g Σ L(v_ij)²` of (gain) in the band `κ`, over the fast sites of
the band with `s_ij ≤ 4d` (paper, line 1365). -/
def gainSum (κ : ℝ) (i : ι) : ℝ :=
  g * ∑ j ∈ (cfg.fast g κ).filter (fun j => sgap (cfg.pl g) i j ≤ 4 * Scales.d₀' g),
    Lfun (vdist (cfg.pl g) cfg.x i j) ^ 2

/-- The fast sites of the band are those of `bandFastSet`. -/
theorem fast_eq_bandFastSet (κ : ℝ) :
    cfg.fast g κ = bandFastSet (Scales.d₀' g) κ (cfg.pl g) := by
  unfold Config.fast bandFastSet Config.IsFast Config.mark
  rfl

omit [Fintype ι] cfg g in
/-- For small `g` the cores of a configuration have the core bounds with their actual poles
(`|log(p_i/t_i)| ≤ e^{-cJ} ≤ 1/10` and `coreBounds_of_template`), with an absolute `M`. -/
theorem eventually_coreBounds : ∃ M : ℝ, 0 < M ∧ ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ j, CoreBounds g M (cfg.pl g j) (cfg.x j) (cfg.C g j) := by
  obtain ⟨M, hM, hcore⟩ := coreBounds_of_template
  refine ⟨M, hM, fun c β ν c₀ hc hβ hν hν2 => ?_⟩
  have hJ : ∀ᶠ g in 𝓝[>] 0, Real.log 10 / c ≤ Scales.J g :=
    Scales.tendsto_J.eventually_ge_atTop _
  filter_upwards [hcore β ν hβ hν hν2, hJ, self_mem_nhdsWithin] with g hcg hJg hg
  intro ι _ cfg hb hh j
  refine hcg (cfg.pl g j) (cfg.t j) (cfg.x j) (cfg.C g j) (hb.t_pos j) (cfg.measurable_C g hb j)
    (cfg.C_nonneg g j) (hh.template j) (Config.pl_pos hg hb hh j) ((hh.pole_close j).trans ?_)
  have h1 : Real.log 10 ≤ c * Scales.J g := by
    have h := mul_le_mul_of_nonneg_left hJg hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at h
  have h10 : Real.exp (-(c * Scales.J g)) ≤ Real.exp (-Real.log 10) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg (Real.log 10), Real.exp_log (by norm_num)] at h10
  exact h10.trans (by norm_num)

/-- **(gain)**, comparison of the energies (paper, lines 1364–1371), for a configuration: for
`i` active in the band `κ` and a field `u` with the pole field bounds of the site `i`,
`A⁻¹(e_i + g Σ L(v_ij)²) ≤ e_{iℓ} ≤ A(e_i + g Σ L(v_ij)²)`, the sum over the fast sites of the
band with `s_ij ≤ 4d`. The constant `A` depends only on `c₁, C₁` (not on `c, β, ν, c₀`). -/
theorem gain : ∀ c₁ C₁ R₀ : ℝ, 0 < c₁ → 0 < C₁ → ∃ A : ℝ, 1 ≤ A ∧
    ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ κ : ℝ, 0 < κ → ∀ i ∈ cfg.active g κ, ∀ u : Plane → ℝ,
        PoleFieldBounds c₁ C₁ R₀ (cfg.pl g i) (cfg.x i) u →
        A⁻¹ * (cfg.respSelf g i u + cfg.gainSum g κ i) ≤ cfg.respBand g κ u ∧
          cfg.respBand g κ u ≤ A * (cfg.respSelf g i u + cfg.gainSum g κ i) := by
  intro c₁ C₁ R₀ hc₁ hC₁
  obtain ⟨M, hM, hcfg⟩ := eventually_coreBounds
  obtain ⟨A, S₀, hA1, hcore⟩ := gain_core c₁ C₁ R₀ M hc₁ hC₁ hM
  refine ⟨A, hA1, fun c β ν c₀ hc hβ hν hν2 => ?_⟩
  have hd : ∀ᶠ g in 𝓝[>] 0, Scales.d₀' g ≤ 1 / 10 := by
    have h : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (30 / 1000) (Or.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h.eventually (ge_mem_nhds (by norm_num))
  have hK : ∀ᶠ g in 𝓝[>] 0, S₀ * Real.exp 1 ≤ Scales.K g :=
    Scales.tendsto_K.eventually_ge_atTop _
  filter_upwards [hcfg c β ν c₀ hc hβ hν hν2, hcore, hd, hK, self_mem_nhdsWithin] with
    g hcg hcg' hdg hKg hg
  intro ι _ cfg hb hh κ hκ i hi u hu
  -- `p_j ≥ e^{-1} t_j` from `|log(p_j/t_j)| ≤ e^{-cJ} ≤ 1`
  have hpt : ∀ j, cfg.t j * Real.exp (-1) ≤ cfg.pl g j := by
    intro j
    have htp := hb.t_pos j
    have hpp := cfg.pl_pos hg hb hh j
    have h1 : Real.exp (-(c * Scales.J g)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (Scales.J_pos hg).le))
    have h2 : -1 ≤ Real.log (cfg.pl g j / cfg.t j) := by
      have := neg_abs_le (Real.log (cfg.pl g j / cfg.t j))
      linarith [hh.pole_close j]
    have h3 : Real.exp (-1) ≤ cfg.pl g j / cfg.t j :=
      calc Real.exp (-1) ≤ Real.exp (Real.log (cfg.pl g j / cfg.t j)) := Real.exp_le_exp.2 h2
        _ = cfg.pl g j / cfg.t j := Real.exp_log (div_pos hpp htp)
    rwa [le_div_iff₀ htp, mul_comm] at h3
  have hS₀ : S₀ ≤ Real.exp (-1) * Scales.K g :=
    calc S₀ = Real.exp (-1) * (S₀ * Real.exp 1) := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (-1) * Scales.K g := mul_le_mul_of_nonneg_left hKg (Real.exp_pos _).le
  -- separation `max(p_j, p_j')|x_j − x_j'| ≥ e^{-1} K ≥ S₀` from `max(t_j, t_j')|x_j − x_j'| ≥ K`
  have hsep1 : ∀ j j', j ≠ j' → cfg.t j ≤ cfg.t j' →
      S₀ ≤ cfg.pl g j' * dist (cfg.x j) (cfg.x j') := by
    intro j j' hjj' hle
    have h1 := hh.sep_center j j' hjj' hle
    rw [div_le_iff₀ (hb.t_pos j')] at h1
    calc S₀ ≤ Real.exp (-1) * Scales.K g := hS₀
      _ ≤ Real.exp (-1) * (dist (cfg.x j) (cfg.x j') * cfg.t j') :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = cfg.t j' * Real.exp (-1) * dist (cfg.x j) (cfg.x j') := by ring
      _ ≤ cfg.pl g j' * dist (cfg.x j) (cfg.x j') :=
          mul_le_mul_of_nonneg_right (hpt j') dist_nonneg
  have hsep : ∀ j j', j ≠ j' → S₀ ≤ max (cfg.pl g j) (cfg.pl g j') * dist (cfg.x j) (cfg.x j') := by
    intro j j' hjj'
    rcases le_total (cfg.t j) (cfg.t j') with hle | hle
    · exact (hsep1 j j' hjj' hle).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · have h := hsep1 j' j (Ne.symm hjj') hle
      rw [dist_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hact : |Real.log (cfg.pl g i / κ)| ≤ 2 * Scales.d₀' g := by
    simp only [Config.active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  have h := hcg' ι (cfg.pl g) cfg.x (cfg.C g) (hcg ι cfg hb hh) hsep (Scales.d₀' g)
    (Scales.d₀'_pos hg).le hdg κ hκ i hact u hu
  have e1 : cfg.respBand g κ u =
      respEnergy κ (fastWeight g (cfg.C g) (bandFastSet (Scales.d₀' g) κ (cfg.pl g))) u := by
    unfold respBand
    rw [fast_eq_bandFastSet]
  have e2 : cfg.gainSum g κ i =
      LTSmallExp.Comparison.gainSum g (Scales.d₀' g) κ (cfg.pl g) cfg.x i := by
    unfold Config.gainSum LTSmallExp.Comparison.gainSum
    rw [fast_eq_bandFastSet]
  rw [e1, e2]
  exact h

/-- **(gain)**, the individual witness (paper, lines 1366 and 1372–1373), for a configuration:
`e_i ≥ c' L(v_ij)²/(g⁻¹ + s_ij)` for `p_j > e^{4d} p_i` and a field `u` with the pole field
bounds of the site `i`; `c'` depends only on `c₁`. -/
theorem gain_witness : ∀ c₁ C₁ R₀ : ℝ, 0 < c₁ → ∃ c' : ℝ, 0 < c' ∧
    ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ i j : ι, Real.exp (4 * Scales.d₀' g) * cfg.pl g i < cfg.pl g j → ∀ u : Plane → ℝ,
        PoleFieldBounds c₁ C₁ R₀ (cfg.pl g i) (cfg.x i) u →
        c' * Lfun (vdist (cfg.pl g) cfg.x i j) ^ 2 / (g⁻¹ + sgap (cfg.pl g) i j) ≤
          cfg.respSelf g i u := by
  intro c₁ C₁ R₀ hc₁
  obtain ⟨M, hM, hcfg⟩ := eventually_coreBounds
  obtain ⟨c', hc', hw⟩ := gain_witness_core c₁ C₁ R₀ M hc₁ hM
  refine ⟨c', hc', fun c β ν c₀ hc hβ hν hν2 => ?_⟩
  filter_upwards [hcfg c β ν c₀ hc hβ hν hν2, hw, self_mem_nhdsWithin] with g hcg hwg hg
  intro ι _ cfg hb hh i j hij u hu
  exact hwg ι (cfg.pl g) cfg.x (cfg.C g) (hcg ι cfg hb hh) (Scales.d₀' g)
    (Scales.d₀'_pos hg).le i j hij u hu

end Config

/-! ### The pole field of a site vector -/

namespace SiteVector

variable {g : ℝ} {Y : Plane → ℝ} {ρ c C : ℝ}

/-- The pole field `u^* = u(log p)`, `p = pole Y`, of a site vector (paper, line 1247); it is real
by (F3), and this is its real part. -/
def poleField (sv : SiteVector g Y ρ c C) (y : Plane) : ℝ :=
  (sv.field ((Real.log (pole Y) : ℝ) : ℂ) y).re

end SiteVector

/-- The pole field of a site vector has the pole field bounds (paper, (F1) and (F3), lines
1243–1247), with threshold `R₀ = 20`: in units with `|log t| ≤ 1` the pole is at most
`e^{11/10} < 4`, so `p|y − x| ≥ 20` gives `|y − x| ≥ 5`. Boundedness: `|G_p(ξμ)| ≤ C‖G_p‖_Q‖μ‖_p`
by Hölder and (B1). -/
theorem SiteVector.poleField_bounds : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c C : ℝ, 0 < β → 0 < c →
    0 < C → ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ → |Real.log t| ≤ 1 →
      ∀ sv : SiteVector g (Cc + σ) ρ c C,
        PoleFieldBounds c₁ C₁ 20 (pole (Cc + σ)) x sv.poleField := by
  intro ρ hρ hρ1 β c C hβ hc hC
  obtain ⟨c', hc', hge⟩ := field_pole_ge ρ hρ hρ1 β c C hβ hc hC
  obtain ⟨C', hC', hfar⟩ := field_le_far ρ hρ hρ1 β c C hβ hc hC
  obtain ⟨CB, hCB, hB1⟩ := eLpNorm_dens_le
  obtain ⟨K, hK, hrow⟩ := lintegral_freeKernel_le
  refine ⟨c', C', hc', hC', fun ν hν hν2 => ?_⟩
  filter_upwards [hge ν hν hν2, hfar ν hν hν2, hB1 β hβ ν hν hν2, self_mem_nhdsWithin] with
    g hgeg hfarg hB1g hg
  intro t x Cc σ H hlogt sv
  have hg0 : 0 < g := hg
  have ht := H.t_pos
  have hp : 0 < pole (Cc + σ) := OneSiteGaps.pole_pos H hν2 hg0
  set z₀ : ℂ := ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) with hz₀
  have hexp : Complex.exp z₀ = (pole (Cc + σ) : ℂ) := by
    rw [hz₀, ← Complex.ofReal_exp, Real.exp_log hp]
  have hz₀ρ : z₀ ∈ siteDisk (Cc + σ) ρ := Metric.mem_ball_self hρ
  have hz₀ρ2 : z₀ ∈ siteDisk (Cc + σ) (ρ / 2) := Metric.mem_ball_self (half_pos hρ)
  -- at the real momentum `p` the field is the real free kernel applied to the source
  have hG : ∀ w : Plane, greenC (pole (Cc + σ) : ℂ) w =
      ((LTFixedRank.freeKernel (pole (Cc + σ)) w : ℝ) : ℂ) := by
    intro w
    simp only [greenC, LTFixedRank.freeKernel]
    rw [← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal]
    push_cast
    ring
  set F : Plane × Plane → ℂ := fun q =>
    ((LTFixedRank.freeKernel (pole (Cc + σ)) (q.1 - q.2) : ℝ) : ℂ) * sv.src z₀ q.2 with hF
  have hfield : ∀ y, sv.field z₀ y = ∫ x', F (y, x') := by
    intro y
    simp only [SiteVector.field, potC, hexp, hG, hF]
  have hu : sv.poleField = fun y => (∫ x', F (y, x')).re := by
    funext y
    show (sv.field z₀ y).re = _
    rw [hfield]
  have hYm : Measurable (Cc + σ) := Measurable.add H.core_meas H.tail_meas
  have hμm : Measurable (dens (Cc + σ)) := hYm.div_const _
  have hkm : ∀ k : ℝ, Measurable (LTFixedRank.freeKernel k) := fun k =>
    measurable_const.mul (LTFixedRank.measurable_besselK0.comp (measurable_const.mul measurable_norm))
  have hsrc : Measurable (sv.src z₀) := by
    unfold SiteVector.src
    exact (sv.measurable z₀).mul (Complex.measurable_ofReal.comp hμm)
  have hFm : Measurable F := by
    rw [hF]
    exact (Complex.measurable_ofReal.comp ((hkm _).comp (measurable_fst.sub measurable_snd))).mul
      (hsrc.comp measurable_snd)
  refine ⟨?_, ?_, fun y => (hgeg t x Cc σ H hlogt sv y).2, ?_⟩
  · rw [hu]
    exact (Complex.measurable_re.comp
      (hFm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).aestronglyMeasurable
  · -- boundedness, from the rows of the site density at the momentum `min(p, t) ≤ t`
    set k := min (pole (Cc + σ)) t with hkdef
    have hk : 0 < k := lt_min hp ht
    have hka : k ≤ t := min_le_right _ _
    have hkp : k ≤ pole (Cc + σ) := min_le_left _ _
    have hm : 0 < mass (Cc + σ) := OneSiteGaps.mass_well_pos H hν2 hg0
    have hYi : Integrable (Cc + σ) :=
      (OneSiteBasic.integrable_core H hν2 hg0).add (OneSiteGaps.integrable_tail H)
    have hμ0 : ∀ y, 0 ≤ dens (Cc + σ) y := fun y =>
      div_nonneg (add_nonneg (H.core_nonneg y) (H.tail_nonneg y)) hm.le
    have hμi : Integrable (dens (Cc + σ)) := hYi.div_const _
    have hμ1 : ∫⁻ y, ENNReal.ofReal (dens (Cc + σ) y) ≤ 1 := by
      have e : ∫ y, dens (Cc + σ) y = 1 := by
        simp only [dens]
        rw [integral_div]
        exact div_self hm.ne'
      rw [← ofReal_integral_eq_lintegral_ofReal hμi (Eventually.of_forall hμ0), e,
        ENNReal.ofReal_one]
    have hμp : eLpNorm (rescale t x (dens (Cc + σ))) (ENNReal.ofReal (1 + g)) volume ≤
        ENNReal.ofReal CB := by
      have e : dens (rescale t x (Cc + σ)) = rescale t x (dens (Cc + σ)) := by
        funext y
        simp only [dens, LTFixedRank.rescale, mass_rescale ht, mul_div_assoc]
      have h := (hB1g t x Cc σ H).1
      rw [e] at h
      exact h
    have hrow' := hrow g hg0 k t CB hk hka hCB.le x (dens (Cc + σ)) hμm hμ0 hμ1 hμp
    set N := (2 * Real.pi)⁻¹ * (CB * (K * Q g) + Real.log (t / k) + 2) with hN
    have hN0 : 0 ≤ N := by
      have h1 : 0 ≤ Real.log (t / k) := Real.log_nonneg ((one_le_div hk).2 hka)
      have h2 := mul_pos hCB (mul_pos hK (LTFixedRank.Exps.Q_pos hg0))
      exact mul_nonneg (by positivity) (by linarith)
    have hfk : ∀ w : Plane,
        LTFixedRank.freeKernel (pole (Cc + σ)) w ≤ LTFixedRank.freeKernel k w := by
      intro w
      unfold LTFixedRank.freeKernel
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
        exact mul_le_mul_of_nonneg_left (LTFixedRank.besselK0_antitoneOn
          (Set.mem_Ioi.2 (mul_pos hk hw')) (Set.mem_Ioi.2 (mul_pos hp hw'))
          (mul_le_mul_of_nonneg_right hkp hw'.le)) (by positivity)
    refine ⟨C * N, fun y => ?_⟩
    have hpt : ∀ x', ENNReal.ofReal ‖F (y, x')‖ ≤ ENNReal.ofReal C *
        ENNReal.ofReal (LTFixedRank.freeKernel k (y - x') * dens (Cc + σ) x') := by
      intro x'
      rw [← ENNReal.ofReal_mul hC.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 := freeKernel_nonneg' (pole (Cc + σ)) (y - x')
      simp only [hF, SiteVector.src, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0, abs_of_nonneg (hμ0 x')]
      have hb := sv.bound z₀ hz₀ρ x'
      calc LTFixedRank.freeKernel (pole (Cc + σ)) (y - x') * (‖sv.ξ z₀ x'‖ * dens (Cc + σ) x')
          ≤ LTFixedRank.freeKernel k (y - x') * (C * dens (Cc + σ) x') :=
            mul_le_mul (hfk _) (mul_le_mul_of_nonneg_right hb (hμ0 x'))
              (mul_nonneg (norm_nonneg _) (hμ0 x')) (freeKernel_nonneg' _ _)
        _ = C * (LTFixedRank.freeKernel k (y - x') * dens (Cc + σ) x') := by ring
    have hlin : ∫⁻ x', ENNReal.ofReal ‖F (y, x')‖ ≤ ENNReal.ofReal (C * N) := by
      calc ∫⁻ x', ENNReal.ofReal ‖F (y, x')‖
          ≤ ∫⁻ x', ENNReal.ofReal C *
              ENNReal.ofReal (LTFixedRank.freeKernel k (y - x') * dens (Cc + σ) x') :=
            lintegral_mono hpt
        _ = ENNReal.ofReal C *
              ∫⁻ x', ENNReal.ofReal (LTFixedRank.freeKernel k (y - x') * dens (Cc + σ) x') :=
            lintegral_const_mul _ ((measurable_freeKernel_sub_left k y).mul hμm).ennreal_ofReal
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal N := by gcongr; exact hrow' y
        _ = ENNReal.ofReal (C * N) := (ENNReal.ofReal_mul hC.le).symm
    calc |sv.poleField y| ≤ ‖sv.field z₀ y‖ := Complex.abs_re_le_norm _
      _ = ‖∫ x', F (y, x')‖ := by rw [hfield]
      _ ≤ (∫⁻ x', ENNReal.ofReal ‖F (y, x')‖).toReal := norm_integral_le_lintegral_norm _
      _ ≤ (ENNReal.ofReal (C * N)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      _ = C * N := ENNReal.toReal_ofReal (mul_nonneg hC.le hN0)
  · -- the far field: `p ≤ e^{1/10} t ≤ e^{11/10} < 4`, so `p|y − x| ≥ 20` gives `|y − x| ≥ 5`
    intro y hy
    have hp4 : pole (Cc + σ) < 4 := by
      have h1 : Real.log (pole (Cc + σ) / t) ≤ 1 / 10 := (abs_le.1 H.pole_near).2
      have h2 : Real.log t ≤ 1 := (abs_le.1 hlogt).2
      have h3 : Real.log (pole (Cc + σ)) ≤ 11 / 10 := by
        rw [Real.log_div hp.ne' ht.ne'] at h1
        linarith
      have h4 : (11 / 10 : ℝ) < Real.log 4 := by
        have e : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
        rw [e]
        linarith [Real.log_two_gt_d9]
      exact (Real.log_lt_log_iff hp (by norm_num)).1 (h3.trans_lt h4)
    have hd : 5 ≤ dist y x := by
      by_contra hlt
      have := mul_lt_mul'' hp4 (not_le.1 hlt) hp.le dist_nonneg
      linarith
    have h := (hfarg t x Cc σ H hlogt sv z₀ hz₀ρ2 y hd).1
    have hre : (Complex.exp z₀).re = pole (Cc + σ) := by rw [hexp, Complex.ofReal_re]
    rw [hre] at h
    exact (Complex.abs_re_le_norm _).trans h

end LTSmallExp.Comparison
