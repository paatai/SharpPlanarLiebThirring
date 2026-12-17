import LTSmallExp.Local.Matrix.Point.Basic
import LTSmallExp.Local.Matrix.Point.PoleVec
import LTSmallExp.Local.Matrix.Point.Expansion
import LTSmallExp.Local.Matrix.Point.Static
import LTSmallExp.Selection.Asymp

/-!
# (point): the form of the cores (`local-matrix.md` §2–§3, paper lines 541–566)

Cores `C_i = Z 1_{B(x_i, d)}`, `d = e^{-b/g}`, of `Disks.LocalCores` with separation `csep`. An
input `u` supported on the core disks of `I` has coordinates `u 1_{B(x_i, d)} = a_i ζ_i + v_i`
(`chargeCoord`, `poleVec`, `neutralPart`): charges `a_i = ⟪w_i, u⟫` and neutral parts `v_i`.
Write `q_k(u) = ⟪B_Z(k) u, u⟫ - ‖u‖²`.

* `form_expansion`: **(point)(i)** at real momenta, with `ν₀ = 1/4` and `c = b/2`;
* `form_le_static`: **(point)(iii)**, on zero sums, with the static matrix;
* `neutralGap_ge`: `(1 - ν) Σ_i ‖v_i‖² ≤ Σ_i ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫`;
* `norm_sq_poleVec_le_two`: `‖ζ_i‖² ≤ 2`;
* `norm_sq_le_coords`: `‖u‖² ≤ 8 (|a|² + Σ_i ‖v_i‖²)`.

The tools are in `Point.Basic`, the pole vectors in `Point.PoleVec`, the block estimates and the
expansion with the explicit error `256 g d (1 + |I| / csep)` in `Point.Expansion`, and the
static limit in `Point.Static`. Here `256 g d (1 + e^{5T} / csep) ≤ e^{-b/(2g)}` for small `g`
(`eventually_err_le`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

namespace Point

/-! ### Asymptotics in `g` -/

section Asymptotics

theorem eventually_four_coreRad_le {b csep : ℝ} (hb : 0 < b) (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0, 4 * Disks.coreRad b g ≤ csep := by
  filter_upwards [Selection.eventually_exp_neg_le (a := 1) (c := b) (C := csep / 4) (N := 0)
    one_pos hb (by positivity), self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  rw [Real.rpow_neg_one, Real.rpow_zero, mul_one] at hg
  have e : Disks.coreRad b g = Real.exp (-(b * g⁻¹)) := by
    rw [Disks.coreRad]
    congr 1
    ring
  rw [e]
  linarith

/-- `256 g d (1 + e^{5T} / csep) ≤ e^{-b/(2g)}` for small `g`. -/
theorem eventually_err_le {b csep : ℝ} (hb : 0 < b) (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0, 256 * g * Disks.coreRad b g * (1 + Real.exp (5 * Scales.T g) / csep) ≤
      Real.exp (-(b / 2 / g)) := by
  have hF : ∀ᶠ g in 𝓝[>] (0 : ℝ), 5 * Scales.T g ≤ b / 2 * g ^ (-(1 : ℝ)) := by
    filter_upwards [Selection.eventually_mul_rpow_neg_le (C := 10 / b)
      (show (80 / 1000 : ℝ) < 1 by norm_num)] with g hg
    have e : 5 * Scales.T g = b / 2 * (10 / b * g ^ (-(80 / 1000 : ℝ))) := by
      unfold Scales.T
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have h0 : (0 : ℝ) < min (1 / 512) (csep / 512) := lt_min (by norm_num) (by positivity)
  filter_upwards [hF, Ioo_mem_nhdsGT h0] with g hT hg
  obtain ⟨hg0, hgs⟩ := hg
  rw [Real.rpow_neg_one] at hT
  set Y := Real.exp (-(b / 2 / g)) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  have hYne : Y ≠ 0 := hY0.ne'
  have hY1 : Y ≤ 1 := by
    rw [hY, Real.exp_le_one_iff]
    have : 0 ≤ b / 2 / g := by positivity
    linarith
  have hd : Disks.coreRad b g = Y ^ 2 := by
    rw [Disks.coreRad, hY, sq, ← Real.exp_add]
    congr 1
    ring
  have hTY : Real.exp (5 * Scales.T g) ≤ Y⁻¹ := by
    rw [hY, ← Real.exp_neg, neg_neg]
    apply Real.exp_le_exp.2
    have e : b / 2 / g = b / 2 * g⁻¹ := by ring
    rw [e]
    exact hT
  have hg1 : 512 * g ≤ 1 := by
    have := hgs.trans_le (min_le_left _ _)
    linarith
  have hg2 : 512 * g ≤ csep := by
    have := hgs.trans_le (min_le_right _ _)
    linarith
  rw [hd]
  have hYY : Y ^ 2 ≤ Y := by nlinarith
  have h1 : 256 * g * Y ^ 2 ≤ Y / 2 := by nlinarith
  have h3 : Y ^ 2 * Real.exp (5 * Scales.T g) ≤ Y := by
    calc Y ^ 2 * Real.exp (5 * Scales.T g) ≤ Y ^ 2 * Y⁻¹ :=
          mul_le_mul_of_nonneg_left hTY (sq_nonneg _)
      _ = Y := by field_simp
  have h2 : 256 * g * Y ^ 2 * (Real.exp (5 * Scales.T g) / csep) ≤ Y / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hcsep]
    calc 256 * g * Y ^ 2 * Real.exp (5 * Scales.T g) =
          256 * g * (Y ^ 2 * Real.exp (5 * Scales.T g)) := by ring
      _ ≤ 256 * g * Y := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ Y / 2 * csep := by nlinarith
  calc 256 * g * Y ^ 2 * (1 + Real.exp (5 * Scales.T g) / csep) =
        256 * g * Y ^ 2 + 256 * g * Y ^ 2 * (Real.exp (5 * Scales.T g) / csep) := by ring
    _ ≤ Y / 2 + Y / 2 := add_le_add h1 h2
    _ = Y := by ring

theorem err_card_le {g b csep n : ℝ} (hg : 0 < g) (hcsep : 0 < csep)
    (hn : n ≤ Real.exp (5 * Scales.T g))
    (herr : 256 * g * Disks.coreRad b g * (1 + Real.exp (5 * Scales.T g) / csep) ≤
      Real.exp (-(b / 2 / g))) :
    256 * g * Disks.coreRad b g * (1 + n / csep) ≤ Real.exp (-(b / 2 / g)) := by
  refine le_trans ?_ herr
  have h0 : 0 ≤ 256 * g * Disks.coreRad b g :=
    mul_nonneg (by positivity) (Disks.coreRad_pos b g).le
  refine mul_le_mul_of_nonneg_left ?_ h0
  have := div_le_div_of_nonneg_right hn hcsep.le
  linarith

theorem coords_nonneg {m : ℕ} {g b : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}
    (I : Finset (Fin m)) (u : L2) :
    0 ≤ chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u := by
  have h1 : 0 ≤ chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ neutralSq g b Z x I u := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

end Asymptotics

/-! ### (point) at real momenta (`local-matrix.md` §3) -/

section RealMomenta

open Matrix

/-- **(point)(i)** at real momenta: on at most `e^{5T}` cores, for `0 < k ≤ 4` and inputs `u`
supported on their disks, `q_k(u) = ⟪B_Z(k) u, u⟫ - ‖u‖²` satisfies
`|q_k(u) - 2g aᵀ M(k) a + Σ_i ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫| ≤ e^{-c/g} (|a|² + Σ_i ‖v_i‖²)`. -/
theorem form_expansion : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c : ℝ, 0 < ν₀ ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane), IsPot g Z →
        Disks.LocalCores g ν b csep Z m x →
        ∀ I : Finset (Fin m), (I.card : ℝ) ≤ Real.exp (5 * Scales.T g) →
        ∀ k : ℝ, 0 < k → k ≤ 4 →
        ∀ u : L2, restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u →
          |⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 -
              (2 * g * (chargeCoord g b Z x u ⬝ᵥ
                  (markMat (markAt g b Z x) x k *ᵥ chargeCoord g b Z x u)) -
                neutralGap g b Z x I u)| ≤
            Real.exp (-(c / g)) *
              (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  intro b csep hb hcsep
  refine ⟨1 / 4, b / 2, by norm_num, by positivity, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_four_coreRad_le hb hcsep,
    eventually_err_le hb hcsep] with g (hg : 0 < g) hd herr
  intro Z m x hZ H I hI k hk hk4 u hu
  exact (form_expansion_le hg hZ H hν0.le hν hcsep hd I hk hk4 hu).trans
    (mul_le_mul_of_nonneg_right (err_card_le hg hcsep hI herr) (coords_nonneg I u))

/-- **(point)(iii)**: on zero sums, for at most `e^{5T}` cores and real `0 < k ≤ 4`,
`q_k(u) ≤ 2g aᵀ A a - Σ_i ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫ + e^{-c/g} (|a|² + Σ_i ‖v_i‖²)` with the
static matrix `A`. -/
theorem form_le_static : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c : ℝ, 0 < ν₀ ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane), IsPot g Z →
        Disks.LocalCores g ν b csep Z m x →
        ∀ I : Finset (Fin m), (I.card : ℝ) ≤ Real.exp (5 * Scales.T g) →
        ∀ k : ℝ, 0 < k → k ≤ 4 →
        ∀ u : L2, restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u →
          ∑ i, chargeCoord g b Z x u i = 0 →
          ⟪bsMul Z k u, u⟫ - ‖u‖ ^ 2 ≤
            2 * g * (chargeCoord g b Z x u ⬝ᵥ
                (staticMat (markAt g b Z x) x *ᵥ chargeCoord g b Z x u)) -
              neutralGap g b Z x I u +
              Real.exp (-(c / g)) *
                (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  intro b csep hb hcsep
  refine ⟨1 / 4, b / 2, by norm_num, by positivity, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_four_coreRad_le hb hcsep,
    eventually_err_le hb hcsep] with g (hg : 0 < g) hd herr
  intro Z m x hZ H I hI k hk hk4 u hu hsum
  have h1 := form_le_static_of hg hZ H hν0.le hν hcsep hd I hk hk4 hu hsum
  have h2 := mul_le_mul_of_nonneg_right (err_card_le hg hcsep hI herr)
    (coords_nonneg (g := g) (b := b) (Z := Z) (x := x) I u)
  linarith

end RealMomenta

/-! ### The coordinates (`local-matrix.md` §2) -/

section CoordinateBounds

open Matrix

/-- The neutral gap: `(1 - ν) Σ_{i ∈ I} ‖v_i‖² ≤ Σ_{i ∈ I} ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫`. -/
theorem neutralGap_ge : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane), IsPot g Z →
        Disks.LocalCores g ν b csep Z m x →
        ∀ (I : Finset (Fin m)) (u : L2),
          (1 - ν) * neutralSq g b Z x I u ≤ neutralGap g b Z x I u := by
  intro b csep _ _
  refine ⟨1 / 2, by norm_num, fun ν _ hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
  intro Z m x hZ H I u
  exact neutralGap_ge_of hg hZ H (by linarith) I u

/-- The pole vectors have `‖ζ_i‖² ≤ 2`. -/
theorem norm_sq_poleVec_le_two : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane), IsPot g Z →
        Disks.LocalCores g ν b csep Z m x →
        ∀ i : Fin m, ‖poleVec g b Z x i‖ ^ 2 ≤ 2 := by
  intro b csep _ _
  refine ⟨1 / 16, by norm_num, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
  intro Z m x hZ H i
  exact norm_sq_poleVec_le_two_of hg hZ H hν0.le hν i

/-- `‖u‖² ≤ 8 (|a|² + Σ_{i ∈ I} ‖v_i‖²)` for inputs supported on the core disks of `I`. -/
theorem norm_sq_le_coords : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane), IsPot g Z →
        Disks.LocalCores g ν b csep Z m x →
        ∀ (I : Finset (Fin m)) (u : L2),
          restr (coreSet g b x I) (measurableSet_coreSet g b x I) u = u →
          ‖u‖ ^ 2 ≤
            8 * (chargeCoord g b Z x u ⬝ᵥ chargeCoord g b Z x u + neutralSq g b Z x I u) := by
  intro b csep hb hcsep
  refine ⟨1 / 4, by norm_num, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_four_coreRad_le hb hcsep] with g (hg : 0 < g) hd
  intro Z m x hZ H I u hu
  exact norm_sq_le_coords_of hg hZ H hν0.le hν hd I hu

end CoordinateBounds

end Point

end LTSmallExp.Local
