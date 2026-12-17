import LTSmallExp.Local.Matrix.Schur.Defs
import LTSmallExp.Local.Matrix.Schur.CoresAuxMain

/-!
# The Schur complement of the cores: the core blocks at complex momentum (`local-matrix.md` §3 (ii))

(point) at complex momentum `k = e^z` for all cores, on the rectangle `-27T < Re z < 1/2`,
`|Im z| < c₀`, in the three block forms used by the Schur complement. `D` is the union of the core
disks (`coreRegion`), `P = projN` the projection onto the inputs neutral on every core, `ζ_i` the
pole vectors and `A = B_Z(e^z) - 1`.

* `charge_block_le`: `‖(2g)⁻¹ (⟪ζ_i, A ζ_j⟫) - M(e^z)‖ ≤ e^{-c/g}` in the `ℓ²` operator norm, with
  `M = markMatC` for the marks `σ_i`;
* `core_coupling_le`: `‖1_D P A (Σ a_j ζ_j)‖ ≤ e^{-c/g} |a|`: charges do not couple to neutral
  core inputs;
* `neutral_core_block_le`: `‖1_D P B_Z(e^z) P 1_D‖ ≤ 1/2`.

Proof (paper, lines 547–566; `local-matrix.md` §3). On `B(x_i, d)²` the kernel is
`K₀(p_i |y|) + log(p_i / k) + E` with `E = O((|k|² + p_i²) |y|² log)` for `|y| ≤ 2d`
(`Sector.norm_besselK0C_add_log_le`): the constant `log(p_i/k)` acts only on charges and gives
`2g(σ_i - z)`, `ζ_i` is a fixed point of `B_{C_i}(p_i)`, and on neutral inputs the real neutral
norm `≤ ν` applies. Between cores `|K₀(k|y - y'|) - K₀(k D_ij)| ≤ C d / D_ij` with the decay factor
`C (1 + |k| D_ij) e^{-(Re k) D_ij / 2}` (`Sector.norm_besselK0C_sub_le`, `|K₀(w)| ≤ K₀(Re w)`), and
the constant `K₀(k D_ij)` acts only on charges. The error matrices are summed by the Schur test
with packing row sums `≤ C (1 + (Re k)⁻²) ≤ C e^{54T}`, and `d e^{CT} ≤ e^{-c/g}`. The real
block estimates of `Point/Expansion.lean` are the model.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real Matrix.Norms.L2Operator

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

namespace Schur

/-- **The charge block**: `‖(2g)⁻¹ (⟪ζ_i, (B_Z(e^z) - 1) ζ_j⟫) - M(e^z)‖ ≤ e^{-c/g}`. -/
theorem charge_block_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c c₀ : ℝ, 0 < ν₀ ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
          ‖((2 * g : ℝ) : ℂ)⁻¹ • gramC g b Z x z - markMatC (markAt g b Z x) x z‖ ≤
            Real.exp (-(c / g)) := by
  intro b csep hb hcsep
  obtain ⟨CB, hCB, hCBk⟩ := CoresAux.exists_norm_besselK0C_sub_sub_log_le
  have hK := CoresAux.errConst_pos hCB hcsep
  refine ⟨1 / 16, b / 2, 1 / 2, by norm_num, by positivity, by norm_num, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Point.eventually_four_coreRad_le hb hcsep,
    CoresAux.eventually_mul_exp_mul_coreRad_le hb (K := 8 * CoresAux.errConst CB csep + 4)
      (by positivity)] with g (hg : 0 < g) hd hKd
  intro n Cs lam ε Z m x hLP _ H z hz1 hz2 hz3
  obtain ⟨hd1, h1, -, -⟩ := CoresAux.small_of_main hK.le
    (Real.one_le_exp (by have := Scales.T_pos hg; positivity)) (Disks.coreRad_pos b g)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) hKd
  exact (CoresAux.charge_block_bound hg hLP.admissible.isPot H hν0.le hν hd hd1 hCB hCBk
    hz1 hz2 hz3).trans h1

/-- **Charge–neutral coupling on the cores**: `‖1_D P (B_Z(e^z) - 1) (Σ_j a_j ζ_j)‖ ≤ e^{-c/g} |a|`. -/
theorem core_coupling_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c c₀ : ℝ, 0 < ν₀ ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
        ∀ a : Fin m → ℂ,
          ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x)
              (projN g b Z x (formOpC Z z (poleComb g b Z x a)))‖ ≤
            Real.exp (-(c / g)) * Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
  intro b csep hb hcsep
  obtain ⟨CB, hCB, hCBk⟩ := CoresAux.exists_norm_besselK0C_sub_sub_log_le
  have hK := CoresAux.errConst_pos hCB hcsep
  refine ⟨1 / 16, b / 2, 1 / 2, by norm_num, by positivity, by norm_num, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    Point.eventually_four_coreRad_le hb hcsep,
    CoresAux.eventually_mul_exp_mul_coreRad_le hb (K := 8 * CoresAux.errConst CB csep + 4)
      (by positivity)] with g (hg : 0 < g) hg1 hd hKd
  intro n Cs lam ε Z m x hLP _ H z hz1 hz2 hz3 a
  obtain ⟨hd1, -, h2, -⟩ := CoresAux.small_of_main hK.le
    (Real.one_le_exp (by have := Scales.T_pos hg; positivity)) (Disks.coreRad_pos b g)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) hKd
  exact (CoresAux.core_coupling_bound hg hg1.2.le hLP.admissible.isPot H hν0.le hν hd hd1 hCB
    hCBk hz1 hz2 hz3 a).trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))

/-- **The neutral core block**: `‖1_D P B_Z(e^z) P 1_D‖ ≤ 1/2`. -/
theorem neutral_core_block_le : ∀ b csep : ℝ, 0 < b → 0 < csep →
    ∃ ν₀ c₀ : ℝ, 0 < ν₀ ∧ 0 < c₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ z : ℂ, -(27 * Scales.T g) < z.re → z.re < 1 / 2 → |z.im| < c₀ →
          ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x) ∘L projN g b Z x ∘L
              bsC Z (Complex.exp z) ∘L projN g b Z x ∘L
              restrC (coreRegion g b x) (measurableSet_coreRegion g b x)‖ ≤ 1 / 2 := by
  intro b csep hb hcsep
  obtain ⟨CB, hCB, hCBk⟩ := CoresAux.exists_norm_besselK0C_sub_sub_log_le
  have hK := CoresAux.errConst_pos hCB hcsep
  refine ⟨1 / 16, 1 / 2, by norm_num, by norm_num, fun ν hν0 hν => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    Point.eventually_four_coreRad_le hb hcsep,
    CoresAux.eventually_mul_exp_mul_coreRad_le hb (K := 8 * CoresAux.errConst CB csep + 4)
      (by positivity)] with g (hg : 0 < g) hg1 hd hKd
  intro n Cs lam ε Z m x hLP _ H z hz1 hz2 hz3
  obtain ⟨hd1, -, -, h4⟩ := CoresAux.small_of_main hK.le
    (Real.one_le_exp (by have := Scales.T_pos hg; positivity)) (Disks.coreRad_pos b g)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) hKd
  exact CoresAux.neutral_core_bound hg hg1.2.le hLP.admissible.isPot H hν0.le hν hd hd1 hCB hCBk
    hz1 hz2 hz3 h4

end Schur

end LTSmallExp.Local
