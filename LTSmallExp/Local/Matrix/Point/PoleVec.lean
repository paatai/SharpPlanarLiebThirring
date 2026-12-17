import LTSmallExp.Local.Matrix.Point.Basic

/-!
# The pole vectors of the cores (`local-matrix.md` §2)

For a core `C_i` of `Disks.LocalCores` with tolerance `ν < 1` the operator `B_{C_i}(p_i)` has norm
`1` at the pole `p_i` (Birman–Schwinger principle), and as a compact positive operator it has a
unit eigenvector `e` with `B e = e`. Its charge `⟪√C_i, e⟫` is not zero, since on neutral inputs
`⟪B e, e⟫ ≤ ν ‖e‖² < ‖e‖²`; rescaled to `⟪w_i, ζ_i⟫ = 1` it is the pole vector `ζ_i = poleVec`.

* `poleVec_spec`: `B_{C_i}(p_i) ζ_i = ζ_i` and `⟪w_i, ζ_i⟫ = 1`;
* `poleVec_decomp`: with `q = √C_i` and `ζ_i = α q + v`, `v` neutral:
  `‖ζ_i‖² = ⟪B ζ_i, ζ_i⟫ ≤ α²‖q‖² + 2α ⟪B q, v⟫ + ν ‖v‖²` and `⟪B q, v⟫² ≤ ‖q‖² ν ‖v‖²`
  (Cauchy–Schwarz for `B ≥ 0`), while `α² ‖q‖² = 4πg / mass C_i ≤ 1 / (1 - ν)`. Hence
  `(1 - ν)² ‖v‖² ≤ 4 α² ‖q‖² ν`, and
  `norm_sq_poleVec_le`: `‖ζ_i‖² ≤ 4` for `ν ≤ 1/4`, `norm_sq_poleVec_le_two_of`: `‖ζ_i‖² ≤ 2`
  for `ν ≤ 1/16`;
* `neutralPart_mem_neutral`: the neutral parts `v_i` are neutral on `C_i`, so
  `neutralGap_ge_of`: `(1 - ν) Σ_i ‖v_i‖² ≤ Σ_i ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul eig)

namespace Point

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem mass_coreAt_ge (H : Disks.LocalCores g ν b csep Z m x) (i : Fin m) :
    (1 - ν) * (4 * π * g) ≤ mass (coreAt g b Z x i) := by
  have h := (abs_le.1 (H.mass i)).1
  simp only [coreAt]
  linarith

theorem mass_coreAt_pos (hg : 0 < g) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1)
    (i : Fin m) : 0 < mass (coreAt g b Z x i) := by
  have h0 : 0 < (1 - ν) * (4 * π * g) := mul_pos (by linarith) (by positivity)
  exact h0.trans_le (mass_coreAt_ge H i)

theorem admissible_coreAt (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) : Admissible g (coreAt g b Z x i) := by
  refine (isPot_coreAt hZ i).admissible fun h0 => ?_
  have hm : mass (coreAt g b Z x i) = 0 := by
    rw [mass, integral_congr_ae h0]
    simp
  have := mass_coreAt_pos hg H hν i
  linarith

theorem poleAt_pos (H : Disks.LocalCores g ν b csep Z m x) (i : Fin m) :
    0 < poleAt g b Z x i :=
  H.pole_pos i

/-- At the pole, `‖B_{C_i}(p_i)‖ = 1`. -/
theorem norm_bsMul_poleAt (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) : ‖bsMul (coreAt g b Z x i) (poleAt g b Z x i)‖ = 1 := by
  have hA := admissible_coreAt hg hZ H hν i
  have hp := poleAt_pos H i
  have h1 := (le_pole_iff hg hA hp).1 le_rfl
  have h2 : ¬ 1 < ‖bsMul (coreAt g b Z x i) (poleAt g b Z x i)‖ := fun h =>
    lt_irrefl _ ((lt_pole_iff hg hA hp).2 h)
  exact le_antisymm (not_lt.1 h2) h1

theorem isPositive_bsMul_coreAt (hg : 0 < g) (hZ : IsPot g Z) {k : ℝ} (hk : 0 < k) (i : Fin m) :
    (bsMul (coreAt g b Z x i) k).IsPositive := by
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  exact LTFixedRank.Cells.bsMul_isPositive' hg hC.measurable hC.nonneg hC.memLp hk

/-- A unit fixed point of `B_{C_i}(p_i)`. -/
theorem exists_fixed_unit (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) :
    ∃ e : L2, ‖e‖ = 1 ∧ bsMul (coreAt g b Z x i) (poleAt g b Z x i) e = e := by
  set T := bsMul (coreAt g b Z x i) (poleAt g b Z x i) with hTdef
  have hA := admissible_coreAt hg hZ H hν i
  have hp := poleAt_pos H i
  have hT : T.IsPositive := LTFixedRank.bsMul_isPositive hg hA hp
  have hc : IsCompactOperator T := LTFixedRank.bsMul_isCompact hg hA hp
  have heig : eig T 1 = 1 := by
    rw [hTdef, ← norm_bsMul_eq_eig_one hg hA hp]
    exact norm_bsMul_poleAt hg hZ H hν i
  obtain ⟨e, he, hTe, -⟩ :=
    LTFixedRank.exists_orthonormal_eigenvectors_of_pos hT hc (n := 1) (by rw [heig]; exact one_pos)
  refine ⟨e 0, he.1 0, ?_⟩
  have h := hTe 0
  simp only [Fin.val_zero, zero_add, heig, one_smul] at h
  exact h

theorem inner_chargeVec (i : Fin m) (f : L2) :
    ⟪chargeVec g b Z x i, f⟫ = (√(4 * π * g))⁻¹ * ⟪sqrtL2 (coreAt g b Z x i), f⟫ := by
  rw [chargeVec, real_inner_smul_left]

/-- A fixed point of `B_{C_i}(p_i)` with charge `1`. -/
theorem exists_poleVec (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) :
    ∃ ζ : L2, bsMul (coreAt g b Z x i) (poleAt g b Z x i) ζ = ζ ∧
      ⟪chargeVec g b Z x i, ζ⟫ = 1 := by
  obtain ⟨e, he1, hTe⟩ := exists_fixed_unit hg hZ H hν i
  set c := ⟪chargeVec g b Z x i, e⟫ with hcdef
  have hc : c ≠ 0 := by
    intro hc0
    have hs : ⟪sqrtL2 (coreAt g b Z x i), e⟫ = 0 := by
      rw [hcdef, inner_chargeVec] at hc0
      have hne : (√(4 * π * g))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
      exact (mul_eq_zero.1 hc0).resolve_left hne
    have hneu : e ∈ neutral (coreAt g b Z x i) := mem_neutral_iff.2 hs
    have h1 := inner_self_le_neutralNorm (k := poleAt g b Z x i) hneu
    rw [hTe, real_inner_self_eq_norm_sq, he1] at h1
    have h2 := H.neutral i _ (poleAt_pos H i)
    have h3 : neutralNorm (coreAt g b Z x i) (poleAt g b Z x i) ≤ ν := h2
    nlinarith
  refine ⟨c⁻¹ • e, by rw [map_smul, hTe], ?_⟩
  rw [real_inner_smul_right, ← hcdef, inv_mul_cancel₀ hc]

theorem poleVec_spec (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) :
    bsMul (coreAt g b Z x i) (poleAt g b Z x i) (poleVec g b Z x i) = poleVec g b Z x i ∧
      ⟪chargeVec g b Z x i, poleVec g b Z x i⟫ = 1 := by
  have h := exists_poleVec hg hZ H hν i
  unfold poleVec
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

theorem inner_sqrtL2_poleVec (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) :
    ⟪sqrtL2 (coreAt g b Z x i), poleVec g b Z x i⟫ = √(4 * π * g) := by
  have h := (poleVec_spec hg hZ H hν i).2
  rw [inner_chargeVec] at h
  have hs : 0 < √(4 * π * g) := Real.sqrt_pos.2 (by positivity)
  field_simp at h
  linarith

/-- The real inequality behind `norm_sq_poleVec_le`. -/
theorem sq_le_of_fixed {A V t ν : ℝ} (hA : 0 ≤ A) (hν : ν ≤ 1 / 4)
    (h1 : (1 - ν) * V ^ 2 ≤ 2 * t) (h2 : t ^ 2 ≤ A * ν * V ^ 2) (hν0 : 0 ≤ ν) :
    V ^ 2 ≤ 2 * A := by
  by_contra hc
  push Not at hc
  have hV2 : 0 < V ^ 2 := by nlinarith
  have ht : 0 ≤ t := by nlinarith
  have h3 : ((1 - ν) * V ^ 2) ^ 2 ≤ 4 * (A * ν * V ^ 2) := by
    have : ((1 - ν) * V ^ 2) ^ 2 ≤ (2 * t) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg _)) h1 2
    nlinarith
  have h4 : (1 - ν) ^ 2 * V ^ 2 ≤ 4 * A * ν := by
    have : V ^ 2 * ((1 - ν) ^ 2 * V ^ 2) ≤ V ^ 2 * (4 * A * ν) := by nlinarith
    exact le_of_mul_le_mul_left this hV2
  have h5 : 4 * A * ν ≤ 2 * V ^ 2 * ν := by nlinarith
  have h6 : 1 / 16 ≤ (1 - ν) ^ 2 - 2 * ν := by nlinarith
  have h7 : ((1 - ν) ^ 2 - 2 * ν) * V ^ 2 ≤ 0 := by nlinarith
  nlinarith

/-- With `ζ_i = α q + v`, `q = √C_i`, `v` neutral: `‖ζ_i‖² = A + ‖v‖²` with `A = α² ‖q‖²`,
`(1 - ν) A ≤ 1`, `(1 - ν) ‖v‖² ≤ 2t` and `t² ≤ A ν ‖v‖²` for `t = α ⟪q, B v⟫`. -/
theorem poleVec_decomp (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν1 : ν < 1) (i : Fin m) :
    ∃ A V t : ℝ, 0 ≤ A ∧ (1 - ν) * A ≤ 1 ∧ ‖poleVec g b Z x i‖ ^ 2 = A + V ^ 2 ∧
      (1 - ν) * V ^ 2 ≤ 2 * t ∧ t ^ 2 ≤ A * ν * V ^ 2 := by
  set C := coreAt g b Z x i
  set B := bsMul C (poleAt g b Z x i)
  set ζ := poleVec g b Z x i
  set q := sqrtL2 C
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  have hμ : ‖q‖ ^ 2 = mass C :=
    norm_sqrtL2_sq hC.measurable.aestronglyMeasurable hC.nonneg (integrable_coreAt hg hZ i)
  have hμpos : 0 < ‖q‖ ^ 2 := hμ ▸ mass_coreAt_pos hg H hν1 i
  have hBζ : B ζ = ζ := (poleVec_spec hg hZ H hν1 i).1
  have hqζ : ⟪q, ζ⟫ = √(4 * π * g) := inner_sqrtL2_poleVec hg hZ H hν1 i
  set α := √(4 * π * g) / ‖q‖ ^ 2
  set v := ζ - α • q with hvdef
  have hqv : ⟪q, v⟫ = 0 := by
    rw [hvdef, inner_sub_right, real_inner_smul_right, hqζ, real_inner_self_eq_norm_sq]
    simp only [α]
    rw [div_mul_cancel₀ _ hμpos.ne', sub_self]
  have hvneu : v ∈ neutral C := mem_neutral_iff.2 hqv
  have hζ : ζ = α • q + v := by rw [hvdef]; abel
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  have hnorm : ‖ζ‖ ^ 2 = α ^ 2 * ‖q‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hζ, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hqv, hvq]
    ring
  have hpos := isPositive_bsMul_coreAt (b := b) (x := x) hg hZ (poleAt_pos H i) i
  have hsymm : ∀ f f' : L2, ⟪B f, f'⟫ = ⟪f, B f'⟫ := fun f f' => hpos.isSymmetric f f'
  have hBq : ⟪B q, q⟫ ≤ ‖q‖ ^ 2 := by
    have := real_inner_le_norm (B q) q
    have h2 : ‖B q‖ ≤ ‖q‖ := by
      have := B.le_opNorm q
      rwa [norm_bsMul_poleAt hg hZ H hν1 i, one_mul] at this
    nlinarith [norm_nonneg q]
  have hBv : ⟪B v, v⟫ ≤ ν * ‖v‖ ^ 2 := by
    refine (inner_self_le_neutralNorm hvneu).trans ?_
    exact mul_le_mul_of_nonneg_right (H.neutral i _ (poleAt_pos H i)) (sq_nonneg _)
  have hCS : ⟪q, B v⟫ ^ 2 ≤ ⟪q, B q⟫ * ⟪v, B v⟫ := hpos.inner_sq_le q v
  have hexp : ⟪B ζ, ζ⟫ = α ^ 2 * ⟪B q, q⟫ + 2 * (α * ⟪q, B v⟫) + ⟪B v, v⟫ := by
    rw [hζ]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    have e1 : ⟪B v, q⟫ = ⟪q, B v⟫ := real_inner_comm q (B v)
    have e2 : ⟪B q, v⟫ = ⟪q, B v⟫ := hsymm q v
    rw [e1, e2]
    ring
  have hfix : ⟪B ζ, ζ⟫ = ‖ζ‖ ^ 2 := by rw [hBζ, real_inner_self_eq_norm_sq]
  have hA0 : 0 ≤ α ^ 2 * ‖q‖ ^ 2 := by positivity
  have hBq' : ⟪q, B q⟫ ≤ ‖q‖ ^ 2 := by rw [← hsymm]; exact hBq
  have hBv' : ⟪v, B v⟫ ≤ ν * ‖v‖ ^ 2 := by rw [← hsymm]; exact hBv
  have hBv0 : 0 ≤ ⟪v, B v⟫ := by
    have := hpos.re_inner_nonneg_right v
    simpa using this
  have h1 : (1 - ν) * ‖v‖ ^ 2 ≤ 2 * (α * ⟪q, B v⟫) := by
    have : α ^ 2 * ⟪B q, q⟫ ≤ α ^ 2 * ‖q‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hBq (sq_nonneg _)
    nlinarith
  have h2 : (α * ⟪q, B v⟫) ^ 2 ≤ α ^ 2 * ‖q‖ ^ 2 * ν * ‖v‖ ^ 2 := by
    have hq0 : 0 ≤ ⟪q, B q⟫ := by
      have := hpos.re_inner_nonneg_right q
      simpa using this
    have : ⟪q, B q⟫ * ⟪v, B v⟫ ≤ ‖q‖ ^ 2 * (ν * ‖v‖ ^ 2) :=
      mul_le_mul hBq' hBv' hBv0 (sq_nonneg _)
    calc (α * ⟪q, B v⟫) ^ 2 = α ^ 2 * ⟪q, B v⟫ ^ 2 := by ring
      _ ≤ α ^ 2 * (‖q‖ ^ 2 * (ν * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hCS.trans this) (sq_nonneg _)
      _ = α ^ 2 * ‖q‖ ^ 2 * ν * ‖v‖ ^ 2 := by ring
  have hAle : (1 - ν) * (α ^ 2 * ‖q‖ ^ 2) ≤ 1 := by
    have e : α ^ 2 * ‖q‖ ^ 2 = 4 * π * g / mass C := by
      rw [← hμ]
      simp only [α]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [e, mul_div_assoc', div_le_one (mass_coreAt_pos hg H hν1 i)]
    have := mass_coreAt_ge (b := b) H i
    linarith
  exact ⟨α ^ 2 * ‖q‖ ^ 2, ‖v‖, α * ⟪q, B v⟫, hA0, hAle, hnorm, h1, h2⟩

/-- `‖ζ_i‖² ≤ 4` for `ν ≤ 1/4`. -/
theorem norm_sq_poleVec_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 4) (i : Fin m) : ‖poleVec g b Z x i‖ ^ 2 ≤ 4 := by
  obtain ⟨A, V, t, hA, hA1, hn, h1, h2⟩ := poleVec_decomp hg hZ H (by linarith) i
  have hV := sq_le_of_fixed hA hν h1 h2 hν0
  rw [hn]
  nlinarith

/-- The real inequality behind `norm_sq_poleVec_le_two_of`. -/
theorem add_sq_le_two_of_fixed {A V t ν : ℝ} (hA : 0 ≤ A) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16)
    (hA1 : (1 - ν) * A ≤ 1) (h1 : (1 - ν) * V ^ 2 ≤ 2 * t) (h2 : t ^ 2 ≤ A * ν * V ^ 2) :
    A + V ^ 2 ≤ 2 := by
  have hA' : A ≤ 16 / 15 := by nlinarith
  have h4 : (1 - ν) ^ 2 * V ^ 2 ≤ 4 * A * ν := by
    rcases (sq_nonneg V).eq_or_lt with hV | hV
    · rw [← hV]
      nlinarith
    · have ht : 0 ≤ t := by nlinarith
      have h3 : ((1 - ν) * V ^ 2) ^ 2 ≤ 4 * (A * ν * V ^ 2) := by
        have : ((1 - ν) * V ^ 2) ^ 2 ≤ (2 * t) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg _)) h1 2
        nlinarith
      have : V ^ 2 * ((1 - ν) ^ 2 * V ^ 2) ≤ V ^ 2 * (4 * A * ν) := by nlinarith
      exact le_of_mul_le_mul_left this hV
  have h5 : 4 * A * ν ≤ 4 / 15 := by nlinarith
  have h6 : (15 / 16 : ℝ) ^ 2 ≤ (1 - ν) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h7 : (15 / 16 : ℝ) ^ 2 * V ^ 2 ≤ 4 / 15 := by nlinarith [sq_nonneg V]
  nlinarith

/-- `‖ζ_i‖² ≤ 2` for `ν ≤ 1/16`. -/
theorem norm_sq_poleVec_le_two_of (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (i : Fin m) :
    ‖poleVec g b Z x i‖ ^ 2 ≤ 2 := by
  obtain ⟨A, V, t, hA, hA1, hn, h1, h2⟩ := poleVec_decomp hg hZ H (by linarith) i
  rw [hn]
  exact add_sq_le_two_of_fixed hA hν0 hν hA1 h1 h2

/-- The charge of an input on the `i`-th core only sees its restriction to `B(x_i, d)`. -/
theorem inner_sqrtL2_restr (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (u : L2) :
    ⟪sqrtL2 (coreAt g b Z x i), restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u⟫ =
      ⟪sqrtL2 (coreAt g b Z x i), u⟫ := by
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  have h1 : ⟪sqrtL2 (coreAt g b Z x i),
      restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u⟫ =
      ∫ y in ball (x i) (Disks.coreRad b g), u y * sqrtL2 (coreAt g b Z x i) y := by
    rw [real_inner_comm, inner_restr]
  rw [h1, Sources.inner_eq_integral_mul, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg
    (integrable_coreAt hg hZ i)] with y h2
  by_cases hy : y ∈ ball (x i) (Disks.coreRad b g)
  · rw [indicator_of_mem hy, mul_comm]
  · rw [indicator_of_notMem hy, h2, coreAt_of_notMem hy, Real.sqrt_zero, zero_mul]

theorem chargeCoord_restr (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (u : L2) :
    chargeCoord g b Z x (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u) i =
      chargeCoord g b Z x u i := by
  rw [chargeCoord, chargeCoord, inner_chargeVec, inner_chargeVec, inner_sqrtL2_restr hg hZ i u]

/-- The neutral parts are neutral: `⟪√C_i, v_i⟫ = 0`. -/
theorem neutralPart_mem_neutral (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1) (u : L2) (i : Fin m) :
    neutralPart g b Z x u i ∈ neutral (coreAt g b Z x i) := by
  rw [mem_neutral_iff, neutralPart, inner_sub_right, real_inner_smul_right,
    inner_sqrtL2_poleVec hg hZ H hν i, inner_sqrtL2_restr hg hZ i u]
  have : ⟪sqrtL2 (coreAt g b Z x i), u⟫ = √(4 * π * g) * chargeCoord g b Z x u i := by
    rw [chargeCoord, inner_chargeVec]
    have hs : 0 < √(4 * π * g) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rw [this]
  ring

/-- `(1 - ν) Σ_{i ∈ I} ‖v_i‖² ≤ Σ_{i ∈ I} ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫`. -/
theorem neutralGap_ge_of (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (I : Finset (Fin m)) (u : L2) :
    (1 - ν) * neutralSq g b Z x I u ≤ neutralGap g b Z x I u := by
  rw [neutralSq, neutralGap, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := inner_self_le_neutralNorm (k := poleAt g b Z x i)
    (neutralPart_mem_neutral hg hZ H hν u i)
  have h2 := mul_le_mul_of_nonneg_right (H.neutral i _ (poleAt_pos H i))
    (sq_nonneg ‖neutralPart g b Z x u i‖)
  have h3 : neutralNorm (coreAt g b Z x i) (poleAt g b Z x i) * ‖neutralPart g b Z x u i‖ ^ 2 ≤
      ν * ‖neutralPart g b Z x u i‖ ^ 2 := h2
  linarith

end Point

end LTSmallExp.Local
