import LTSmallExp.Local.Matrix.Iteration.Step
import LTSmallExp.Local.Matrix.Iteration.Penalty

/-!
# Iteration of radii (paper, lines 792–800)

Plan: `docs/blueprint/local-iteration.md` §6.1. Apply `iteration` with `B = 0` and `W` a space of
dimension `D(4R')` on which `A < -e^{-6T}` (`q = D(4R')`), along the radii `R₀ = e^{.94T}`,
`log(R_{j+1}/R_j) = 40 + .01 T 2^{-j}` for `j < n_* = ⌈10^{-4} T⌉` (all radii `< e^T`):
`Q_{R_j} ≤ C 2^j + ε Q_{R_{j+1}}` with `ε ≤ e^{-10⁵}` once `ν₀` and `η` are small, and
`Q_{R_{n_*}} ≤ e^{10T}` (`iterQ_le`). Hence `Q_{R₀} ≤ C Σ (2ε)^j + ε^{n_*} e^{10T} = O(1)`.

* `exists_staticNeg_space`: a space of dimension `D(I)` of zero sums supported on `I` on which
  `vᵀ A v ≤ -e^{-6T} |v|²`;
* `iterRad`: the radii `R_j = e^{.94T + 40j + .02T(1 - 2^{-j})}`, with `log(R_{j+1}/R_j) =
  40 + .01T 2^{-j}`;
* `iterQ_bounded`.
-/

open Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

variable {m : ℕ}

/-- A space of dimension `D(I)` of zero sums supported on `I` on which `vᵀ A v ≤ -e^{-6T} |v|²`
(`le_formIndex_iff`). -/
theorem exists_staticNeg_space (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (I : Finset (Fin m)) : ∃ W : Submodule ℝ (Fin m → ℝ), W ≤ zeroSumOn I ∧
      (Module.finrank ℝ W : ℝ) = staticNeg g b Z x I ∧
      ∀ v ∈ W, v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v) ≤
        -(Real.exp (-(6 * Scales.T g)) * (v ⬝ᵥ v)) := by
  set k := LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x I) with hk
  have hfin : k ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) LTFixedRank.formIndex_le_finrank
  obtain ⟨W', hW'r, -, hW'on⟩ := (LTFixedRank.le_formIndex_iff k.toNat).1
    (ENat.natCast_toNat hfin).le
  refine ⟨W'.map (zeroSumOn I).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, hW'r]
    rfl
  · rintro v ⟨w, hw, rfl⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    have h := hW'on w hw hw0
    simp only [Set.mem_Iio, staticForm, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply',
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Submodule.subtype_apply] at h
    simp only [Submodule.subtype_apply]
    linarith

/-- The radii of the iteration, `R_j = e^{.94T + 40j + .02T(1 - 2^{-j})}`. -/
def iterRad (T : ℝ) (j : ℕ) : ℝ :=
  Real.exp (94 / 100 * T + 40 * j + T / 50 * (1 - (1 / 2 : ℝ) ^ j))

theorem iterRad_zero (T : ℝ) : iterRad T 0 = Real.exp (94 / 100 * T) := by
  simp [iterRad]

theorem one_le_iterRad {T : ℝ} (hT : 0 ≤ T) (j : ℕ) : 1 ≤ iterRad T j := by
  refine Real.one_le_exp ?_
  have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ T / 50 * (1 - (1 / 2 : ℝ) ^ j) := mul_nonneg (by positivity) (by linarith)
  positivity

theorem log_iterRad_succ_div (T : ℝ) (j : ℕ) :
    Real.log (iterRad T (j + 1) / iterRad T j) = 40 + T / 100 * (1 / 2 : ℝ) ^ j := by
  rw [iterRad, iterRad, ← Real.exp_sub, Real.log_exp, pow_succ]
  push_cast
  ring

theorem forty_le_log_iterRad {T : ℝ} (hT : 0 ≤ T) (j : ℕ) :
    40 ≤ Real.log (iterRad T (j + 1) / iterRad T j) := by
  rw [log_iterRad_succ_div]
  have : 0 ≤ T / 100 * (1 / 2 : ℝ) ^ j := by positivity
  linarith

theorem div_log_iterRad_le {T : ℝ} (hT : 0 ≤ T) (j : ℕ) :
    T / Real.log (iterRad T (j + 1) / iterRad T j) ≤ 100 * 2 ^ j := by
  rw [log_iterRad_succ_div, div_le_iff₀ (by positivity)]
  have h : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) ≤ 2 ^ j := by positivity
  nlinarith

/-- `R_j ≤ e^T` for `j ≤ ⌈10^{-4} T⌉` once `T ≥ 1112`. -/
theorem iterRad_le {T : ℝ} (hT : 1112 ≤ T) {j : ℕ} (hj : j ≤ ⌈T / 10000⌉₊) :
    iterRad T j ≤ Real.exp T := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (j : ℝ) < T / 10000 + 1 :=
    (Nat.cast_le.2 hj).trans_lt (Nat.ceil_lt_add_one (by positivity))
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  nlinarith

/-- The downward induction along the radii: `Q_j ≤ a 2^j + ε (1 + Q_{j+1})` for `j < N` and
`Q_N ≤ E` give `Q_0 ≤ 2 (a + 1) + ε^N E`, when `ε ≤ 1/4`. -/
theorem bound_of_recursion {Q : ℕ → ℝ} {a ε E : ℝ} {N : ℕ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hε4 : ε ≤ 1 / 4) (hstep : ∀ j, j + 1 ≤ N → Q j ≤ a * 2 ^ j + ε * (1 + Q (j + 1)))
    (hN : Q N ≤ E) : Q 0 ≤ 2 * (a + 1) + ε ^ N * E := by
  have key : ∀ k, k ≤ N → Q (N - k) ≤ 2 * (a + 1) * 2 ^ (N - k) + ε ^ k * E := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, one_mul]
      have : 0 ≤ 2 * (a + 1) * (2 : ℝ) ^ N := by positivity
      linarith
    | succ k ih =>
      intro hk
      have hj : N - (k + 1) + 1 = N - k := by omega
      have h1 := hstep (N - (k + 1)) (by omega)
      rw [hj] at h1
      have h2 := ih (by omega)
      set p : ℝ := 2 ^ (N - (k + 1)) with hp
      have hp1 : 1 ≤ p := one_le_pow₀ (by norm_num)
      have hpow : (2 : ℝ) ^ (N - k) = 2 * p := by rw [← hj, pow_succ, hp, mul_comm]
      rw [hpow] at h2
      have h3 : ε * Q (N - k) ≤ ε * (2 * (a + 1) * (2 * p) + ε ^ k * E) :=
        mul_le_mul_of_nonneg_left h2 hε
      have h4 : ε ≤ ε * p := le_mul_of_one_le_right hε hp1
      have h5 : ε * (2 * (a + 1) * (2 * p)) ≤ (a + 1) * p := by
        have : 0 ≤ (a + 1) * p := by positivity
        nlinarith
      have h6 : ε * p ≤ p := by nlinarith
      rw [pow_succ]
      nlinarith
  simpa using key N le_rfl

/-- **Iteration of radii** (lines 792–800): `Q_{e^{.94T}} = O(1)`, for disks with any centre. -/
theorem iterQ_bounded : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C₀ : ℝ, 0 < ν₀ ∧ 0 < C₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ c : Plane,
          iterQ g b Z x c (Real.exp (94 / 100 * Scales.T g)) ≤ C₀ := by
  intro b csep hb hcsep
  obtain ⟨ν₁, C, c, hν₁, hC, hc, hit⟩ := iteration b csep hb hcsep
  set c' := min 1 c with hc'
  have hc'0 : 0 < c' := lt_min one_pos hc
  set δ := c' * Real.exp (-100000) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set a := 100 * C / c' with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨min ν₁ (δ / C), 2 * (a + 1) + 1, lt_min hν₁ (by positivity), by positivity,
    fun ν hν hνle => ?_⟩
  have hν1 : ν ≤ ν₁ := hνle.trans (min_le_left _ _)
  have hCν : C * ν ≤ δ := by
    have := mul_le_mul_of_nonneg_left (hνle.trans (min_le_right _ _)) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  filter_upwards [hit ν hν hν1 δ hδ0, iterQ_le b csep hb hcsep ν,
    Scales.tendsto_T.eventually_ge_atTop 1112, self_mem_nhdsWithin]
    with g hitg hQle hT (hg : 0 < g) n Cs lam ε Z m x H c₀
  set T := Scales.T g with hTdef
  have hT0 : 0 ≤ T := by linarith
  set N := ⌈T / 10000⌉₊ with hN
  set ε' := (C * ν + δ) / c' with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hε'le : ε' ≤ Real.exp (-100000) := by
    rw [hε', div_le_iff₀ hc'0]
    linarith
  have hexp4 : Real.exp (-100000) ≤ 1 / 4 := by
    have h1 := Real.add_one_le_exp (100000 : ℝ)
    have h2 : Real.exp (-100000) * Real.exp 100000 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-100000)]
  have hstep : ∀ j, j + 1 ≤ N → iterQ g b Z x c₀ (iterRad T j) ≤
      a * 2 ^ j + ε' * (1 + iterQ g b Z x c₀ (iterRad T (j + 1))) := by
    intro j hj
    obtain ⟨W, hW, hWr, hWq⟩ :=
      exists_staticNeg_space g b Z x (sitesNear x c₀ (4 * iterRad T j))
    have key := hitg n Cs lam ε Z m x H c₀ (iterRad T (j + 1)) (iterRad T j) 0 W
      (Real.exp_pos _) (iterRad_le hT hj) (one_le_iterRad hT0 j) (forty_le_log_iterRad hT0 j)
      PosSemidef.zero
      (fun i j h => absurd rfl h) hW (by simpa only [sub_zero] using hWq)
    rw [penCost_zero hg H, mul_zero, zero_add, hWr] at key
    have hD := staticNeg_nonneg g b Z x (sitesNear x c₀ (4 * iterRad T j))
    have hP := excessInt_nonneg g b Z x (sitesNear x c₀ (4 * iterRad T j))
    have hgT : 0 ≤ g / T := div_nonneg hg.le hT0
    have hind : C * (T / Real.log (iterRad T (j + 1) / iterRad T j)) *
        (if Module.finrank ℝ W = 0 then (0 : ℝ) else 1) ≤ C * (100 * 2 ^ j) := by
      have h1 : 0 ≤ T / Real.log (iterRad T (j + 1) / iterRad T j) :=
        div_nonneg hT0 (by linarith [forty_le_log_iterRad hT0 j])
      have h2 := mul_le_mul_of_nonneg_left (div_log_iterRad_le hT0 j) hC.le
      split_ifs
      · rw [mul_zero]; positivity
      · rw [mul_one]; exact h2
    have hlow : c' * iterQ g b Z x c₀ (iterRad T j) ≤
        staticNeg g b Z x (sitesNear x c₀ (4 * iterRad T j)) +
          c * g / T * excessInt g b Z x (sitesNear x c₀ (4 * iterRad T j)) := by
      rw [iterQ, mul_add]
      have h1 : c' * staticNeg g b Z x (sitesNear x c₀ (4 * iterRad T j)) ≤
          staticNeg g b Z x (sitesNear x c₀ (4 * iterRad T j)) :=
        mul_le_of_le_one_left hD (min_le_left _ _)
      have h2 : c' * (g / T * excessInt g b Z x (sitesNear x c₀ (4 * iterRad T j))) ≤
          c * g / T * excessInt g b Z x (sitesNear x c₀ (4 * iterRad T j)) := by
        rw [show c * g / T * excessInt g b Z x (sitesNear x c₀ (4 * iterRad T j)) =
          c * (g / T * excessInt g b Z x (sitesNear x c₀ (4 * iterRad T j))) by ring]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hgT hP)
      linarith
    have hQ1 := iterQ_nonneg hg b Z x c₀ (iterRad T (j + 1))
    have hfin : c' * iterQ g b Z x c₀ (iterRad T j) ≤
        C * (100 * 2 ^ j) + (C * ν + δ) * (1 + iterQ g b Z x c₀ (iterRad T (j + 1))) := by
      linarith
    rw [← le_div_iff₀' hc'0] at hfin
    calc iterQ g b Z x c₀ (iterRad T j)
        ≤ (C * (100 * 2 ^ j) + (C * ν + δ) * (1 + iterQ g b Z x c₀ (iterRad T (j + 1)))) / c' :=
          hfin
      _ = a * 2 ^ j + ε' * (1 + iterQ g b Z x c₀ (iterRad T (j + 1))) := by
          rw [ha, hε']; field_simp
  have hNQ := hQle n Cs lam ε Z m x H c₀ (iterRad T N) (iterRad_le hT le_rfl)
  have hrec := bound_of_recursion (Q := fun j => iterQ g b Z x c₀ (iterRad T j)) ha0 hε'0
    (hε'le.trans hexp4) hstep hNQ
  simp only [iterRad_zero] at hrec
  have hεN : ε' ^ N * Real.exp (10 * T) ≤ 1 := by
    have h1 : ε' ^ N ≤ Real.exp (-100000) ^ N := pow_le_pow_left₀ hε'0 hε'le N
    have h2 : Real.exp (-100000) ^ N * Real.exp (10 * T) = Real.exp (-100000 * N + 10 * T) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have h3 : T / 10000 ≤ N := Nat.le_ceil _
    have h4 : Real.exp (-100000 * N + 10 * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc ε' ^ N * Real.exp (10 * T) ≤ Real.exp (-100000) ^ N * Real.exp (10 * T) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ 1 := h2 ▸ h4
  linarith

end LTSmallExp.Local
