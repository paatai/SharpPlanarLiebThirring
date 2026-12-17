import LTSmallExp.Comparison.TraceExp.AssemblyCoreDefs
import LTSmallExp.Comparison.TraceExp.AssemblySum

/-!
# Section 10: the summation over the bands, the sums of the band terms

(paper, lines 1866–1885.) For a family of bands with `AssemblyCore.Inputs`, the sums over `n ∈ A`
of the terms of one band with the weights `κ_n^r = e^{rdn}`:
* the right sides of (exc), (inner), (oneside), its full version and (offsum) bound the sums of
  `n_exc + Σ|A'_i|`, `Σ_i I_i`, `Σ_i (b_i + ch_i)`, `Σ_i (b_i + cb_i)` and of the band term of
  (offsum);
* `Σ_n κ_n^r Σ_i w(z_i)e_{iℓ} ≥ A⁻¹(Σ_i p_i^r e_i + Σ_n κ_n^r Σ_i w(z_i) gΣ_{j fast, s_ij ≤ 4d}
  L(v_ij)²)` and `Σ_n κ_n^r Σ_i e_{iℓ} ≤ 10A G` (`gain_core`);
* the fast part of the gain is at least `gΣ_{p_i < p_j, d < s_ij ≤ 4d} L(v_ij)² Γ_ij`, with
  `Γ_ij = Σ_{n : i active, j fast} κ_n^r w(z_i)`, and `p_i^r` is at most the favorable endpoints
  `Σ_{n : i, j active} κ_n^r w(z_i)` plus `Γ_ij`: in every band with `w(z_i) ≠ 0` the site `j` is
  active or fast;
* `G ≤ Σ_i p_i^r e_i + (1/2)Σ_{i ≠ j, s_ij ≤ d} min(p_i, p_j)^r L(v_ij)² min(v_ij, 1/s_ij) +
  Σ_{p_i < p_j, d < s_ij ≤ 4d} p_i^r L(v_ij)²` when `v_ij ≥ 1` for `s_ij ≤ d`;
* one faster witness per site bounds the second part of `G_*`: a pair with `d < s_ij ≤ 4d`, or
  `e_i ≥ c′L(v_ij)²/(g⁻¹ + s_ij)` for `s_ij > 4d` (`gain_witness_core`);
* `sum_rem_le`: the inequality of one band summed with the weights `rκ_n^r`. With
  `μ₀ = πc_Fλ/A`, the gain `−rμ₀(Σ_i p_i^r e_i + gΣ L(v_ij)²Γ_ij)` absorbs the adverse endpoints,
  the costs `C₀d^{−7}e^{−c_o dK}G` and `C₀g^{−C_F}d^{−5}λ^{3/2}Σ_n κ_n^r Σ_i e_{iℓ}`, both at most
  `rμ₀gG/8`, and `c′rG_*`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C besselK0 besselK1)
open LTFixedRank.Exps (r)

namespace AssemblyCore

variable {ι : Type*} [Fintype ι]

/-! ### From the sums over `ℤ` to the sums over `A` -/

/-- A finite part of a weighted sum over `ℤ` in `ℝ≥0∞`. -/
theorem sum_le_of_tsum_le {a x : ℤ → ℝ} {X : ℤ → ℝ≥0∞} {E : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hx : ∀ n, ENNReal.ofReal (x n) ≤ X n) (hE : 0 ≤ E)
    (h : ∑' n, ENNReal.ofReal (a n) * X n ≤ ENNReal.ofReal E) (A : Finset ℤ) :
    ∑ n ∈ A, a n * x n ≤ E := by
  have hT : ∑' n, ENNReal.ofReal (a n) * X n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hfin : ∀ n, ENNReal.ofReal (a n) * X n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hT (le_tsum (fun n => ENNReal.ofReal (a n) * X n) n)
  have hpt : ∀ n, a n * x n ≤ (ENNReal.ofReal (a n) * X n).toReal := by
    intro n
    rcases le_or_gt (a n * x n) 0 with hax | hax
    · exact hax.trans ENNReal.toReal_nonneg
    rw [← ENNReal.toReal_ofReal hax.le, ENNReal.ofReal_mul (ha n)]
    refine ENNReal.toReal_mono (hfin n) ?_
    gcongr
    exact hx n
  calc ∑ n ∈ A, a n * x n ≤ ∑ n ∈ A, (ENNReal.ofReal (a n) * X n).toReal :=
        Finset.sum_le_sum fun n _ => hpt n
    _ = (∑ n ∈ A, ENNReal.ofReal (a n) * X n).toReal :=
        (ENNReal.toReal_sum fun n _ => hfin n).symm
    _ ≤ (∑' n, ENNReal.ofReal (a n) * X n).toReal :=
        ENNReal.toReal_mono hT (sum_le_tsum A)
    _ ≤ (ENNReal.ofReal E).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = E := ENNReal.toReal_ofReal hE

/-! ### Pairs of sites -/

omit [Fintype ι] in
theorem sgap_symm (pl : ι → ℝ) (i j : ι) : sgap pl i j = sgap pl j i := by
  unfold sgap
  rw [show pl i / pl j = (pl j / pl i)⁻¹ by rw [inv_div], Real.log_inv, abs_neg]

omit [Fintype ι] in
theorem vdist_symm (pl : ι → ℝ) (x : ι → Plane) (i j : ι) : vdist pl x i j = vdist pl x j i := by
  unfold vdist
  rw [min_comm, dist_comm]

omit [Fintype ι] in
theorem sgap_of_eq {pl : ι → ℝ} {i j : ι} (h : pl i = pl j) (hj : 0 < pl j) : sgap pl i j = 0 := by
  rw [sgap, h, div_self hj.ne', Real.log_one, abs_zero]

omit [Fintype ι] in
/-- `min(p_i, p_j) = e^{−s_ij} max(p_i, p_j)`. -/
theorem min_eq_exp_neg_sgap_mul_max {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) (i j : ι) :
    min (pl i) (pl j) = Real.exp (-sgap pl i j) * max (pl i) (pl j) := by
  rcases lt_trichotomy (pl i) (pl j) with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le, sgap_eq_log_of_lt (hpl i) h, Real.exp_neg,
      Real.exp_log (div_pos (hpl j) (hpl i)), inv_div, div_mul_cancel₀ _ (hpl j).ne']
  · rw [min_eq_left h.le, max_eq_right h.le, sgap_of_eq h (hpl j), neg_zero, Real.exp_zero,
      one_mul, h]
  · rw [min_eq_right h.le, max_eq_left h.le, sgap_symm, sgap_eq_log_of_lt (hpl j) h, Real.exp_neg,
      Real.exp_log (div_pos (hpl i) (hpl j)), inv_div, div_mul_cancel₀ _ (hpl i).ne']

omit [Fintype ι] in
/-- `v_ij ≥ 1` for separated sites with `s_ij ≤ d ≤ 1/10` and `K ≥ e^{11/10}`. -/
theorem one_le_vdist {K d : ℝ} {pl : ι → ℝ} {x : ι → Plane} (hpl : ∀ i, 0 < pl i)
    (hd1 : d ≤ 1 / 10)
    (hsep : ∀ j j', j ≠ j' → Real.exp (-1) * K ≤ max (pl j) (pl j') * dist (x j) (x j'))
    (hK : Real.exp (11 / 10) ≤ K) {i j : ι} (hij : i ≠ j) (hs : sgap pl i j ≤ d) :
    1 ≤ vdist pl x i j := by
  rw [vdist, min_eq_exp_neg_sgap_mul_max hpl, mul_assoc]
  have h1 := hsep i j hij
  have h2 : Real.exp (-(1 / 10)) ≤ Real.exp (-sgap pl i j) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(1 / 10)) * (Real.exp (-1) * Real.exp (11 / 10)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  calc (1 : ℝ) = Real.exp (-(1 / 10)) * (Real.exp (-1) * Real.exp (11 / 10)) := h3.symm
    _ ≤ Real.exp (-sgap pl i j) * (max (pl i) (pl j) * dist (x i) (x j)) :=
        mul_le_mul h2 (le_trans (mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le) h1)
          (by positivity) (Real.exp_pos _).le

open Classical in
/-- Ordered pairs `i ≠ j` against the pairs `p_i < p_j`, for a symmetric nonnegative `m` and a
symmetric condition separating the poles: `(1/2) Σ_{i ≠ j} m_ij ≤ Σ_{p_i < p_j} m_ij`. -/
theorem half_sum_le_sum_lt (pl : ι → ℝ) (m : ι → ι → ℝ) (hm : ∀ i j, m i j = m j i)
    (hm0 : ∀ i j, 0 ≤ m i j) (P : ι → ι → Prop) (hP : ∀ i j, P i j → P j i)
    (hne : ∀ i j, P i j → pl i ≠ pl j) :
    (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ P i j then m i j else 0) ≤
      ∑ i, ∑ j, (if pl i < pl j ∧ P i j then m i j else 0) := by
  have hswap : ∑ i, ∑ j, (if pl i < pl j ∧ P i j then m i j else 0) =
      ∑ i, ∑ j, (if pl j < pl i ∧ P i j then m i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : pl j < pl i ∧ P j i
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hP j i h1.2⟩, hm]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨h2.1, hP i j h2.2⟩]
  have hpt : ∀ i j, (if i ≠ j ∧ P i j then m i j else 0) ≤
      (if pl i < pl j ∧ P i j then m i j else 0) + (if pl j < pl i ∧ P i j then m i j else 0) := by
    intro i j
    have h1 : 0 ≤ (if pl i < pl j ∧ P i j then m i j else 0) := by
      split_ifs
      · exact hm0 i j
      · exact le_rfl
    have h2 : 0 ≤ (if pl j < pl i ∧ P i j then m i j else 0) := by
      split_ifs
      · exact hm0 i j
      · exact le_rfl
    by_cases h : i ≠ j ∧ P i j
    · rw [ite_eq_left h]
      rcases lt_or_gt_of_ne (hne i j h.2) with h3 | h3
      · rw [ite_eq_left ⟨h3, h.2⟩]
        linarith
      · rw [ite_eq_left (show pl j < pl i ∧ P i j from ⟨h3, h.2⟩)]
        linarith
    · rw [ite_eq_right h]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  simp only [Finset.sum_add_distrib] at hsum
  rw [← hswap] at hsum
  linarith

open Classical in
/-- `G` against the energies, the pairs with `s_ij ≤ d` and the pairs `p_i < p_j` with
`d < s_ij ≤ 4d`, when `v_ij ≥ 1` for `i ≠ j`, `s_ij ≤ d ≤ 1`. -/
theorem offG_le {g d : ℝ} {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) (x : ι → Plane)
    (C u : ι → Plane → ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hv : ∀ i j, i ≠ j → sgap pl i j ≤ d → 1 ≤ vdist pl x i j) :
    offG g d pl x C u ≤
      ∑ i, pl i ^ r g * respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) (u i) +
      (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ d then
          min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
            minInv (vdist pl x i j) (sgap pl i j) else 0) +
      ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
          pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := by
  set m : ι → ι → ℝ := fun i j => min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 with hmdef
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j =>
    mul_nonneg (Real.rpow_nonneg (le_min (hpl i).le (hpl j).le) _) (sq_nonneg _)
  have hm : ∀ i j, m i j = m j i := fun i j => by
    simp only [hmdef, min_comm (pl i), vdist_symm pl x i j]
  have hsplit : ∀ i j, (if i ≠ j ∧ sgap pl i j ≤ 4 * d then m i j else 0) =
      (if i ≠ j ∧ sgap pl i j ≤ d then m i j else 0) +
        (if i ≠ j ∧ (d < sgap pl i j ∧ sgap pl i j ≤ 4 * d) then m i j else 0) := by
    intro i j
    by_cases hij : i ≠ j
    · by_cases hs : sgap pl i j ≤ d
      · rw [ite_eq_left ⟨hij, by linarith⟩, ite_eq_left ⟨hij, hs⟩,
          ite_eq_right fun h => absurd h.2.1 (not_lt.2 hs), add_zero]
      · replace hs := not_le.1 hs
        by_cases hs4 : sgap pl i j ≤ 4 * d
        · rw [ite_eq_left ⟨hij, hs4⟩, ite_eq_right fun h => absurd h.2 (not_le.2 hs),
            ite_eq_left ⟨hij, hs, hs4⟩, zero_add]
        · rw [ite_eq_right fun h => hs4 h.2, ite_eq_right fun h => absurd h.2 (not_le.2 hs),
            ite_eq_right fun h => hs4 h.2.2, add_zero]
    · rw [ite_eq_right fun h => hij h.1, ite_eq_right fun h => hij h.1, ite_eq_right fun h => hij h.1, add_zero]
  have hnear : ∀ i j, (if i ≠ j ∧ sgap pl i j ≤ d then m i j else 0) ≤
      (if i ≠ j ∧ sgap pl i j ≤ d then
        min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
          minInv (vdist pl x i j) (sgap pl i j) else 0) := by
    intro i j
    split_ifs with h
    · have hv1 := hv i j h.1 h.2
      have hmi : 1 ≤ minInv (vdist pl x i j) (sgap pl i j) := by
        unfold minInv
        split_ifs with hs0
        · exact hv1
        · have hs : 0 < sgap pl i j := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs0)
          exact le_min hv1 ((one_le_div hs).2 (by linarith [h.2]))
      exact le_mul_of_one_le_right (hm0 i j) hmi
    · exact le_rfl
  have hfar := half_sum_le_sum_lt pl m hm hm0 (fun i j => d < sgap pl i j ∧ sgap pl i j ≤ 4 * d)
    (fun i j h => by rwa [sgap_symm pl j i]) (fun i j h e => by
      have := sgap_of_eq e (hpl j)
      linarith [h.1])
  have hfar' : ∑ i, ∑ j, (if pl i < pl j ∧ (d < sgap pl i j ∧ sgap pl i j ≤ 4 * d) then
      m i j else 0) = ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp only [hmdef, min_eq_left h.1.le]
    · rfl
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hnear i j
  have hE : ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * d then m i j else 0) =
      ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ d then m i j else 0) +
        ∑ i, ∑ j, (if i ≠ j ∧ (d < sgap pl i j ∧ sgap pl i j ≤ 4 * d) then m i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hsplit i j
  have hG : offG g d pl x C u =
      ∑ i, pl i ^ r g * respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) (u i) +
        (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * d then m i j else 0) := rfl
  rw [hG, hE]
  have hfar2 : (1 / 2) * ∑ i, ∑ j,
      (if i ≠ j ∧ (d < sgap pl i j ∧ sgap pl i j ≤ 4 * d) then m i j else 0) ≤
      ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := by
    rw [← hfar']
    convert hfar
  linarith

open Classical in
theorem offG_nonneg {g d Mc : ℝ} {pl : ι → ℝ} (x : ι → Plane) {C : ι → Plane → ℝ}
    (u : ι → Plane → ℝ) (hg : 0 ≤ g) (hC : ∀ j, CoreBounds g Mc (pl j) (x j) (C j)) :
    0 ≤ offG g d pl x C u := by
  have hpl : ∀ i, 0 < pl i := fun i => (hC i).pos
  have h1 : 0 ≤ ∑ i, pl i ^ r g * respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) (u i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hpl i).le _)
      (respEnergy_nonneg (fun y => fastWeight_nonneg hg hC _ y) _)
  have h2 : 0 ≤ ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * d then
      min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (le_min (hpl i).le (hpl j).le) _) (sq_nonneg _)
      · exact le_rfl
  have hG : offG g d pl x C u =
      ∑ i, pl i ^ r g * respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) (u i) +
        (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * d then
          min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := rfl
  rw [hG]
  linarith

/-! ### The gain against the pairs -/

open Classical in
/-- The fast part of the gain against the pairs `p_i < p_j`, `d < s_ij ≤ 4d`:
`Σ_n κ_n Σ_{i active} w_i gΣ_{j fast, s_ij ≤ 4d} L(v_ij)² ≥ gΣ_{i,j} L(v_ij)² Γ_ij`. -/
theorem gain_pairs_le {g d : ℝ} {pl : ι → ℝ} {x : ι → Plane} {A : Finset ℤ}
    (act F : ℤ → Finset ι) (κ : ℤ → ℝ) (w : ℤ → ι → ℝ) (hg : 0 ≤ g) (hκ : ∀ n, 0 ≤ κ n)
    (hw : ∀ n i, 0 ≤ w n i) :
    g * ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        Lfun (vdist pl x i j) ^ 2 *
          ∑ n ∈ A, (if i ∈ act n ∧ j ∈ F n then κ n * w n i else 0) else 0) ≤
      ∑ n ∈ A, κ n * ∑ i ∈ act n, w n i *
        (g * ∑ j ∈ (F n).filter (fun j => sgap pl i j ≤ 4 * d), Lfun (vdist pl x i j) ^ 2) := by
  set T : ℤ → ι → ι → ℝ := fun n i j =>
    if (pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d) ∧ (i ∈ act n ∧ j ∈ F n) then
      g * (Lfun (vdist pl x i j) ^ 2 * (κ n * w n i)) else 0 with hTdef
  have hL : g * ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        Lfun (vdist pl x i j) ^ 2 *
          ∑ n ∈ A, (if i ∈ act n ∧ j ∈ F n then κ n * w n i else 0) else 0) =
      ∑ i, ∑ j, ∑ n ∈ A, T n i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hP : pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d
    · rw [ite_eq_left hP, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hc : i ∈ act n ∧ j ∈ F n
      · rw [ite_eq_left hc, hTdef]
        simp only
        rw [ite_eq_left ⟨hP, hc⟩]
      · rw [ite_eq_right hc, hTdef]
        simp only
        rw [ite_eq_right fun h => hc h.2]
        ring
    · rw [ite_eq_right hP, mul_zero]
      refine (Finset.sum_eq_zero fun n _ => ?_).symm
      rw [hTdef]
      simp only
      rw [ite_eq_right fun h => hP h.1]
  have hswap : ∑ i, ∑ j, ∑ n ∈ A, T n i j = ∑ n ∈ A, ∑ i, ∑ j, T n i j :=
    calc ∑ i, ∑ j, ∑ n ∈ A, T n i j = ∑ i, ∑ n ∈ A, ∑ j, T n i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ n ∈ A, ∑ i, ∑ j, T n i j := Finset.sum_comm
  have hn : ∀ n ∈ A, ∑ i, ∑ j, T n i j ≤ κ n * ∑ i ∈ act n, w n i *
      (g * ∑ j ∈ (F n).filter (fun j => sgap pl i j ≤ 4 * d), Lfun (vdist pl x i j) ^ 2) := by
    intro n _
    have e1 : ∑ i, ∑ j, T n i j = ∑ i ∈ act n, ∑ j, T n i j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hTdef]
      simp only
      rw [ite_eq_right fun h => hi h.2.1]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have e2 : ∑ j, T n i j =
        ∑ j ∈ (F n).filter (fun j => sgap pl i j ≤ 4 * d), T n i j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      rw [hTdef]
      simp only
      exact ite_eq_right fun h => hj (Finset.mem_filter.2 ⟨h.2.2, h.1.2.2⟩)
    rw [e2]
    calc ∑ j ∈ (F n).filter (fun j => sgap pl i j ≤ 4 * d), T n i j
        ≤ ∑ j ∈ (F n).filter (fun j => sgap pl i j ≤ 4 * d),
            g * (Lfun (vdist pl x i j) ^ 2 * (κ n * w n i)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hTdef]
          simp only
          split_ifs
          · exact le_rfl
          · have := hκ n
            have := hw n i
            positivity
      _ = κ n * (w n i * (g * ∑ j ∈ (F n).filter (fun j => sgap pl i j ≤ 4 * d),
            Lfun (vdist pl x i j) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hswap]
  exact Finset.sum_le_sum hn

open Classical in
/-- The favorable endpoints and the fast bands cover `p_i^r` for `p_i < p_j`, `d < s_ij ≤ 4d`. -/
theorem cover_le {r d : ℝ} {pl : ι → ℝ} {A : Finset ℤ} {act F : ℤ → Finset ι}
    (hpl : ∀ i, 0 < pl i) (hd : 0 < d)
    (hact : ∀ n i, i ∈ act n ↔ |Real.log (pl i) - d * n| ≤ 2 * d)
    (hA : ∀ n i, i ∈ act n → n ∈ A)
    (hF : ∀ (n : ℤ) j, 2 * d < Real.log (pl j) - d * n → j ∈ F n)
    {i j : ι} (hij : pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d) :
    pl i ^ r ≤ ∑ n ∈ A, (if i ∈ act n ∧ j ∈ act n then
        Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) else 0) +
      ∑ n ∈ A, (if i ∈ act n ∧ j ∈ F n then
        Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) else 0) := by
  have hsum := AssemblySum.sum_bands_weight hpl hd (r := r) hact hA
    (fun i' => if i' = i then (1 : ℝ) else 0)
  have hl : ∀ n, ∑ i' ∈ act n, bandWeight r d (Real.log (pl i') - d * n) *
      (if i' = i then (1 : ℝ) else 0) =
      if i ∈ act n then bandWeight r d (Real.log (pl i) - d * n) else 0 := by
    intro n
    simp only [mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq' _ _ _
  have hr : ∑ i', pl i' ^ r * (if i' = i then (1 : ℝ) else 0) = pl i ^ r := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ i)
  simp only [hl, hr] at hsum
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have hw0 := bandWeight_nonneg r d (Real.log (pl i) - d * n)
  have he0 := (Real.exp_pos (r * (d * n))).le
  have h00 : 0 ≤ Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) :=
    mul_nonneg he0 hw0
  by_cases hi : i ∈ act n
  · rw [ite_eq_left hi]
    by_cases hw : bandWeight r d (Real.log (pl i) - d * n) = 0
    · rw [hw]
      simp
    · have hz : |Real.log (pl i) - d * n| ≤ 11 / 20 * d := by
        by_contra hc
        exact hw (AssemblySum.bandWeight_eq_zero hd (not_le.1 hc))
      have hs : sgap pl i j = Real.log (pl j) - Real.log (pl i) := by
        rw [sgap_eq_log_of_lt (hpl i) hij.1, Real.log_div (hpl j).ne' (hpl i).ne']
      obtain ⟨hz1, hz2⟩ := abs_le.1 hz
      by_cases hj : Real.log (pl j) - d * n ≤ 2 * d
      · have hja : j ∈ act n := (hact n j).2 (abs_le.2 ⟨by linarith [hij.2.1], hj⟩)
        rw [ite_eq_left ⟨hi, hja⟩]
        have h2 : 0 ≤ (if i ∈ act n ∧ j ∈ F n then
            Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) else 0) := by
          split_ifs
          · exact h00
          · exact le_rfl
        linarith
      · have hjF : j ∈ F n := hF n j (not_le.1 hj)
        rw [ite_eq_left (show i ∈ act n ∧ j ∈ F n from ⟨hi, hjF⟩)]
        have h1 : 0 ≤ (if i ∈ act n ∧ j ∈ act n then
            Real.exp (r * (d * n)) * bandWeight r d (Real.log (pl i) - d * n) else 0) := by
          split_ifs
          · exact h00
          · exact le_rfl
        linarith
  · rw [ite_eq_right hi, mul_zero, ite_eq_right fun h => hi h.1, ite_eq_right fun h => hi h.1, add_zero]

open Classical in
/-- The adverse and favorable endpoints of the pairs with `d < s_ij ≤ 4d` and the fast part of
the gain: `a ≤ μ/4`, `μ ≤ b` and the covering `p_i^r ≤ Φ_ij + Γ_ij` leave `−(3μ/4) p_i^r L_ij`. -/
theorem pair_gain_le {d a b μ : ℝ} {pl : ι → ℝ} (L pr : ι → ι → ℝ) (Fav Gn : ι → ι → ℝ)
    (ha : a ≤ μ / 4) (hb : μ ≤ b) (hμ : 0 ≤ μ) (hL : ∀ i j, 0 ≤ L i j) (hpr : ∀ i j, 0 ≤ pr i j)
    (hFav : ∀ i j, 0 ≤ Fav i j)
    (hcov : ∀ i j, pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d →
      pr i j ≤ Fav i j + Gn i j) :
    ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        L i j * (a * pr i j - b * Fav i j) else 0) -
      μ * ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        L i j * Gn i j else 0) ≤
      -(3 * μ / 4) * ∑ i, ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
        pr i j * L i j else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hP
  · have hc := hcov i j hP
    have e1 : L i j * (a * pr i j) ≤ L i j * (μ / 4 * pr i j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (hpr i j)) (hL i j)
    have e2 : L i j * (μ * Fav i j) ≤ L i j * (b * Fav i j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (hFav i j)) (hL i j)
    have e3 : L i j * (μ * pr i j) ≤ L i j * (μ * (Fav i j + Gn i j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hμ) (hL i j)
    linarith
  · simp

/-! ### The witnesses of `G_*` -/

open Classical in
/-- One faster witness per site: `c′gλ max_{j : p_j > e^d p_i} L(v_ij)²/(1 + s_ij) ≤
(μ₀/2) e_i + (μ₀g/2) Σ_{j : p_i < p_j, d < s_ij ≤ 4d} L(v_ij)²`. -/
theorem witness_le {g d lam c' cw μ₀ : ℝ} {pl : ι → ℝ} {x : ι → Plane} (e : ι → ℝ) (i : ι)
    (hpl : ∀ i, 0 < pl i) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (hc' : 0 ≤ c') (hcw : 0 < cw) (hμ₀ : 0 ≤ μ₀) (he : 0 ≤ e i)
    (h1 : c' * g * lam ≤ μ₀ * g / 2) (h2 : c' * lam ≤ μ₀ / 2 * cw)
    (hwit : ∀ j, Real.exp (4 * d) * pl i < pl j →
      cw * Lfun (vdist pl x i j) ^ 2 / (g⁻¹ + sgap pl i j) ≤ e i) :
    c' * g * lam * (⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) ≤
      μ₀ / 2 * e i + μ₀ * g / 2 * ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧
        sgap pl i j ≤ 4 * d then Lfun (vdist pl x i j) ^ 2 else 0) := by
  have hS0 : 0 ≤ ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
      Lfun (vdist pl x i j) ^ 2 else 0) :=
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hR0 : 0 ≤ μ₀ / 2 * e i := by positivity
  have hR1 : 0 ≤ μ₀ * g / 2 * ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
      Lfun (vdist pl x i j) ^ 2 else 0) := by positivity
  rcases isEmpty_or_nonempty {j : ι // Real.exp d * pl i < pl j} with hE | hN
  · rw [Real.iSup_of_isEmpty, mul_zero]
    linarith
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : ι // Real.exp d * pl i < pl j} =>
    Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j))
  rw [← hj]
  have hij : Real.exp d * pl i < pl j := j.2
  have hlt : pl i < pl j :=
    lt_of_le_of_lt (le_mul_of_one_le_left (hpl i).le (Real.one_le_exp hd)) hij
  have hs : sgap pl i j = Real.log (pl j) - Real.log (pl i) := by
    rw [sgap_eq_log_of_lt (hpl i) hlt, Real.log_div (hpl j).ne' (hpl i).ne']
  have hds : d < sgap pl i j := by
    rw [hs]
    have := Real.log_lt_log (by have := hpl i; positivity) hij
    rw [Real.log_mul (Real.exp_pos d).ne' (hpl i).ne', Real.log_exp] at this
    linarith
  have hL0 : 0 ≤ Lfun (vdist pl x i (j : ι)) ^ 2 := sq_nonneg _
  have hs0 : 0 ≤ sgap pl i j := abs_nonneg _
  by_cases h4 : sgap pl i j ≤ 4 * d
  · have hterm : Lfun (vdist pl x i (j : ι)) ^ 2 ≤ ∑ j', (if pl i < pl j' ∧ d < sgap pl i j' ∧
        sgap pl i j' ≤ 4 * d then Lfun (vdist pl x i j') ^ 2 else 0) := by
      have := Finset.single_le_sum (f := fun j' => if pl i < pl j' ∧ d < sgap pl i j' ∧
        sgap pl i j' ≤ 4 * d then Lfun (vdist pl x i j') ^ 2 else 0)
        (fun j' _ => by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl) (Finset.mem_univ (j : ι))
      rwa [ite_eq_left ⟨hlt, hds, h4⟩] at this
    have hdiv : Lfun (vdist pl x i (j : ι)) ^ 2 / (1 + sgap pl i j) ≤
        Lfun (vdist pl x i (j : ι)) ^ 2 := div_le_self hL0 (by linarith)
    have hμg : 0 ≤ μ₀ * g / 2 := by positivity
    calc c' * g * lam * (Lfun (vdist pl x i (j : ι)) ^ 2 / (1 + sgap pl i j))
        ≤ c' * g * lam * Lfun (vdist pl x i (j : ι)) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ μ₀ * g / 2 * Lfun (vdist pl x i (j : ι)) ^ 2 := mul_le_mul_of_nonneg_right h1 hL0
      _ ≤ μ₀ * g / 2 * ∑ j', (if pl i < pl j' ∧ d < sgap pl i j' ∧
          sgap pl i j' ≤ 4 * d then Lfun (vdist pl x i j') ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left hterm hμg
      _ ≤ _ := by linarith
  · replace h4 := not_le.1 h4
    have h4' : Real.exp (4 * d) * pl i < pl j := by
      rw [hs] at h4
      calc Real.exp (4 * d) * pl i
          < Real.exp (Real.log (pl j) - Real.log (pl i)) * pl i :=
            mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 h4) (hpl i)
        _ = pl j := by
            rw [Real.exp_sub, Real.exp_log (hpl i), Real.exp_log (hpl j),
              div_mul_cancel₀ _ (hpl i).ne']
    have hw := hwit j h4'
    have hgs : g * (Lfun (vdist pl x i (j : ι)) ^ 2 / (1 + sgap pl i j)) ≤
        Lfun (vdist pl x i (j : ι)) ^ 2 / (g⁻¹ + sgap pl i j) := by
      have hgi : 0 < g⁻¹ + sgap pl i j := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hgi]
      have e : g * Lfun (vdist pl x i (j : ι)) ^ 2 * (g⁻¹ + sgap pl i j) =
          Lfun (vdist pl x i (j : ι)) ^ 2 + g * (sgap pl i j * Lfun (vdist pl x i (j : ι)) ^ 2) := by
        field_simp
      have e2 : g * (sgap pl i j * Lfun (vdist pl x i (j : ι)) ^ 2) ≤
          sgap pl i j * Lfun (vdist pl x i (j : ι)) ^ 2 :=
        mul_le_of_le_one_left (by positivity) hg1
      rw [e]
      nlinarith
    have hq : c' * lam / cw ≤ μ₀ / 2 := (div_le_iff₀ hcw).2 h2
    calc c' * g * lam * (Lfun (vdist pl x i (j : ι)) ^ 2 / (1 + sgap pl i j))
        = c' * lam * (g * (Lfun (vdist pl x i (j : ι)) ^ 2 / (1 + sgap pl i j))) := by ring
      _ ≤ c' * lam * (Lfun (vdist pl x i (j : ι)) ^ 2 / (g⁻¹ + sgap pl i j)) :=
          mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = c' * lam / cw * (cw * Lfun (vdist pl x i (j : ι)) ^ 2 / (g⁻¹ + sgap pl i j)) := by
          field_simp
      _ ≤ c' * lam / cw * e i := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ μ₀ / 2 * e i := mul_le_mul_of_nonneg_right hq he
      _ ≤ _ := by linarith

open Classical in
/-- The witnesses of `G_*` summed over the sites with the weights `p_i^r`. -/
theorem witness_sum_le {g d lam c' cw μ₀ : ℝ} {pl : ι → ℝ} {x : ι → Plane} (e : ι → ℝ)
    (hpl : ∀ i, 0 < pl i) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (hc' : 0 ≤ c') (hcw : 0 < cw) (hμ₀ : 0 ≤ μ₀) (he : ∀ i, 0 ≤ e i)
    (h1 : c' * g * lam ≤ μ₀ * g / 2) (h2 : c' * lam ≤ μ₀ / 2 * cw)
    (hwit : ∀ i j, Real.exp (4 * d) * pl i < pl j →
      cw * Lfun (vdist pl x i j) ^ 2 / (g⁻¹ + sgap pl i j) ≤ e i) :
    c' * (g * lam * ∑ i, pl i ^ r g * ⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) ≤
      μ₀ / 2 * ∑ i, pl i ^ r g * e i + μ₀ * g / 2 * ∑ i, ∑ j,
        (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
          pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (witness_le e i hpl hg hg1 hd hlam hc' hcw hμ₀ (he i) h1 h2
      (hwit i)) (Real.rpow_nonneg (hpl i).le (r g))
  have e1 : c' * (g * lam * ∑ i, pl i ^ r g * ⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) =
      ∑ i, pl i ^ r g * (c' * g * lam * ⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ i, pl i ^ r g * (μ₀ / 2 * e i + μ₀ * g / 2 * ∑ j,
        (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
          Lfun (vdist pl x i j) ^ 2 else 0)) =
      μ₀ / 2 * (pl i ^ r g * e i) + μ₀ * g / 2 * ∑ j,
        (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
          pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := by
    intro i
    have e3 : pl i ^ r g * ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
          Lfun (vdist pl x i j) ^ 2 else 0) =
        ∑ j, (if pl i < pl j ∧ d < sgap pl i j ∧ sgap pl i j ≤ 4 * d then
          pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [← e3]
    ring
  rw [e1]
  refine hs.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- `B g^{−(a+N)} E ≤ 1` gives `B g^{−N} E ≤ g^a`. -/
theorem le_rpow_of_mul_rpow_le {g a N B E : ℝ} (hg : 0 < g) (h : B * g ^ (-(a + N)) * E ≤ 1) :
    B * g ^ (-N) * E ≤ g ^ a := by
  have ha := Real.rpow_pos_of_pos hg a
  have e : g ^ (-N) = g ^ (-(a + N)) * g ^ a := by
    rw [← Real.rpow_add hg]
    congr 1
    ring
  calc B * g ^ (-N) * E = (B * g ^ (-(a + N)) * E) * g ^ a := by rw [e]; ring
    _ ≤ 1 * g ^ a := mul_le_mul_of_nonneg_right h ha.le
    _ = g ^ a := one_mul _

/-! ### The sums of the band terms -/

section Inputs

variable {g M : ℝ} {κc : BandConsts} {Cu Cψ CM C₁ c₁ ε' Mc cu Cu' R₀ CF cF cQ co ci : ℝ}
  {S : ℤ → BandSites ι} {pl : ι → ℝ} {x : ι → Plane} {Cc u : ι → Plane → ℝ}
  {P : ℤ → ElimChoice} {A : Finset ℤ} {Ein Eexc Eh Eb Dp : ℝ}
  (h : Inputs g M κc Cu Cψ CM C₁ c₁ ε' Mc cu Cu' R₀ CF cF cQ co ci S pl x Cc u P A Ein Eexc Eh
    Eb Dp)
include h

theorem log_div_bandMom (i : ι) (n : ℤ) :
    Real.log (pl i / bandMom g n) = Real.log (pl i) - Scales.d₀' g * n := by
  rw [bandMom, Real.log_div (h.core i).pos.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem eBand_eq (n : ℤ) (i : ι) :
    (S n).eBand κc i = respEnergy (bandMom g n)
      (fastWeight g Cc (bandFastSet (Scales.d₀' g) (bandMom g n) pl)) (u i) := by
  show respEnergy (S n).κ (fastWeight (S n).g (S n).C (S n).fast) ((S n).poleField κc i) = _
  rw [h.κ_eq n, h.g_eq n, h.C_eq n, h.fast_eq n, h.poleField_eq n i]

theorem sum_excN (hr : 0 ≤ r g) (hE : 0 ≤ Eexc) :
    ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) * excN g M κc S P n ≤ Eexc :=
  sum_le_of_tsum_le (fun _ => mul_nonneg hr (Real.exp_pos _).le) (fun _ => le_rfl) hE h.exc A

theorem sum_inN (hr : 0 ≤ r g) (hE : 0 ≤ Ein) :
    ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) * inN S n ≤ Ein :=
  sum_le_of_tsum_le (fun _ => mul_nonneg hr (Real.exp_pos _).le) (fun _ => le_rfl) hE h.inner A

theorem sum_hN (hE : 0 ≤ Eh) :
    ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * hN g S pl n ≤ Eh := by
  refine sum_le_of_tsum_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hE h.oneside A
  have hb : ∀ i : ↥(S n).active, 0 ≤ (S n).ext.bSum (fun j => pl j.1 / bandMom g n) i :=
    fun i => tsum_nonneg fun _ => sq_nonneg _
  rw [hN, ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (hb i) ENNReal.toReal_nonneg]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_add (hb i) ENNReal.toReal_nonneg]
  exact add_le_add le_rfl ENNReal.ofReal_toReal_le

theorem sum_bN (hE : 0 ≤ Eb) :
    ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * bN g S pl n ≤ Eb := by
  refine sum_le_of_tsum_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hE h.oneside_full A
  have hb : ∀ i : ↥(S n).active, 0 ≤ (S n).ext.bSum (fun j => pl j.1 / bandMom g n) i :=
    fun i => tsum_nonneg fun _ => sq_nonneg _
  rw [bN, ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (hb i) ENNReal.toReal_nonneg]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_add (hb i) ENNReal.toReal_nonneg]
  exact add_le_add le_rfl ENNReal.ofReal_toReal_le

theorem sum_offN
    (hE : 0 ≤ Real.exp (-(co * Scales.d₀' g * Scales.K g)) *
      (offG g (Scales.d₀' g) pl x Cc u + Dp)) :
    ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * offN κc S n ≤
      Real.exp (-(co * Scales.d₀' g * Scales.K g)) * (offG g (Scales.d₀' g) pl x Cc u + Dp) :=
  sum_le_of_tsum_le (fun _ => (Real.exp_pos _).le) (fun _ => ENNReal.ofReal_toReal_le) hE
    h.offsum A

/-- The gain from below (`gain_core`, `AssemblySum.gain_sum_lower`). -/
theorem sum_gainN_ge {Ag : ℝ} (hd : 0 < Scales.d₀' g)
    (hgc : ∀ n, ∀ i ∈ (S n).active,
      Ag⁻¹ * (respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
        gainSum g (Scales.d₀' g) (bandMom g n) pl x i) ≤ (S n).eBand κc i) :
    Ag⁻¹ * (∑ i, pl i ^ r g *
        respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
      ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
        bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) *
          gainSum g (Scales.d₀' g) (bandMom g n) pl x i) ≤
      ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * gainN g κc S pl n :=
  AssemblySum.gain_sum_lower (fun i => (h.core i).pos) hd h.active_iff h.mem_A _
    (fun n i => gainSum g (Scales.d₀' g) (bandMom g n) pl x i) (fun n i => (S n).eBand κc i)
    fun n _ i hi => hgc n i hi

open Classical in
/-- The band energies from above: `Σ_n κ_n^r Σ_i e_{iℓ} ≤ 10A G` (`gain_core`,
`AssemblySum.gain_sum_upper`, `AssemblySum.sum_bands_fast_le`). -/
theorem sum_eSum_le {Ag : ℝ} (hAg : 0 ≤ Ag) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 0 < Scales.d₀' g)
    (hrd : r g * Scales.d₀' g ≤ 1 / 10)
    (hgc : ∀ n, ∀ i ∈ (S n).active, (S n).eBand κc i ≤
      Ag * (respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
        gainSum g (Scales.d₀' g) (bandMom g n) pl x i)) :
    ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * (S n).eSum κc ≤
      10 * Ag * offG g (Scales.d₀' g) pl x Cc u := by
  have hpl : ∀ i, 0 < pl i := fun i => (h.core i).pos
  have hr : 0 ≤ r g := by show 0 ≤ 2 * g; linarith
  have he : ∀ i, 0 ≤ respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) :=
    fun i => respEnergy_nonneg (fun y => fastWeight_nonneg hg.le h.core _ y) _
  have h1 := AssemblySum.gain_sum_upper hpl hr hd hrd (A := A) h.active_iff hAg _ he
    (fun n i => gainSum g (Scales.d₀' g) (bandMom g n) pl x i) (fun n i => (S n).eBand κc i)
    fun n _ i hi => hgc n i hi
  have h2 := AssemblySum.sum_bands_fast_le hpl hr hd hrd A h.active_iff
    (fast := fun n => bandFastSet (Scales.d₀' g) (bandMom g n) pl)
    (fun n j hj => by
      have := (Finset.mem_filter.1 hj).2
      rwa [log_div_bandMom h] at this)
    (fun i j => Lfun (vdist pl x i j) ^ 2) (fun i j => sq_nonneg _)
  set m : ι → ι → ℝ := fun i j => min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 with hmdef
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j =>
    mul_nonneg (Real.rpow_nonneg (le_min (hpl i).le (hpl j).le) _) (sq_nonneg _)
  have hm : ∀ i j, m i j = m j i := fun i j => by
    simp only [hmdef, min_comm (pl i), vdist_symm pl x i j]
  have h3 := AssemblySum.sum_lt_le_half pl m hm hm0 (fun i j => sgap pl i j ≤ 4 * Scales.d₀' g)
    (fun i j hij => by rwa [sgap_symm pl j i])
  have h3' : ∑ i, ∑ j, (if pl i < pl j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then
      pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) ≤
      (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0) := by
    refine le_trans (le_of_eq ?_) (le_trans h3 (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : pl i < pl j ∧ sgap pl i j ≤ 4 * Scales.d₀' g
      · rw [ite_eq_left hc, ite_eq_left hc]
        simp only [hmdef, min_eq_left hc.1.le]
      · rw [ite_eq_right hc, ite_eq_right hc]
    · refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      by_cases hc : i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g
      · simp only [ite_eq_left hc]
      · simp only [ite_eq_right hc]
  have h5 : ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
      gainSum g (Scales.d₀' g) (bandMom g n) pl x i =
      g * ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
        ∑ j ∈ (bandFastSet (Scales.d₀' g) (bandMom g n) pl).filter
          (fun j => sgap pl i j ≤ 4 * Scales.d₀' g), Lfun (vdist pl x i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [gainSum, ← Finset.mul_sum]
    ring
  have hm2 : 0 ≤ ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hm0 i j
      · exact le_rfl
  have hT : ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
      gainSum g (Scales.d₀' g) (bandMom g n) pl x i ≤
      10 * ((1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0)) := by
    rw [h5]
    have h6 : ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
        ∑ j ∈ (bandFastSet (Scales.d₀' g) (bandMom g n) pl).filter
          (fun j => sgap pl i j ≤ 4 * Scales.d₀' g), Lfun (vdist pl x i j) ^ 2 ≤
        10 * ((1 / 2) * ∑ i, ∑ j,
          (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0)) := by
      refine le_trans h2 ?_
      linarith
    have h7 : 0 ≤ 10 * ((1 / 2) * ∑ i, ∑ j,
        (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0)) := by positivity
    calc g * ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
          ∑ j ∈ (bandFastSet (Scales.d₀' g) (bandMom g n) pl).filter
            (fun j => sgap pl i j ≤ 4 * Scales.d₀' g), Lfun (vdist pl x i j) ^ 2
        ≤ g * (10 * ((1 / 2) * ∑ i, ∑ j,
          (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0))) :=
          mul_le_mul_of_nonneg_left h6 hg.le
      _ ≤ _ := mul_le_of_le_one_left h7 hg1
  have hG : offG g (Scales.d₀' g) pl x Cc u =
      ∑ i, pl i ^ r g *
        respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
        (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0) := rfl
  calc ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * (S n).eSum κc
      ≤ Ag * (10 * ∑ i, pl i ^ r g *
          respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
          gainSum g (Scales.d₀' g) (bandMom g n) pl x i) := h1
    _ ≤ Ag * (10 * ∑ i, pl i ^ r g *
          respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
        10 * ((1 / 2) * ∑ i, ∑ j,
          (if i ≠ j ∧ sgap pl i j ≤ 4 * Scales.d₀' g then m i j else 0))) := by gcongr
    _ = 10 * Ag * offG g (Scales.d₀' g) pl x Cc u := by
        rw [hG]
        ring

open Classical in
/-- **The summation over the bands for one family of bands** (lines 1847–1885): the inequality
of one band (`band_le`) with the constants `C₀, c₂`, the pair terms (`AssemblyPairs.pair_sum`)
with `c_p, C_a, c_a, c_f`, (gain) with `A` and its witnesses with `c_w`, for
`μ₀ = πc_Fλ/A` with `C_a d⁻¹e^{−c_a dK} ≤ μ₀g/4 ≤ c_f/(4d)`, `μ₀g ≤ 2c_p`, `c′ ≤ c_p/2`,
`c′λ ≤ μ₀ min(1, c_w)/2`, and the costs `C₀d^{−7}e^{−c_o dK}`, `10AC₀g^{−C_F}d^{−5}λ^{3/2}` at most
`μ₀g/8`. -/
theorem sum_rem_le {K W Cb C₀ c₂ Ag cp Ca ca cf cw c' c'' μ₀ : ℝ}
    (hg : 0 < g) (hg2 : g ≤ 1 / 2) (hd : 0 < Scales.d₀' g) (hd1 : Scales.d₀' g ≤ 1 / 10)
    (hK : Real.exp (11 / 10) ≤ Scales.K g) (hC₀ : 0 ≤ C₀) (hAg : 0 < Ag) (hcw : 0 < cw)
    (hc' : 0 ≤ c') (hCI : 0 ≤ κc.CI) (hEin : 0 ≤ Ein) (hEexc : 0 ≤ Eexc) (hEh : 0 ≤ Eh)
    (hEb : 0 ≤ Eb) (hDp : 0 ≤ Dp) (hμ₀ : μ₀ = Real.pi * cF * g ^ M / Ag) (hμ₀0 : 0 ≤ μ₀)
    (hband : ∀ n : ℤ,
      ((S n).bandData (g ^ M) κc).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb ≤
        C₀ * excN g M κc S P n - Real.pi * cF * g ^ M * gainN g κc S pl n +
          pairN g M κc S n + C₀ * (1 + Scales.T₀ g) * hN g S pl n +
          (2 * κc.CI + 1) * inN S n + C₀ * (Scales.d₀' g)⁻¹ ^ 7 * offN κc S n +
          C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc +
          C₀ * Real.exp (-(c₂ * Scales.K g)) * bN g S pl n)
    (hpairs : ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * pairN g M κc S n ≤
      -(cp / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ Scales.d₀' g then
          min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
            minInv (vdist pl x i j) (sgap pl i j) else 0) +
      ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
          sgap pl i j ≤ 4 * Scales.d₀' g then
        Lfun (vdist pl x i j) ^ 2 *
          (Ca * Real.exp (-(ca * Scales.d₀' g * Scales.K g)) / Scales.d₀' g * pl i ^ r g -
            cf / Scales.d₀' g * ∑ n ∈ A,
              (if i ∈ (S n).active ∧ j ∈ (S n).active then
                Real.exp (r g * (Scales.d₀' g * n)) *
                  bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n)
              else 0))
        else 0))
    (hgc : ∀ n, ∀ i ∈ (S n).active,
      Ag⁻¹ * (respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
          gainSum g (Scales.d₀' g) (bandMom g n) pl x i) ≤ (S n).eBand κc i ∧
        (S n).eBand κc i ≤
          Ag * (respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
            gainSum g (Scales.d₀' g) (bandMom g n) pl x i))
    (hwit : ∀ i j, Real.exp (4 * Scales.d₀' g) * pl i < pl j →
      cw * Lfun (vdist pl x i j) ^ 2 / (g⁻¹ + sgap pl i j) ≤
        respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i))
    (ha : Ca * Real.exp (-(ca * Scales.d₀' g * Scales.K g)) / Scales.d₀' g ≤ μ₀ * g / 4)
    (hb : μ₀ * g ≤ cf / Scales.d₀' g) (hμcp : μ₀ * g ≤ 2 * cp) (hc'cp : c' ≤ cp / 2)
    (hc'1 : c' * g ^ M ≤ μ₀ / 2) (hc'2 : c' * g ^ M ≤ μ₀ / 2 * cw)
    (hO : C₀ * (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co * Scales.d₀' g * Scales.K g)) ≤
      μ₀ * g / 8)
    (hSS : C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * (10 * Ag) ≤
      μ₀ * g / 8)
    (hOD : (Scales.d₀' g)⁻¹ ^ 7 * Real.exp (-(co * Scales.d₀' g * Scales.K g)) ≤
      Real.exp (-(c'' * Scales.d₀' g * Scales.K g)))
    (hB : Real.exp (-(c₂ * Scales.K g)) ≤ Real.exp (-(c'' * Scales.K g))) :
    ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) *
        ((S n).bandData (g ^ M) κc).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb +
      c' * r g * Gstar g (Scales.d₀' g) (g ^ M) pl x ≤
    (2 * κc.CI + 1) * Ein + C₀ * Eexc +
      r g * C₀ * ((1 + Scales.T₀ g) * Eh + Real.exp (-(c'' * Scales.K g)) * Eb +
        Real.exp (-(c'' * Scales.d₀' g * Scales.K g)) * Dp) := by
  have hpl : ∀ i, 0 < pl i := fun i => (h.core i).pos
  have hr : 0 ≤ r g := by show 0 ≤ 2 * g; linarith
  have hg1 : g ≤ 1 := by linarith
  have hrd : r g * Scales.d₀' g ≤ 1 / 10 := by
    show 2 * g * Scales.d₀' g ≤ 1 / 10
    calc 2 * g * Scales.d₀' g ≤ 1 * Scales.d₀' g :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ ≤ 1 / 10 := by linarith
  have hT : 0 ≤ Scales.T₀ g := Real.rpow_nonneg hg.le _
  have hlam : 0 < g ^ M := Real.rpow_pos_of_pos hg M
  have hu : 0 ≤ (Scales.d₀' g)⁻¹ := inv_nonneg.2 hd.le
  have he : ∀ i, 0 ≤ respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) :=
    fun i => respEnergy_nonneg (fun y => fastWeight_nonneg hg.le h.core _ y) _
  have hG0 : 0 ≤ offG g (Scales.d₀' g) pl x Cc u := offG_nonneg x u hg.le h.core
  have hX0 : 0 ≤ ∑ i, pl i ^ r g *
      respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hpl i).le _) (he i)
  have hS1 : 0 ≤ ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ Scales.d₀' g then
      min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
        minInv (vdist pl x i j) (sgap pl i j) else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · have hv : 0 ≤ vdist pl x i j := mul_nonneg (le_min (hpl i).le (hpl j).le) dist_nonneg
        refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_min (hpl i).le (hpl j).le) _)
          (sq_nonneg _)) ?_
        unfold minInv
        split_ifs
        · exact hv
        · exact le_min hv (one_div_nonneg.2 (abs_nonneg _))
      · exact le_rfl
  have hsum1 : ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) *
        ((S n).bandData (g ^ M) κc).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb ≤
      C₀ * ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) * excN g M κc S P n -
      Real.pi * cF * g ^ M * r g *
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * gainN g κc S pl n +
      r g * ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * pairN g M κc S n +
      C₀ * (1 + Scales.T₀ g) * r g *
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * hN g S pl n +
      (2 * κc.CI + 1) * ∑ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) * inN S n +
      C₀ * (Scales.d₀' g)⁻¹ ^ 7 * r g *
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * offN κc S n +
      C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * r g *
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * (S n).eSum κc +
      C₀ * Real.exp (-(c₂ * Scales.K g)) * r g *
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * bN g S pl n := by
    have key : ∀ n ∈ A, r g * Real.exp (r g * (Scales.d₀' g * n)) *
          ((S n).bandData (g ^ M) κc).traceRem (P n) (bandWeight (r g) (Scales.d₀' g)) K W Cb ≤
        C₀ * (r g * Real.exp (r g * (Scales.d₀' g * n)) * excN g M κc S P n) -
        Real.pi * cF * g ^ M * r g * (Real.exp (r g * (Scales.d₀' g * n)) * gainN g κc S pl n) +
        r g * (Real.exp (r g * (Scales.d₀' g * n)) * pairN g M κc S n) +
        C₀ * (1 + Scales.T₀ g) * r g * (Real.exp (r g * (Scales.d₀' g * n)) * hN g S pl n) +
        (2 * κc.CI + 1) * (r g * Real.exp (r g * (Scales.d₀' g * n)) * inN S n) +
        C₀ * (Scales.d₀' g)⁻¹ ^ 7 * r g * (Real.exp (r g * (Scales.d₀' g * n)) * offN κc S n) +
        C₀ * g ^ (-CF) * (Scales.d₀' g)⁻¹ ^ 5 * (g ^ M) ^ (3 / 2 : ℝ) * r g *
          (Real.exp (r g * (Scales.d₀' g * n)) * (S n).eSum κc) +
        C₀ * Real.exp (-(c₂ * Scales.K g)) * r g *
          (Real.exp (r g * (Scales.d₀' g * n)) * bN g S pl n) := by
      intro n _
      have hκ : 0 ≤ r g * Real.exp (r g * (Scales.d₀' g * n)) :=
        mul_nonneg hr (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hband n) hκ
      linarith only [this]
    have hs := Finset.sum_le_sum key
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    linarith only [hs]
  have f_exc := sum_excN h hr hEexc
  have f_in := sum_inN h hr hEin
  have f_h := sum_hN h hEh
  have f_b := sum_bN h hEb
  have f_off := sum_offN h (mul_nonneg (Real.exp_pos _).le (add_nonneg hG0 hDp))
  have f_SS := sum_eSum_le h hAg.le hg hg1 hd hrd fun n i hi => (hgc n i hi).2
  have f_gain := sum_gainN_ge h hd fun n i hi => (hgc n i hi).1
  have f_W : g * ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
        sgap pl i j ≤ 4 * Scales.d₀' g then
        Lfun (vdist pl x i j) ^ 2 * ∑ n ∈ A, (if i ∈ (S n).active ∧
          j ∈ bandFastSet (Scales.d₀' g) (bandMom g n) pl then
          Real.exp (r g * (Scales.d₀' g * n)) *
            bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) else 0)
        else 0) ≤
      ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
        bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) *
          gainSum g (Scales.d₀' g) (bandMom g n) pl x i :=
    gain_pairs_le (fun n => (S n).active) (fun n => bandFastSet (Scales.d₀' g) (bandMom g n) pl)
      (fun n => Real.exp (r g * (Scales.d₀' g * n)))
      (fun n i => bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n))
      hg.le (fun _ => (Real.exp_pos _).le) (fun _ _ => bandWeight_nonneg _ _ _)
  have hF : ∀ (n : ℤ) j, 2 * Scales.d₀' g < Real.log (pl j) - Scales.d₀' g * n →
      j ∈ bandFastSet (Scales.d₀' g) (bandMom g n) pl := fun n j hj => by
    unfold bandFastSet
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [log_div_bandMom h]; exact hj⟩
  have f_pg : ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
        sgap pl i j ≤ 4 * Scales.d₀' g then
        Lfun (vdist pl x i j) ^ 2 *
          (Ca * Real.exp (-(ca * Scales.d₀' g * Scales.K g)) / Scales.d₀' g * pl i ^ r g -
            cf / Scales.d₀' g * ∑ n ∈ A,
              (if i ∈ (S n).active ∧ j ∈ (S n).active then
                Real.exp (r g * (Scales.d₀' g * n)) *
                  bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n)
              else 0))
        else 0) -
      μ₀ * g * ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
        sgap pl i j ≤ 4 * Scales.d₀' g then
        Lfun (vdist pl x i j) ^ 2 * ∑ n ∈ A, (if i ∈ (S n).active ∧
          j ∈ bandFastSet (Scales.d₀' g) (bandMom g n) pl then
          Real.exp (r g * (Scales.d₀' g * n)) *
            bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) else 0)
        else 0) ≤
      -(3 * (μ₀ * g) / 4) * ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
        sgap pl i j ≤ 4 * Scales.d₀' g then
        pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) :=
    pair_gain_le (pl := pl) (fun i j => Lfun (vdist pl x i j) ^ 2) (fun i _ => pl i ^ r g)
      (fun i j => ∑ n ∈ A, (if i ∈ (S n).active ∧ j ∈ (S n).active then
        Real.exp (r g * (Scales.d₀' g * n)) *
          bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) else 0))
      (fun i j => ∑ n ∈ A, (if i ∈ (S n).active ∧
          j ∈ bandFastSet (Scales.d₀' g) (bandMom g n) pl then
        Real.exp (r g * (Scales.d₀' g * n)) *
          bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) else 0))
      ha hb (mul_nonneg hμ₀0 hg.le) (fun _ _ => sq_nonneg _)
      (fun i _ => Real.rpow_nonneg (hpl i).le _)
      (fun i j => Finset.sum_nonneg fun n _ => by
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (bandWeight_nonneg _ _ _)
        · exact le_rfl)
      (fun i j hij => cover_le hpl hd h.active_iff h.mem_A hF hij)
  have f_G := offG_le (g := g) hpl x Cc u hd.le (by linarith)
    fun i j hij hs => one_le_vdist hpl hd1 h.sep hK hij hs
  have h1 : c' * g * g ^ M ≤ μ₀ * g / 2 := by
    calc c' * g * g ^ M = c' * g ^ M * g := by ring
      _ ≤ μ₀ / 2 * g := mul_le_mul_of_nonneg_right hc'1 hg.le
      _ = μ₀ * g / 2 := by ring
  have f_wit : c' * (g * g ^ M * ∑ i, pl i ^ r g *
        ⨆ j : {j : ι // Real.exp (Scales.d₀' g) * pl i < pl j},
          Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) ≤
      μ₀ / 2 * ∑ i, pl i ^ r g *
          respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
        μ₀ * g / 2 * ∑ i, ∑ j, (if pl i < pl j ∧ Scales.d₀' g < sgap pl i j ∧
          sgap pl i j ≤ 4 * Scales.d₀' g then pl i ^ r g * Lfun (vdist pl x i j) ^ 2 else 0) :=
    witness_sum_le (fun i => respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i))
      (u i)) hpl hg hg1 hd.le hlam.le hc' hcw hμ₀0 he h1 hc'2 hwit
  have hGs : Gstar g (Scales.d₀' g) (g ^ M) pl x =
      (1 / 2) * ∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ Scales.d₀' g then
        min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
          minInv (vdist pl x i j) (sgap pl i j) else 0) +
      g * g ^ M * ∑ i, pl i ^ r g *
        ⨆ j : {j : ι // Real.exp (Scales.d₀' g) * pl i < pl j},
          Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j) := rfl
  have hCT : 0 ≤ C₀ * (1 + Scales.T₀ g) * r g := mul_nonneg (mul_nonneg hC₀ (by linarith)) hr
  have F1 := mul_le_mul_of_nonneg_left f_exc hC₀
  have F2 := mul_le_mul_of_nonneg_left f_in (by linarith : (0 : ℝ) ≤ 2 * κc.CI + 1)
  have F3 := mul_le_mul_of_nonneg_left f_h hCT
  have F4 := mul_le_mul_of_nonneg_left f_b
    (mul_nonneg (mul_nonneg hC₀ (Real.exp_pos (-(c₂ * Scales.K g))).le) hr)
  have F4' := mul_le_mul_of_nonneg_left hB (mul_nonneg (mul_nonneg hC₀ hr) hEb)
  have F5 := mul_le_mul_of_nonneg_left f_off (mul_nonneg (mul_nonneg hC₀ (pow_nonneg hu 7)) hr)
  have F5a := mul_le_mul_of_nonneg_right hO (mul_nonneg hr hG0)
  have F5b := mul_le_mul_of_nonneg_left hOD (mul_nonneg (mul_nonneg hC₀ hr) hDp)
  have F6 := mul_le_mul_of_nonneg_left f_SS
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hg.le (-CF)))
      (pow_nonneg hu 5)) (Real.rpow_nonneg hlam.le (3 / 2 : ℝ))) hr)
  have F6a := mul_le_mul_of_nonneg_right hSS (mul_nonneg hr hG0)
  have F7 : μ₀ * (r g * (∑ i, pl i ^ r g *
        respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i) +
      ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * ∑ i ∈ (S n).active,
        bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) *
          gainSum g (Scales.d₀' g) (bandMom g n) pl x i)) ≤
      Real.pi * cF * g ^ M * r g *
        ∑ n ∈ A, Real.exp (r g * (Scales.d₀' g * n)) * gainN g κc S pl n := by
    have hπ : 0 ≤ Real.pi * cF * g ^ M * r g := by
      have : 0 ≤ Real.pi * cF * g ^ M := by
        have := hμ₀0
        rw [hμ₀] at this
        exact (div_nonneg_iff.1 this).elim (fun h' => h'.1) fun h' => absurd h'.2 (not_le.2 hAg)
      exact mul_nonneg this hr
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left f_gain hπ)
    rw [hμ₀]
    ring
  have F8 := mul_le_mul_of_nonneg_left f_W (mul_nonneg hμ₀0 hr)
  have F9 := mul_le_mul_of_nonneg_left hpairs hr
  have F10 := mul_le_mul_of_nonneg_left f_pg hr
  have F11 := mul_le_mul_of_nonneg_left f_G (mul_nonneg (by positivity : (0 : ℝ) ≤ μ₀ * g / 4) hr)
  have F12 := mul_le_mul_of_nonneg_left f_wit hr
  have F13 : 0 ≤ r g * (∑ i, pl i ^ r g *
      respEnergy (pl i) (fastWeight g Cc (selfFastSet (Scales.d₀' g) pl i)) (u i)) *
      (μ₀ / 2 - μ₀ * g / 4) := by
    have : μ₀ * g ≤ μ₀ * 1 := mul_le_mul_of_nonneg_left hg1 hμ₀0
    exact mul_nonneg (mul_nonneg hr hX0) (by linarith)
  have F14 : 0 ≤ r g * (∑ i, ∑ j, (if i ≠ j ∧ sgap pl i j ≤ Scales.d₀' g then
      min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
        minInv (vdist pl x i j) (sgap pl i j) else 0)) * (cp / 2 - μ₀ * g / 8 - c' / 2) :=
    mul_nonneg (mul_nonneg hr hS1) (by linarith)
  rw [hGs]
  linarith only [hsum1, F1, F2, F3, F4, F4', F5, F5a, F5b, F6, F6a, F7, F8, F9, F10, F11, F12,
    F13, F14]

end Inputs

end AssemblyCore

end LTSmallExp.Comparison
