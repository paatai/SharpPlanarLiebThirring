import LTSmallExp.Local.Matrix.Iteration.Quantities
import LTSmallExp.Local.Matrix.Sector
import LTSmallExp.Trace.LowerBound
import LTFixedRank.Matrix.Interlacing

/-!
# Negative traces and low marks (paper, lines 712–722)

Plan: `docs/blueprint/local-iteration.md` §2. `M̄_I(k)` is the point matrix of the collection `I`
with the raised marks `s̄_i = max(σ_i, -20T)`, and `k₀ = e^{-25T}`.

* `negTrace_raised_le`: for `R ≤ e^T` and `I ⊆ J(4R)`, `tr M̄_I(k₀)₋ ≤ C T (1 + D(4R))`;
* `card_lowMarks_le`: `#{i ∈ J(4R) : σ_i < -3T} ≤ C (1 + D(4R))`.

Proof of the first: `M̄_I(k₀) ≥ -30T` (the smearing bound `Trace.yukawaMatrix_posSemidef`; the
raised marks are `≥ -20T` and there is no clipping at `log k₀`); on zero sums
`M̄_I(k₀) ≥ A_I - e^{-40T}` (`M(k₀) = A - (log k₀) 𝟙𝟙ᵀ + E` with `|E_ij| ≤ e^{-46T}` by
`abs_besselK0_sub_log_le`, and `s̄ ≥ σ`); so by interlacing on the zero sums at most `D(4R) + 1`
eigenvalues lie below `-2e^{-6T}`. The second is the trace test (paper gap, lines 719–722): with
the projection `Π = 1 - 𝟙𝟙ᵀ/n` onto the zero sums of the `n` low sites,
`-tr M̄₋ ≤ tr(Π M̄) = n⁻¹ Σ_{a ≠ b} (M̄_bb - M̄_ba) ≤ (n - 1)(4 - 2T)`, since the diagonal entries
are `< 22T` and the off-diagonal ones are `≥ 24T - 4`. (Testing on all differences at once replaces
the disjoint pairs of the paper.)
-/

open Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)

variable {m : ℕ}

/-! ### The expansion of `K₀` at small arguments -/

/-- `|K₀(t) - log(c_B/t)| ≤ C t² (1 + |log t|)` for `0 < t ≤ 1` (`norm_besselK0C_add_log_le` on
the positive axis). -/
theorem abs_besselK0_sub_log_le : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    |besselK0 t - Real.log (cB / t)| ≤ C * t ^ 2 * (1 + |Real.log t|) := by
  obtain ⟨C, hC, h⟩ := norm_besselK0C_add_log_le
  refine ⟨C, hC, fun t ht ht1 => ?_⟩
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hw := h (t : ℂ) (by simpa using ht) (by simpa using ht.le) (by rw [hnorm]; exact ht1)
  have e1 : besselK0C (t : ℂ) + Complex.log ((t : ℂ) / 2) + Real.eulerMascheroniConstant =
      ((besselK0 t + Real.log (t / 2) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    have : ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [LTFixedRank.besselK0C_ofReal, this, ← Complex.ofReal_log (by positivity)]
    push_cast
    ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs, hnorm] at hw
  have e2 : besselK0 t - Real.log (cB / t) =
      besselK0 t + Real.log (t / 2) + Real.eulerMascheroniConstant := by
    rw [cB, Real.log_div (by positivity) ht.ne', Real.log_mul two_ne_zero (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div ht.ne' two_ne_zero]
    ring
  rw [e2]
  exact hw

theorem eight_le_exp_three : (8 : ℝ) ≤ Real.exp 3 := by
  have h5 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h6 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [h5]
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h6 3

/-! ### Extension by zero -/

/-- Extension by zero from the collection `I`. -/
def extZero (I : Finset (Fin m)) : (I → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun v i := if h : i ∈ I then v ⟨i, h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i ∈ I <;> simp [h]
  map_smul' a v := by
    funext i
    by_cases h : i ∈ I <;> simp [h]

theorem extZero_apply_coe (I : Finset (Fin m)) (v : I → ℝ) (i : I) : extZero I v i = v i := by
  simp [extZero, i.2]

theorem extZero_apply_of_notMem {I : Finset (Fin m)} (v : I → ℝ) {i : Fin m} (hi : i ∉ I) :
    extZero I v i = 0 := by
  simp [extZero, hi]

theorem sum_extZero_mul (I : Finset (Fin m)) (v : I → ℝ) (f : Fin m → ℝ) :
    ∑ i, extZero I v i * f i = ∑ i : I, v i * f i := by
  rw [← Finset.sum_subset (Finset.subset_univ I)
    (fun i _ hi => by rw [extZero_apply_of_notMem v hi, zero_mul]), ← Finset.sum_coe_sort I]
  simp only [extZero_apply_coe]

theorem extZero_injective (I : Finset (Fin m)) : Function.Injective (extZero I) :=
  fun v w h => funext fun i => by
    have := congrFun h i
    rwa [extZero_apply_coe, extZero_apply_coe] at this

theorem dotProduct_extZero (I : Finset (Fin m)) (v : I → ℝ) :
    extZero I v ⬝ᵥ extZero I v = v ⬝ᵥ v := by
  simp only [dotProduct]
  rw [sum_extZero_mul]
  simp only [extZero_apply_coe]

theorem dotProduct_mulVec_extZero (I : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℝ)
    (v : I → ℝ) : extZero I v ⬝ᵥ (M *ᵥ extZero I v) =
      v ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ v) := by
  simp only [dotProduct, mulVec]
  rw [sum_extZero_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [show (∑ j, M i j * extZero I v j) = ∑ j, extZero I v j * M i j from
    Finset.sum_congr rfl fun j _ => mul_comm _ _, sum_extZero_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem extZero_mem_zeroSumOn {I J : Finset (Fin m)} (hIJ : I ⊆ J) {v : I → ℝ}
    (hv : ∑ i, v i = 0) : extZero I v ∈ zeroSumOn J := by
  refine ⟨fun i hi => extZero_apply_of_notMem v fun h => hi (hIJ h), ?_⟩
  have := sum_extZero_mul I v fun _ => 1
  simp only [mul_one] at this
  rw [this, hv]

/-! ### Forms -/

/-- If `B'(φv, φv) ≤ B(v, v)` for an injective `φ`, the negative index of `B` is at most that of
`B'`. -/
theorem formIndex_Iio_le_of_comp {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (B : LinearMap.BilinForm ℝ E) (B' : LinearMap.BilinForm ℝ F) (φ : E →ₗ[ℝ] F)
    (hφ : Function.Injective φ) (h : ∀ v, B' (φ v) (φ v) ≤ B v v) :
    LTFixedRank.formIndex (Set.Iio 0) B ≤ LTFixedRank.formIndex (Set.Iio 0) B' := by
  refine le_trans ?_ (LTFixedRank.formIndex_comp_le φ hφ)
  refine LTFixedRank.formIndex_le fun W hW hBW => ?_
  have := hW
  refine LTFixedRank.le_formIndex W fun v hv hv0 => ?_
  have := hBW v hv hv0
  simp only [Set.mem_Iio, LinearMap.compl₁₂_apply] at this ⊢
  exact (h v).trans_lt this

/-- The zero sums have codimension at most one. -/
theorem finrank_le_finrank_zeroSumOn_univ (κ : Type*) [Fintype κ] :
    Module.finrank ℝ (κ → ℝ) ≤ Module.finrank ℝ (zeroSumOn (Finset.univ : Finset κ)) + 1 := by
  let f : (κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i
      map_add' := fun v w => by simp [Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.mul_sum] }
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le
  have h3 : Module.finrank ℝ (LinearMap.ker f) ≤
      Module.finrank ℝ (zeroSumOn (Finset.univ : Finset κ)) :=
    Submodule.finrank_mono fun v hv =>
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, LinearMap.mem_ker.1 hv⟩
  omega

/-! ### The trace test -/

/-- The trace test with the projection onto the zero sums: for a symmetric `X` on a nonempty
index set of size `n`, `-tr X₋ ≤ n⁻¹ Σ_{a,b} (X_bb - X_ba)`. -/
theorem neg_negTrace_le_sum_sub {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {X : Matrix κ κ ℝ} (hX : X.IsHermitian) :
    -Trace.negTrace X ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ a, ∑ b, (X b b - X b a) := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set Q : Matrix κ κ ℝ := n⁻¹ • Matrix.of fun _ _ => (1 : ℝ) with hQ_def
  have hQv : ∀ v : κ → ℝ, Q *ᵥ v = fun _ => n⁻¹ * ∑ j, v j := fun v => by
    funext i
    simp [hQ_def, mulVec, dotProduct, Finset.mul_sum]
  have hQh : Q.IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [hQ_def]
  have hQ : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQh fun v => ?_
    rw [hQv, star_trivial]
    have : v ⬝ᵥ (fun _ => n⁻¹ * ∑ j, v j) = n⁻¹ * (∑ j, v j) ^ 2 := by
      simp only [dotProduct, ← Finset.sum_mul]
      ring
    rw [this]
    positivity
  have hQ1 : (1 - Q).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hQh)
      fun v => ?_
    rw [sub_mulVec, one_mulVec, hQv, star_trivial, dotProduct_sub]
    have e1 : v ⬝ᵥ v = ∑ j, v j ^ 2 := by simp [dotProduct, sq]
    have e2 : v ⬝ᵥ (fun _ => n⁻¹ * ∑ j, v j) = n⁻¹ * (∑ j, v j) ^ 2 := by
      simp only [dotProduct, ← Finset.sum_mul]
      ring
    rw [e1, e2]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ)) (f := v)
    rw [Finset.card_univ] at hcs
    have : n⁻¹ * (∑ j, v j) ^ 2 ≤ ∑ j, v j ^ 2 := by
      rw [inv_mul_le_iff₀ hn]
      exact hcs
    linarith
  have h1 := Trace.trace_mul_le_posTrace hX hQ hQ1
  have h2 := Trace.posTrace_sub_negTrace hX
  have h3 : (Q * X).trace = n⁻¹ * ∑ a, ∑ b, X b a := by
    simp [hQ_def, Matrix.trace, Matrix.mul_apply, Finset.mul_sum]
  have h4 : X.trace = n⁻¹ * ∑ a : κ, ∑ b, X b b := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn_def]
    field_simp
  have h5 : ∑ a, ∑ b, (X b b - X b a) = ∑ a : κ, ∑ b, X b b - ∑ a, ∑ b, X b a := by
    simp only [Finset.sum_sub_distrib]
  rw [h5, mul_sub, ← h4, ← h3]
  linarith

/-! ### Negative traces -/

/-- **Negative traces** (lines 712–718): for `R ≤ e^T` and `I ⊆ J(4R)`,
`tr M̄_I(k₀)₋ ≤ C T (1 + D(4R))`. -/
theorem negTrace_raised_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ ν : ℝ, ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R : ℝ) (I : Finset (Fin m)), 1 ≤ R → R ≤ Real.exp (Scales.T g) →
          I ⊆ sitesNear x c (4 * R) →
          Trace.negTrace (markMat (fun i : I => raisedMark g b Z x i) (fun i : I => x i)
              (Real.exp (-(25 * Scales.T g)))) ≤
            C * Scales.T g * (1 + staticNeg g b Z x (sitesNear x c (4 * R))) := by
  intro b csep hb hcsep
  obtain ⟨CY, hCY, hY⟩ := Trace.yukawaMatrix_posSemidef.{0}
  obtain ⟨CS, hCS, hS⟩ := abs_besselK0_sub_log_le
  refine ⟨31, by norm_num, fun ν => ?_⟩
  set K : ℝ := (8 / csep + 1) ^ 2 with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ 8 / csep + 1 := by have := div_pos (by norm_num : (0 : ℝ) < 8) hcsep; linarith
    nlinarith
  set L := |Real.log csep| with hL
  set T₁ : ℝ := max (max 1 (CY + L)) (max (Real.log (2 * K)) (Real.log (2304 * CS * K)))
    with hT₁
  filter_upwards [Scales.tendsto_T.eventually_ge_atTop T₁, self_mem_nhdsWithin]
    with g hT (hg : 0 < g) n Cs lam ε Z m x H c R I hR1 hR hI
  set T := Scales.T g with hTdef
  have hT1 : 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : CY + L ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hE3 : 2 * K ≤ Real.exp T := by
    rw [← Real.exp_log (by positivity : 0 < 2 * K)]
    exact Real.exp_le_exp.2 ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hE4 : 2304 * CS * K ≤ Real.exp T := by
    rw [← Real.exp_log (by positivity : 0 < 2304 * CS * K)]
    exact Real.exp_le_exp.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hT))
  have hL0 : 0 ≤ L := abs_nonneg _
  have hexp : ∀ a b : ℝ, Real.exp (a * T) * Real.exp (b * T) = Real.exp ((a + b) * T) :=
    fun a b => by rw [← Real.exp_add]; ring_nf
  set J := sitesNear x c (4 * R) with hJ
  set k₀ := Real.exp (-(25 * T)) with hk₀
  set s : I → ℝ := fun i => raisedMark g b Z x i with hs
  set y : I → Plane := fun i => x i with hy
  set X := markMat s y k₀ with hXdef
  have hlogk : Real.log k₀ = -(25 * T) := Real.log_exp _
  have hX : X.IsHermitian := Trace.markMatrix_isHermitian _ _ _
  have hx := H.sites_injective hcsep
  have hyinj : Function.Injective y := fun i j h => Subtype.ext (hx h)
  have hsep : ∀ i j : I, i ≠ j → csep ≤ ‖y i - y j‖ := fun i j hij => by
    rw [← dist_eq_norm]
    exact H.cores.sep _ _ fun h => hij (Subtype.ext h)
  have hXd : ∀ i, X i i = s i + 25 * T := fun i => by
    rw [hXdef, markMat, Trace.markMatrix, Trace.yukawaMatrix_apply_self, hlogk]
    ring
  have hXo : ∀ i j, i ≠ j → X i j = besselK0 (k₀ * ‖y i - y j‖) := fun i j hij => by
    rw [hXdef, markMat, Trace.markMatrix, Trace.yukawaMatrix_apply_of_ne _ _ _ hij,
      Real.exp_log (Real.exp_pos _)]
  -- the lower bound `M̄ ≥ -30T`
  have hpsd : (X + (30 * T) • (1 : Matrix I I ℝ)).PosSemidef := by
    have heq : X + (30 * T) • (1 : Matrix I I ℝ) =
        Trace.yukawaMatrix (fun i => s i + 25 * T + 30 * T) y (-(25 * T)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.add_apply, hXd, Trace.yukawaMatrix_apply_self, Matrix.smul_apply,
          one_apply_eq, smul_eq_mul, mul_one]
      · rw [Matrix.add_apply, hXo i j hij, Trace.yukawaMatrix_apply_of_ne _ _ _ hij,
          Matrix.smul_apply, one_apply_ne hij, smul_zero, add_zero]
    rw [heq]
    refine hY y hyinj _ _ (fun i => ?_) (fun i j hij => ?_)
    · have : -(20 * T) ≤ s i := le_max_right _ _
      linarith
    · have : -(20 * T) ≤ s i := le_max_right _ _
      have h1 := Real.log_le_log hcsep (hsep i j hij)
      have h2 := neg_abs_le (Real.log csep)
      linarith
  have heig : ∀ k, -(30 * T) ≤ hX.eigenvalues k :=
    Trace.eigenvalues_ge_of_posSemidef_add hX hpsd
  -- cardinalities
  have hcardJ : (J.card : ℝ) ≤ K * Real.exp (2 * T) := H.card_sitesNear_le_exp hcsep hg c hR
  have hcardI : (Fintype.card I : ℝ) ≤ K * Real.exp (2 * T) := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.2 (Finset.card_le_card hI)).trans hcardJ
  -- the entries of `E`
  have hdist : ∀ i j : I, ‖y i - y j‖ ≤ 8 * Real.exp T := fun i j => by
    have hi : dist (x i) c ≤ 4 * R := (Finset.mem_filter.1 (hI i.2)).2
    have hj : dist (x j) c ≤ 4 * R := (Finset.mem_filter.1 (hI j.2)).2
    rw [← dist_eq_norm]
    calc dist (y i) (y j) ≤ dist (x i) c + dist (x j) c := dist_triangle_right _ _ _
      _ ≤ 8 * Real.exp T := by linarith
  have hE : ∀ i j, i ≠ j →
      |X i j - (staticMat (markAt g b Z x) x).submatrix Subtype.val Subtype.val i j - 25 * T| ≤
        Real.exp (-(46 * T)) := fun i j hij => by
    have hij' : (i : Fin m) ≠ j := fun h => hij (Subtype.ext h)
    have hD := hsep i j hij
    have hDpos : 0 < ‖y i - y j‖ := hcsep.trans_le hD
    set t := k₀ * ‖y i - y j‖ with ht_def
    have ht : 0 < t := by positivity
    have ht8 : t ≤ 8 * Real.exp (-(24 * T)) := by
      have h1 := mul_le_mul_of_nonneg_left (hdist i j) (Real.exp_pos (-(25 * T))).le
      have h2 : Real.exp (-(25 * T)) * (8 * Real.exp T) = 8 * Real.exp (-(24 * T)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
      linarith
    have ht1 : t ≤ 1 := by
      have : Real.exp (-(24 * T)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      have h3 : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; simp
      have h4 := eight_le_exp_three
      have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-3)).le
      rw [mul_comm (Real.exp 3)] at h7
      linarith
    have hcB : 0 < cB := by unfold cB; positivity
    have hval : X i j - (staticMat (markAt g b Z x) x).submatrix Subtype.val Subtype.val i j -
        25 * T = besselK0 t - Real.log (cB / t) := by
      have e1 : (staticMat (markAt g b Z x) x).submatrix Subtype.val Subtype.val i j =
          Real.log cB - Real.log ‖y i - y j‖ := by
        rw [Matrix.submatrix_apply, staticMat, Matrix.of_apply, ite_eq_right hij']
        exact Real.log_div hcB.ne' hDpos.ne'
      have e2 : Real.log (cB / t) = Real.log cB - (-(25 * T) + Real.log ‖y i - y j‖) := by
        rw [Real.log_div hcB.ne' ht.ne', ht_def, Real.log_mul (Real.exp_pos _).ne' hDpos.ne',
          Real.log_exp]
      rw [hXo i j hij, e1, e2]
      ring
    rw [hval]
    have hlogt : |Real.log t| ≤ 25 * T + L := by
      rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), ht_def,
        Real.log_mul (Real.exp_pos _).ne' hDpos.ne', Real.log_exp]
      have h1 := Real.log_le_log hcsep hD
      have h2 := neg_abs_le (Real.log csep)
      linarith
    have ht2 : t ^ 2 ≤ 64 * Real.exp (-(48 * T)) := by
      have h1 := pow_le_pow_left₀ ht.le ht8 2
      have h2 : (8 * Real.exp (-(24 * T))) ^ 2 = 64 * Real.exp (-(48 * T)) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
      linarith
    have hpoly : 64 * CS * (1 + (25 * T + L)) ≤ Real.exp (2 * T) := by
      have h1 : 1 + (25 * T + L) ≤ 36 * Real.exp T := by
        have := Real.add_one_le_exp T
        linarith
      have h2 : 2304 * CS ≤ Real.exp T := by nlinarith
      have h3 := hexp 1 1
      norm_num at h3
      nlinarith [Real.exp_pos T]
    calc |besselK0 t - Real.log (cB / t)| ≤ CS * t ^ 2 * (1 + |Real.log t|) := hS t ht ht1
      _ ≤ CS * (64 * Real.exp (-(48 * T))) * (1 + (25 * T + L)) := by gcongr
      _ = Real.exp (-(48 * T)) * (64 * CS * (1 + (25 * T + L))) := by ring
      _ ≤ Real.exp (-(48 * T)) * Real.exp (2 * T) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      _ = Real.exp (-(46 * T)) := by rw [← Real.exp_add]; ring_nf
  -- the comparison on zero sums
  have hcomp : ∀ v : I → ℝ, ∑ i, v i = 0 →
      extZero I v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ extZero I v) -
        Real.exp (-(40 * T)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
    intro v hv
    rw [dotProduct_mulVec_extZero]
    set A' := (staticMat (markAt g b Z x) x).submatrix Subtype.val Subtype.val with hA'
    have hent : ∀ i j, -(Real.exp (-(46 * T)) * (|v i| * |v j|)) ≤
        v i * v j * (X i j - A' i j - 25 * T) := fun i j => by
      by_cases hij : i = j
      · subst hij
        have hval : X i i - A' i i - 25 * T = s i - markAt g b Z x i := by
          rw [hXd, hA', Matrix.submatrix_apply, staticMat, Matrix.of_apply, ite_eq_left rfl]
          ring
        rw [hval]
        have : 0 ≤ s i - markAt g b Z x i := by
          have := le_max_left (markAt g b Z x i) (-(20 * T)); simp only [hs, raisedMark]; linarith
        have h2 : 0 ≤ v i * v i * (s i - markAt g b Z x i) :=
          mul_nonneg (mul_self_nonneg _) this
        have h3 : 0 ≤ Real.exp (-(46 * T)) * (|v i| * |v i|) := by positivity
        linarith
      · have h1 := hE i j hij
        have h2 : |v i * v j * (X i j - A' i j - 25 * T)| ≤
            Real.exp (-(46 * T)) * (|v i| * |v j|) := by
          rw [abs_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        linarith [neg_abs_le (v i * v j * (X i j - A' i j - 25 * T))]
    have h25 : ∑ i, ∑ j, v i * v j * (25 * T) = 0 := by
      have : ∑ i, ∑ j, v i * v j * (25 * T) = (∑ i, v i) * (∑ j, v j) * (25 * T) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul]
      rw [this, hv]
      ring
    have hsplit : v ⬝ᵥ (X *ᵥ v) - v ⬝ᵥ (A' *ᵥ v) =
        ∑ i, ∑ j, v i * v j * (X i j - A' i j - 25 * T) + ∑ i, ∑ j, v i * v j * (25 * T) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hlow : -(Real.exp (-(46 * T)) * ∑ i, ∑ j, |v i| * |v j|) ≤
        ∑ i, ∑ j, v i * v j * (X i j - A' i j - 25 * T) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => hent i j
    have habs : ∑ i, ∑ j, |v i| * |v j| ≤ (Fintype.card I : ℝ) * (v ⬝ᵥ v) := by
      have h1 : ∑ i, ∑ j, |v i| * |v j| = (∑ i, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := fun i => |v i|)
      have h3 : v ⬝ᵥ v = ∑ i, |v i| ^ 2 := by simp [dotProduct, sq]
      rw [h1, h3, ← Finset.card_univ]
      exact h2
    have hsmall : Real.exp (-(46 * T)) * (Fintype.card I : ℝ) ≤ Real.exp (-(40 * T)) := by
      have h1 : K ≤ Real.exp T := by linarith
      have h2 : Real.exp (-(46 * T)) * (K * Real.exp (2 * T)) ≤
          Real.exp (-(46 * T)) * (Real.exp T * Real.exp (2 * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have h3 : Real.exp (-(46 * T)) * (Real.exp T * Real.exp (2 * T)) =
          Real.exp (-(43 * T)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h4 : Real.exp (-(43 * T)) ≤ Real.exp (-(40 * T)) := Real.exp_le_exp.2 (by linarith)
      have h5 := mul_le_mul_of_nonneg_left hcardI (Real.exp_pos (-(46 * T))).le
      linarith
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h6 : Real.exp (-(46 * T)) * ∑ i, ∑ j, |v i| * |v j| ≤
        Real.exp (-(40 * T)) * (v ⬝ᵥ v) := by
      calc Real.exp (-(46 * T)) * ∑ i, ∑ j, |v i| * |v j|
          ≤ Real.exp (-(46 * T)) * ((Fintype.card I : ℝ) * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
        _ = Real.exp (-(46 * T)) * (Fintype.card I : ℝ) * (v ⬝ᵥ v) := by ring
        _ ≤ Real.exp (-(40 * T)) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hsmall hvv
    linarith
  -- interlacing: at most `D + 1` eigenvalues below `-2e^{-6T}`
  set a : ℝ := -(2 * Real.exp (-(6 * T))) with ha
  set N := (Finset.univ.filter fun k => hX.eigenvalues k - a ∈ Set.Iio (0 : ℝ)).card with hN
  set W₀ := zeroSumOn (Finset.univ : Finset I) with hW₀
  have hNle : (N : ℝ) ≤ staticNeg g b Z x J + 1 := by
    have h1 := LTFixedRank.formIndex_toBilin'_sub_smul (R := Set.Iio (0 : ℝ)) hX a
    have h2 := LTFixedRank.formIndex_le_restrict_add (R := Set.Iio (0 : ℝ))
      (LTFixedRank.toBilin'_isSymm_sub_smul hX a) W₀
    have h3 : Module.finrank ℝ (I → ℝ) - Module.finrank ℝ W₀ ≤ 1 := by
      have := finrank_le_finrank_zeroSumOn_univ I
      rw [← hW₀] at this
      omega
    let φ : W₀ →ₗ[ℝ] zeroSumOn J :=
      (extZero I ∘ₗ W₀.subtype).codRestrict (zeroSumOn J) fun w => extZero_mem_zeroSumOn hI w.2.2
    have hφ : Function.Injective φ := fun v w h => by
      have h' : extZero I v = extZero I w := congrArg Subtype.val h
      exact Subtype.ext (extZero_injective I h')
    have h4 := formIndex_Iio_le_of_comp
      ((Matrix.toBilin' (X - a • 1)).compl₁₂ W₀.subtype W₀.subtype) (staticForm g b Z x J) φ hφ
      fun w => by
        have hw := hcomp w.1 w.2.2
        simp only [staticForm, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
          Matrix.toBilin'_apply', φ, LinearMap.codRestrict_apply, LinearMap.comp_apply,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub, dotProduct_extZero]
        have h5 : Real.exp (-(40 * T)) ≤ Real.exp (-(6 * T)) := Real.exp_le_exp.2 (by linarith)
        have h6 : 0 ≤ (w : I → ℝ) ⬝ᵥ (w : I → ℝ) := by
          simp only [dotProduct]
          exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have h7 := mul_le_mul_of_nonneg_right h5 h6
        rw [ha]
        linarith
    have hfin : LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x J) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) LTFixedRank.formIndex_le_finrank
    have h5 : (N : ℕ∞) ≤
        ((LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x J)).toNat + 1 : ℕ) := by
      rw [← h1]
      refine h2.trans ?_
      push_cast
      rw [ENat.natCast_toNat hfin]
      exact add_le_add h4 (by exact_mod_cast h3)
    have h6 : N ≤ (LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x J)).toNat + 1 :=
      by exact_mod_cast h5
    unfold staticNeg
    exact_mod_cast h6
  -- the split of the negative trace
  have hsplit : Trace.negTrace X ≤ 30 * T * N + 2 * Real.exp (-(6 * T)) * Fintype.card I := by
    rw [Trace.negTrace_eq hX]
    have hpos : 0 < Real.exp (-(6 * T)) := Real.exp_pos _
    calc ∑ k, max (-hX.eigenvalues k) 0
        ≤ ∑ k, ((if hX.eigenvalues k - a ∈ Set.Iio (0 : ℝ) then 30 * T else 0) +
            2 * Real.exp (-(6 * T))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := heig k
          split_ifs with hk
          · exact max_le (by linarith) (by positivity)
          · rw [Set.mem_Iio, not_lt, ha] at hk
            exact max_le (by linarith) (by positivity)
      _ = 30 * T * N + 2 * Real.exp (-(6 * T)) * Fintype.card I := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← hN]
          ring
  have hD0 := staticNeg_nonneg g b Z x J
  have hlast : 2 * Real.exp (-(6 * T)) * Fintype.card I ≤ 1 := by
    have h1 : 2 * Real.exp (-(6 * T)) * (K * Real.exp (2 * T)) =
        2 * K * (Real.exp (-(6 * T)) * Real.exp (2 * T)) := by ring
    have h2 : Real.exp (-(6 * T)) * Real.exp (2 * T) = Real.exp (-(4 * T)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 2 * K * Real.exp (-(4 * T)) ≤ Real.exp T * Real.exp (-(4 * T)) :=
      mul_le_mul_of_nonneg_right hE3 (Real.exp_pos _).le
    have h4 : Real.exp T * Real.exp (-(4 * T)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hcardI (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(6 * T)))
    rw [h1, h2] at h5
    linarith
  have h30 : 30 * T * (N : ℝ) ≤ 30 * T * (staticNeg g b Z x J + 1) :=
    mul_le_mul_of_nonneg_left hNle (by linarith)
  have hTD : 0 ≤ T * staticNeg g b Z x J := mul_nonneg (by linarith) hD0
  linarith

/-- **Low marks** (lines 719–722): for `R ≤ e^T`, `#{i ∈ J(4R) : σ_i < -3T} ≤ C (1 + D(4R))`. -/
theorem card_lowMarks_le : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ ν : ℝ, ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R : ℝ), 1 ≤ R → R ≤ Real.exp (Scales.T g) →
          (((sitesNear x c (4 * R)).filter
              fun i => markAt g b Z x i < -(3 * Scales.T g)).card : ℝ) ≤
            C * (1 + staticNeg g b Z x (sitesNear x c (4 * R))) := by
  intro b csep hb hcsep
  obtain ⟨C₁, hC₁, hneg⟩ := negTrace_raised_le b csep hb hcsep
  refine ⟨C₁ + 1, by linarith, fun ν => ?_⟩
  filter_upwards [hneg ν, Scales.tendsto_T.eventually_ge_atTop 4, self_mem_nhdsWithin]
    with g hnegg hT4 (hg : 0 < g) n Cs lam ε Z m x H c R hR1 hR
  set T := Scales.T g with hTdef
  set J := sitesNear x c (4 * R) with hJ
  set I := J.filter fun i => markAt g b Z x i < -(3 * T) with hIdef
  have hD0 := staticNeg_nonneg g b Z x J
  rcases I.eq_empty_or_nonempty with hI0 | hIne
  · rw [hI0, Finset.card_empty, Nat.cast_zero]
    positivity
  have : Nonempty I := hIne.to_subtype
  have hIJ : I ⊆ J := Finset.filter_subset _ _
  have hneg' := hnegg n Cs lam ε Z m x H c R I hR1 hR hIJ
  set k₀ := Real.exp (-(25 * T)) with hk₀
  set s : I → ℝ := fun i => raisedMark g b Z x i with hs
  set y : I → Plane := fun i => x i with hy
  set X := markMat s y k₀ with hXdef
  have hX : X.IsHermitian := Trace.markMatrix_isHermitian _ _ _
  have hlogk : Real.log k₀ = -(25 * T) := Real.log_exp _
  have htest := neg_negTrace_le_sum_sub hX
  set nI : ℝ := (Fintype.card I : ℝ) with hnI
  have hn : 0 < nI := Nat.cast_pos.2 Fintype.card_pos
  have hlog8 : Real.log 8 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).2 eight_le_exp_three
  have hentry : ∀ a b' : I, X b' b' - X b' a ≤ if a = b' then 0 else 4 - 2 * T := by
    intro a b'
    split_ifs with hab
    · subst hab; simp
    have hXd : X b' b' = s b' + 25 * T := by
      rw [hXdef, markMat, Trace.markMatrix, Trace.yukawaMatrix_apply_self, hlogk]
      ring
    have hba : b' ≠ a := Ne.symm hab
    have hXo : X b' a = besselK0 (k₀ * ‖y b' - y a‖) := by
      rw [hXdef, markMat, Trace.markMatrix, Trace.yukawaMatrix_apply_of_ne _ _ _ hba,
        Real.exp_log (Real.exp_pos _)]
    have hlow : markAt g b Z x b' < -(3 * T) := (Finset.mem_filter.1 b'.2).2
    have hsb : s b' ≤ -(3 * T) := max_le hlow.le (by linarith)
    have hD : csep ≤ ‖y b' - y a‖ := by
      rw [← dist_eq_norm]
      exact H.cores.sep _ _ fun h => hba (Subtype.ext h)
    have hDpos : 0 < ‖y b' - y a‖ := hcsep.trans_le hD
    have hDle : ‖y b' - y a‖ ≤ 8 * Real.exp T := by
      have hi : dist (x b') c ≤ 4 * R := (Finset.mem_filter.1 (hIJ b'.2)).2
      have hj : dist (x a) c ≤ 4 * R := (Finset.mem_filter.1 (hIJ a.2)).2
      rw [← dist_eq_norm]
      calc dist (y b') (y a) ≤ dist (x b') c + dist (x a) c := dist_triangle_right _ _ _
        _ ≤ 8 * Real.exp T := by linarith
    have ht : 0 < k₀ * ‖y b' - y a‖ := by positivity
    have hK := LTFixedRank.log_inv_sub_one_le_besselK0 ht
    have hlogD : Real.log ‖y b' - y a‖ ≤ Real.log 8 + T := by
      have := Real.log_le_log hDpos hDle
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hDpos.ne', Real.log_exp] at hK
    rw [hXd, hXo]
    linarith
  have hsum : ∑ a : I, ∑ b' : I, (X b' b' - X b' a) ≤ nI * (nI - 1) * (4 - 2 * T) := by
    calc ∑ a : I, ∑ b' : I, (X b' b' - X b' a)
        ≤ ∑ a : I, ∑ b' : I, (if a = b' then 0 else 4 - 2 * T) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b' _ => hentry a b'
      _ = nI * (nI - 1) * (4 - 2 * T) := by
          have h1 : ∀ a : I, ∑ b' : I, (if a = b' then (0 : ℝ) else 4 - 2 * T) =
              (nI - 1) * (4 - 2 * T) := fun a => by
            have : ∀ b' : I, (if a = b' then (0 : ℝ) else 4 - 2 * T) =
                (4 - 2 * T) - if a = b' then 4 - 2 * T else 0 := fun b' => by
              split_ifs <;> ring
            simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            ring
          simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hkey : (nI - 1) * (2 * T - 4) ≤ Trace.negTrace X := by
    have h1 : nI⁻¹ * ∑ a : I, ∑ b' : I, (X b' b' - X b' a) ≤ (nI - 1) * (4 - 2 * T) := by
      rw [inv_mul_le_iff₀ hn]
      linarith
    linarith
  have hnI : nI = (I.card : ℝ) := by rw [hnI, Fintype.card_coe]
  have hT : 0 < T := by linarith
  have h1 : (nI - 1) * T ≤ (nI - 1) * (2 * T - 4) := by
    have : 0 ≤ nI - 1 := by
      have : (1 : ℝ) ≤ nI := by
        rw [hnI]; exact_mod_cast Finset.card_pos.2 hIne
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have h2 : (nI - 1) * T ≤ C₁ * T * (1 + staticNeg g b Z x J) := by linarith
  have h3 : nI - 1 ≤ C₁ * (1 + staticNeg g b Z x J) := by
    have h4 : (nI - 1) * T ≤ (C₁ * (1 + staticNeg g b Z x J)) * T := by linarith
    exact le_of_mul_le_mul_right h4 hT
  rw [← hnI]
  nlinarith

end LTSmallExp.Local
