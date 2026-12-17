import LTFixedRank.Matrix.Rayleigh

/-!
# A second-order lower bound for `tr (D + εH)^γ`

For a positive diagonal `D = diag d`, a real symmetric `H` and `γ > 0`, the eigenvalues `μᵢ` of
`A = D + εH` satisfy, for small `|ε|`,
`∑ₘ (1/dₘ - ε Hₘₘ/dₘ² + C ε²)^{-γ} ≤ ∑ᵢ μᵢ^γ`,
and the left side is differentiable at `ε = 0` with derivative `γ ∑ₘ dₘ^{γ-1} Hₘₘ`
(`hasDerivAt_pertLower`). The proof: `(A⁻¹)ₘₘ = ∑ᵢ (bᵢ)ₘ² / μᵢ` for an orthonormal eigenbasis `bᵢ`,
Jensen for the convex function `y ↦ y^{-γ}` (`convexOn_rpow_neg`) gives
`((A⁻¹)ₘₘ)^{-γ} ≤ ∑ᵢ (bᵢ)ₘ² μᵢ^γ`, and the resolvent expansion of `(A⁻¹)ₘₘ` to second order.
This is the only matrix input of the first variation of `∑_{j ≤ N} k_j^{2γ}`
(`Optimizer/FirstVariation.lean`).
-/

open Matrix Finset Real

noncomputable section

namespace LTFixedRank

theorem convexOn_rpow_neg {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ioi 0) fun y : ℝ => y ^ (-γ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hxy : 0 < a • x + b • y := convex_Ioi (0 : ℝ) hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy hlog ⊢
  rw [Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy', Real.rpow_def_of_pos hxy]
  calc exp (log (a * x + b * y) * -γ) ≤ exp (a * (log x * -γ) + b * (log y * -γ)) :=
        exp_le_exp.2 (by nlinarith)
    _ ≤ a * exp (log x * -γ) + b * exp (log y * -γ) := by
        simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ (log x * -γ))
          (Set.mem_univ (log y * -γ)) ha hb hab

variable {N : ℕ}

/-- `D + εH` with `D = diag d`. -/
def pertMatrix (d : Fin N → ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  diagonal d + ε • H

theorem pertMatrix_isHermitian (d : Fin N → ℝ) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (ε : ℝ) : (pertMatrix d H ε).IsHermitian := by
  rw [pertMatrix, IsHermitian, conjTranspose_add, conjTranspose_smul, hH.eq,
    diagonal_conjTranspose]
  simp

/-- The comparison function `∑ₘ (1/dₘ - ε Hₘₘ/dₘ² + C ε²)^{-γ}`. -/
def pertLower (d : Fin N → ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (C γ ε : ℝ) : ℝ :=
  ∑ m, (1 / d m - ε * H m m / d m ^ 2 + C * ε ^ 2) ^ (-γ)

theorem pertLower_zero {d : Fin N → ℝ} (hd : ∀ m, 0 < d m) (H : Matrix (Fin N) (Fin N) ℝ)
    (C γ : ℝ) : pertLower d H C γ 0 = ∑ m, d m ^ γ := by
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [zero_mul, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, one_div]
  rw [Real.inv_rpow (hd m).le, Real.rpow_neg (hd m).le, inv_inv]

theorem hasDerivAt_pertLower {d : Fin N → ℝ} (hd : ∀ m, 0 < d m)
    (H : Matrix (Fin N) (Fin N) ℝ) (C γ : ℝ) :
    HasDerivAt (pertLower d H C γ) (γ * ∑ m, d m ^ (γ - 1) * H m m) 0 := by
  have hterm : ∀ m, HasDerivAt
      (fun ε : ℝ => (1 / d m - ε * H m m / d m ^ 2 + C * ε ^ 2) ^ (-γ))
      (γ * (d m ^ (γ - 1) * H m m)) 0 := by
    intro m
    have hd0 := hd m
    have hin : HasDerivAt (fun ε : ℝ => 1 / d m - ε * H m m / d m ^ 2 + C * ε ^ 2)
        (-(H m m / d m ^ 2) + C * (2 * 0)) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ε * H m m / d m ^ 2) (H m m / d m ^ 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H m m)).div_const (d m ^ 2)
      have h2 : HasDerivAt (fun ε : ℝ => C * ε ^ 2) (C * (2 * 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul C
      exact (h1.const_sub (1 / d m)).add h2
    have hval : 1 / d m - 0 * H m m / d m ^ 2 + C * 0 ^ 2 = 1 / d m := by ring
    have h := hin.rpow_const (p := -γ) (Or.inl (by rw [hval]; positivity))
    convert h using 1
    rw [hval, one_div, Real.inv_rpow hd0.le,
      show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg hd0.le, inv_inv,
      show γ + 1 = (γ - 1) + 2 by ring, Real.rpow_add hd0, Real.rpow_two]
    field_simp
    ring
  have := HasDerivAt.sum (u := Finset.univ) fun m _ => hterm m
  rw [← Finset.mul_sum] at this
  convert this using 1
  ext ε
  simp [pertLower]

section bounds

variable {d : Fin N → ℝ} {H : Matrix (Fin N) (Fin N) ℝ}

/-- `S = ∑ⱼₖ |Hⱼₖ|`. -/
def absSum (H : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ j, ∑ k, |H j k|

theorem absSum_nonneg (H : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ absSum H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sq_le_dotProduct_self (x : Fin N → ℝ) (j : Fin N) : x j ^ 2 ≤ x ⬝ᵥ x := by
  rw [dotProduct]
  have := Finset.single_le_sum (f := fun k => x k * x k) (fun k _ => mul_self_nonneg (x k))
    (Finset.mem_univ j)
  simpa [sq] using this

theorem abs_dotProduct_mulVec_le (x : Fin N → ℝ) :
    |x ⬝ᵥ H *ᵥ x| ≤ absSum H * (x ⬝ᵥ x) := by
  have e : x ⬝ᵥ H *ᵥ x = ∑ j, ∑ k, x j * H j k * x k := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e, absSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hj := sq_le_dotProduct_self x j
  have hk := sq_le_dotProduct_self x k
  rw [abs_mul, abs_mul, mul_comm |x j|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [sq_abs (x j), sq_abs (x k), abs_nonneg (x j), abs_nonneg (x k),
    sq_nonneg (|x j| - |x k|)]

theorem abs_mulVec_le {x : Fin N → ℝ} {B : ℝ} (hB : ∀ k, |x k| ≤ B) (j : Fin N) :
    |(H *ᵥ x) j| ≤ absSum H * B := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB j)
  calc ∑ k, |H j k * x k| ≤ ∑ k, |H j k| * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ = (∑ k, |H j k|) * B := by rw [Finset.sum_mul]
    _ ≤ absSum H * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact Finset.single_le_sum (f := fun j => ∑ k, |H j k|)
          (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem pertMatrix_mulVec_apply (ε : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    (pertMatrix d H ε *ᵥ x) j = d j * x j + ε * (H *ᵥ x) j := by
  simp [pertMatrix, add_mulVec, smul_mulVec, mulVec_diagonal]

theorem quad_pertMatrix_ge {c₀ ε : ℝ} (hd : ∀ m, c₀ ≤ d m) (hε : |ε| * absSum H ≤ c₀ / 2)
    (x : Fin N → ℝ) : c₀ / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ pertMatrix d H ε *ᵥ x := by
  have e : x ⬝ᵥ pertMatrix d H ε *ᵥ x = ∑ j, d j * x j ^ 2 + ε * (x ⬝ᵥ H *ᵥ x) := by
    simp only [dotProduct, pertMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : c₀ * (x ⬝ᵥ x) ≤ ∑ j, d j * x j ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← sq]; exact mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)
  have h2 : -(|ε| * (absSum H * (x ⬝ᵥ x))) ≤ ε * (x ⬝ᵥ H *ᵥ x) := by
    have := abs_dotProduct_mulVec_le (H := H) x
    have h3 : |ε * (x ⬝ᵥ H *ᵥ x)| ≤ |ε| * (absSum H * (x ⬝ᵥ x)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    linarith [neg_abs_le (ε * (x ⬝ᵥ H *ᵥ x))]
  have hxx : 0 ≤ x ⬝ᵥ x := by
    rw [dotProduct]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hε hxx]

/-- The main estimate: for `|ε| S ≤ c₀/2` (`S = ∑|Hⱼₖ|`, `c₀ ≤ dₘ`), every eigenvalue of
`D + εH` is at least `c₀/2`, and `pertLower d H (2S²/c₀³) γ ε ≤ ∑ᵢ μᵢ^γ`. -/
theorem pertLower_le {c₀ ε γ : ℝ} (hc₀ : 0 < c₀) (hd : ∀ m, c₀ ≤ d m) (hγ : 0 < γ)
    (hε : |ε| * absSum H ≤ c₀ / 2) (hA : (pertMatrix d H ε).IsHermitian) :
    (∀ i, c₀ / 2 ≤ hA.eigenvalues i) ∧
      pertLower d H (2 * absSum H ^ 2 / c₀ ^ 3) γ ε ≤ ∑ i, hA.eigenvalues i ^ γ := by
  set A := pertMatrix d H ε
  set S := absSum H
  set b := eigBasis hA
  set μ := hA.eigenvalues
  have hbb : ∀ i, b i ⬝ᵥ b i = 1 := fun i => by simpa using eigBasis_dotProduct hA i i
  have hAb : ∀ i, A *ᵥ b i = μ i • b i := fun i => by
    rw [show b i = _ from eigBasis_apply hA i, hA.mulVec_eigenvectorBasis]
  have hμ : ∀ i, c₀ / 2 ≤ μ i := fun i => by
    have h := quad_pertMatrix_ge hd hε (b i)
    rw [hAb, dotProduct_smul, smul_eq_mul, hbb, mul_one, mul_one] at h
    exact h
  have hμpos : ∀ i, 0 < μ i := fun i => lt_of_lt_of_le (by positivity) (hμ i)
  have hd0 : ∀ m, 0 < d m := fun m => lt_of_lt_of_le hc₀ (hd m)
  have hS : 0 ≤ S := absSum_nonneg H
  refine ⟨hμ, ?_⟩
  -- for each `m`, the diagonal entry `βₘ = (A⁻¹)ₘₘ`
  have key : ∀ m, (1 / d m - ε * H m m / d m ^ 2 + 2 * S ^ 2 / c₀ ^ 3 * ε ^ 2) ^ (-γ) ≤
      ∑ i, (b i m) ^ 2 * μ i ^ γ := by
    intro m
    set x : Fin N → ℝ := ∑ i, (b i m / μ i) • b i with hx
    have hsingle : ∀ i, b i ⬝ᵥ Pi.single m 1 = b i m := fun i => by
      simp [dotProduct_single]
    have hAx : A *ᵥ x = Pi.single m 1 := by
      rw [hx, mulVec_sum]
      conv_rhs => rw [← sum_coeff_smul_eigBasis hA (Pi.single m 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hAb, smul_smul, hsingle, div_mul_cancel₀ _ (hμpos i).ne']
    have hcomp : ∀ j, d j * x j + ε * (H *ᵥ x) j = if j = m then 1 else 0 := fun j => by
      rw [← pertMatrix_mulVec_apply, ← show A = pertMatrix d H ε from rfl, hAx]
      simp [Pi.single_apply]
    have hxj : ∀ j, x j = ((if j = m then 1 else 0) - ε * (H *ᵥ x) j) / d j := fun j => by
      rw [← hcomp j]; field_simp [(hd0 j).ne']; ring
    -- `‖x‖ ≤ 2/c₀`
    have hquad := quad_pertMatrix_ge hd hε x
    rw [hAx, dotProduct_single, mul_one] at hquad
    have hxx : 0 ≤ x ⬝ᵥ x := by
      rw [dotProduct]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hxm := sq_le_dotProduct_self x m
    have hnorm : x ⬝ᵥ x ≤ (2 / c₀) ^ 2 := by
      have h1 : (c₀ / 2 * (x ⬝ᵥ x)) ^ 2 ≤ x ⬝ᵥ x := by
        refine le_trans ?_ hxm
        exact pow_le_pow_left₀ (by positivity) hquad 2
      rcases hxx.lt_or_eq with hpos | h0
      · have : (c₀ / 2) ^ 2 * (x ⬝ᵥ x) ≤ 1 := by
          have h2 : (c₀ / 2) ^ 2 * (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ 1 * (x ⬝ᵥ x) := by nlinarith
          exact le_of_mul_le_mul_right h2 hpos
        rw [div_pow, le_div_iff₀ (by positivity)]
        nlinarith
      · rw [← h0]; positivity
    have hxb : ∀ k, |x k| ≤ 2 / c₀ := fun k => by
      have h := (sq_le_dotProduct_self x k).trans hnorm
      rw [← sq_abs] at h
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h
    have hHx : ∀ j, |(H *ᵥ x) j| ≤ S * (2 / c₀) := fun j => abs_mulVec_le hxb j
    -- second-order expansion of `x m`
    set R := ∑ j, H m j * (H *ᵥ x) j / d j with hR
    have hHxm : (H *ᵥ x) m = H m m / d m - ε * R := by
      conv_lhs => rw [mulVec, dotProduct]
      rw [hR, Finset.mul_sum]
      have : ∀ j, H m j * x j = H m j * (if j = m then 1 else 0) / d j -
          ε * (H m j * (H *ᵥ x) j / d j) := fun j => by
        rw [hxj j]; field_simp [(hd0 j).ne']
      simp_rw [this, Finset.sum_sub_distrib]
      congr 1
      simp only [mul_ite, mul_one, mul_zero, ite_div, zero_div]
      exact Finset.sum_ite_eq' Finset.univ m (fun j => H m j / d j) |>.trans (ite_eq_left (Finset.mem_univ _))
    have hβ : x m = 1 / d m - ε * H m m / d m ^ 2 + ε ^ 2 * R / d m := by
      rw [hxj m, ite_eq_left rfl, hHxm]; field_simp [(hd0 m).ne']; ring
    have hRb : |R| ≤ 2 * S ^ 2 / c₀ ^ 2 := by
      rw [hR]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |H m j * (H *ᵥ x) j / d j| ≤ ∑ j, |H m j| * (S * (2 / c₀) / c₀) :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_div, abs_mul, abs_of_pos (hd0 j), mul_div_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [div_le_div_iff₀ (hd0 j) hc₀]
              calc |(H *ᵥ x) j| * c₀ ≤ S * (2 / c₀) * c₀ :=
                    mul_le_mul_of_nonneg_right (hHx j) hc₀.le
                _ ≤ S * (2 / c₀) * d j :=
                    mul_le_mul_of_nonneg_left (hd j) (by positivity)
        _ = (∑ j, |H m j|) * (S * (2 / c₀) / c₀) := by rw [Finset.sum_mul]
        _ ≤ S * (S * (2 / c₀) / c₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.single_le_sum (f := fun j => ∑ k, |H j k|)
              (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ m)
        _ = 2 * S ^ 2 / c₀ ^ 2 := by field_simp
    have hupper : x m ≤ 1 / d m - ε * H m m / d m ^ 2 + 2 * S ^ 2 / c₀ ^ 3 * ε ^ 2 := by
      rw [hβ]
      have : ε ^ 2 * R / d m ≤ 2 * S ^ 2 / c₀ ^ 3 * ε ^ 2 := by
        rw [div_le_iff₀ (hd0 m)]
        have h1 : ε ^ 2 * R ≤ ε ^ 2 * (2 * S ^ 2 / c₀ ^ 2) :=
          mul_le_mul_of_nonneg_left ((le_abs_self R).trans hRb) (sq_nonneg ε)
        have h2 : ε ^ 2 * (2 * S ^ 2 / c₀ ^ 2) ≤ 2 * S ^ 2 / c₀ ^ 3 * ε ^ 2 * d m := by
          have : 2 * S ^ 2 / c₀ ^ 3 * ε ^ 2 * d m =
              ε ^ 2 * (2 * S ^ 2 / c₀ ^ 2) * (d m / c₀) := by field_simp
          rw [this]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_div_iff₀ hc₀, one_mul]; exact hd m
        linarith
      linarith
    -- positivity of `x m`
    have hx0 : x ≠ 0 := by
      intro h
      have := congrFun hAx m
      rw [h, mulVec_zero] at this
      simp at this
    have hxpos : 0 < x ⬝ᵥ x := by
      rcases hxx.lt_or_eq with h | h
      · exact h
      · exfalso; apply hx0
        exact dotProduct_self_eq_zero.1 h.symm
    have hβpos : 0 < x m := lt_of_lt_of_le (by positivity) hquad
    -- `x m = ∑ wᵢ / μᵢ` and Jensen
    have hxm_sum : x m = ∑ i, (b i m) ^ 2 • (μ i)⁻¹ := by
      rw [hx, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have hw1 : ∑ i, (b i m) ^ 2 = 1 := by
      have h := dotProduct_self_eq_sum hA (Pi.single m 1)
      simpa [hsingle, dotProduct_single] using h.symm
    have hJ := (convexOn_rpow_neg hγ).map_sum_le (t := Finset.univ) (w := fun i => (b i m) ^ 2)
      (p := fun i => (μ i)⁻¹) (fun i _ => sq_nonneg _) hw1
      (fun i _ => Set.mem_Ioi.2 (inv_pos.2 (hμpos i)))
    rw [← hxm_sum] at hJ
    refine le_trans (Real.rpow_le_rpow_of_nonpos hβpos hupper (by linarith)) (hJ.trans ?_)
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_eq_mul, Real.inv_rpow (hμpos i).le, Real.rpow_neg (hμpos i).le, inv_inv]
  calc pertLower d H (2 * S ^ 2 / c₀ ^ 3) γ ε ≤ ∑ m, ∑ i, (b i m) ^ 2 * μ i ^ γ :=
        Finset.sum_le_sum fun m _ => key m
    _ = ∑ i, μ i ^ γ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        have : ∑ m, b i m ^ 2 = 1 := by
          rw [← hbb i, dotProduct]; exact Finset.sum_congr rfl fun m _ => sq _
        rw [this, one_mul]

end bounds

end LTFixedRank
