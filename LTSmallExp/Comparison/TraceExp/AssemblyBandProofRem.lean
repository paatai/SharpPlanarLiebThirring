import LTSmallExp.Comparison.TraceExp.AssemblyBandProofSchatten

/-!
# Section 10: the trace remainder of one band

(paper, lines 1777–1800 and 1853–1862.) The bound `RealFormData.traceRem_le_band` of the trace
remainder of one band by the excess term, the diagonal of `J₀` at the marks, the divided
differences of the pairs and the errors of (col).

* At a mark `z_i` (real), `(S₀)_ii(z_i) = 2π ⟨W₀_i, (1 + √Y₀ G_{A₀} √Y₀) W₀_i⟩`, so
  `|(S₀)_ii(z_i)| ≤ 2π C_M ‖W₀_i(z_i)‖² ≤ 2π C_M C ch_i` by (col).
* `(B_i⁺)² ≤ C ch_i` by (col).
* On the upper rectangle, `‖J′‖_{𝔖_{3/2}} ≤ ‖J₀‖ + 8π ‖diag A′‖ + ‖S₀‖` and, by Hölder,
  `‖S₀‖_{𝔖_{3/2}}^{3/2} ≤ 2 (2π)^{3/2} C_M^{3/2} ‖W₀(z̄)‖_{𝔖₃}^{3/2} ‖W₀(z)‖_{𝔖₃}^{3/2}`, while
  `‖B^*B‖_{𝔖_{3/2}}^{3/2} = ‖B‖_{𝔖₃}³`. Each `‖L‖_{𝔖₃}³ ≤ ‖L‖ ‖L‖_{HS}²` is at most
  `√(C e^{−c'K}) · C Σ cb_i` by both parts of (col).
-/

open MeasureTheory Matrix Set

noncomputable section

namespace LTSmallExp.Comparison.BandRem

open LTSmallExp.Comparison LTSmallExp.Comparison.BandSchatten
open LTFixedRank (L2C)

/-- `(a₁ + ⋯ + a₅)^{3/2} ≤ 3 (a₁^{3/2} + ⋯ + a₅^{3/2})` for `a_k ≥ 0` (`√5 ≤ 3`). -/
theorem rpow_sum_five_le {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (h₄ : 0 ≤ a₄) (h₅ : 0 ≤ a₅) :
    (a₁ + a₂ + a₃ + a₄ + a₅) ^ (3 / 2 : ℝ) ≤
      3 * (a₁ ^ (3 / 2 : ℝ) + a₂ ^ (3 / 2 : ℝ) + a₃ ^ (3 / 2 : ℝ) + a₄ ^ (3 / 2 : ℝ) +
        a₅ ^ (3 / 2 : ℝ)) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 5))
    (f := ![a₁, a₂, a₃, a₄, a₅]) (p := 3 / 2) (by norm_num) (fun i _ => by
      fin_cases i <;> simp [h₁, h₂, h₃, h₄, h₅])
  simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_five] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at h
  have h5 : ((5 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) - 1) ≤ 3 := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc √((5 : ℕ) : ℝ) ≤ √9 := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : 0 ≤ a₁ ^ (3 / 2 : ℝ) + a₂ ^ (3 / 2 : ℝ) + a₃ ^ (3 / 2 : ℝ) + a₄ ^ (3 / 2 : ℝ) +
      a₅ ^ (3 / 2 : ℝ) := by positivity
  exact h.trans (mul_le_mul_of_nonneg_right h5 hs)

theorem rpow_two_thirds_rpow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / (3 / 2) : ℝ)) ^ (3 / 2 : ℝ) = x := by
  rw [one_div, Real.rpow_inv_rpow hx (by norm_num)]

theorem schattenNorm_le_of_schattenPow_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} {a : ℝ} (h : schattenPow (3 / 2) A ≤ a) :
    schattenNorm (3 / 2) A ≤ a ^ (1 / (3 / 2) : ℝ) :=
  Real.rpow_le_rpow (schattenPow_nonneg _ _) h (by norm_num)

theorem famSchattenPow_three_le_of {N : ℕ} {v : Fin N → L2C} {E H : ℝ} (hE : 0 ≤ E)
    (hop : ∀ c : Fin N → ℂ, ‖∑ i, c i • v i‖ ^ 2 ≤ E * ∑ i, ‖c i‖ ^ 2)
    (hH : ∑ i, ‖v i‖ ^ 2 ≤ H) : famSchattenPow ℂ 3 v ≤ √E * H := by
  have hσ : famSingularValue ℂ v 0 ≤ √E :=
    famSingularValue_le_of_norm_sq_le (Real.sqrt_nonneg E) v
      (fun c => by rw [Real.sq_sqrt hE]; exact hop c) 0
  exact (famSchattenPow_three_le (𝕜 := ℂ) v).trans
    (mul_le_mul hσ hH (Finset.sum_nonneg fun i _ => sq_nonneg _) (Real.sqrt_nonneg E))

theorem rpow_three_halves_le_one_add_sq {b : ℝ} (hb : 0 ≤ b) : b ^ (3 / 2 : ℝ) ≤ (1 + b) ^ 2 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hb (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  have h1 : √b ≤ 1 + b := by nlinarith [Real.sq_sqrt hb, sq_nonneg (√b - 1), Real.sqrt_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb]

theorem const_le {J3 A₃ x u v k P8 Q : ℝ} (hJ3 : 0 ≤ J3) (hA : 0 ≤ A₃) (hx : 0 ≤ x)
    (hu : 1 ≤ u) (hv : v ≤ u) (hk : 0 ≤ k) (hP8 : 0 ≤ P8) (hQ : 0 ≤ Q) :
    3 * (J3 + P8 * A₃ + Q * (k * x) + v * (k * x) + v * (k * x)) ≤
      (3 + 3 * P8 + 3 * (Q + 2) * k) * (u * (J3 + A₃ + x)) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 0 ≤ (u - 1) * J3 := mul_nonneg (by linarith) hJ3
  have h2 : 0 ≤ u * A₃ := mul_nonneg hu0 hA
  have h3 : 0 ≤ u * x := mul_nonneg hu0 hx
  have h4 : 0 ≤ P8 * u * J3 := mul_nonneg (mul_nonneg hP8 hu0) hJ3
  have h5 : 0 ≤ P8 * (u - 1) * A₃ := mul_nonneg (mul_nonneg hP8 (by linarith)) hA
  have h6 : 0 ≤ P8 * u * x := mul_nonneg (mul_nonneg hP8 hu0) hx
  have h7 : 0 ≤ (Q + 2) * k * u * (J3 + A₃) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hk) hu0) (by linarith)
  have h8 : 0 ≤ Q * k * (u - 1) * x := mul_nonneg (mul_nonneg (mul_nonneg hQ hk) (by linarith)) hx
  have h9 : 0 ≤ k * (u - v) * x := mul_nonneg (mul_nonneg hk (by linarith)) hx
  nlinarith [h1, h2, h3, h4, h5, h6, h7, h8, h9]

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice)

theorem re_Jp_diag (z : ℂ) (i : Fin N) :
    (D.Jp P z i i).re = (D.J₀ z i i).re + 8 * Real.pi * D.excA P i + (D.S₀ P z i i).re := by
  simp only [RealFormData.Jp, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]

theorem norm_S₀_self_le (x : ℝ) (i : Fin N) :
    ‖D.S₀ P x i i‖ ≤ 2 * Real.pi *
      ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ x ∘L sqrtMulC D.Y₀‖ *
        ‖D.W₀ P i x‖ ^ 2 := by
  rw [RealFormData.S₀, Matrix.of_apply, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le, mul_assoc (2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖D.W₀ P i x‖ * ‖((1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ x ∘L sqrtMulC D.Y₀)
        (D.W₀ P i x)‖
      ≤ ‖D.W₀ P i x‖ * (‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ x ∘L sqrtMulC D.Y₀‖ *
          ‖D.W₀ P i x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _)
    _ = _ := by ring

theorem colSup_sq_le {i : Fin N} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z ∈ halfRect D.d D.T (D.zm i), ‖D.Bcol P i z‖ ^ 2 ≤ a) :
    D.colSup P i ^ 2 ≤ a := by
  have h1 : D.colSup P i ≤ √a := Real.iSup_le (fun z => by
    have := Real.abs_le_sqrt (h z.1 z.2)
    rwa [abs_of_nonneg (norm_nonneg _)] at this) (Real.sqrt_nonneg a)
  have h0 : 0 ≤ D.colSup P i := Real.iSup_nonneg fun z => norm_nonneg _
  calc D.colSup P i ^ 2 ≤ √a ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = a := Real.sq_sqrt ha

theorem sqSupE_toReal_le {Sq : ℝ} (hSq : 0 ≤ Sq)
    (h : ∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) : D.sqSupE.toReal ≤ Sq :=
  ENNReal.toReal_le_of_le_ofReal hSq (iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (h z hz))

theorem bSupE_toReal_le {Cb Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
      Cb * (schattenNorm (3 / 2) (D.gramB P z) +
        schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ Y) :
    (D.bSupE P Cb).toReal ≤ Y :=
  ENNReal.toReal_le_of_le_ofReal hY (iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (h z hz))

theorem S₀_eq_smul_sesqMatrix (z : ℂ) :
    D.S₀ P z = ((2 * Real.pi : ℝ) : ℂ) • sesqMatrix (fun i => D.W₀ P i (starRingEnd ℂ z))
      ((1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀)
      (fun j => D.W₀ P j z) := by
  ext i j
  simp [RealFormData.S₀, sesqMatrix, smul_eq_mul]

theorem famSchattenNorm_three_rpow' {v : Fin N → L2C} :
    famSchattenNorm ℂ 3 v ^ (3 / 2 : ℝ) = √(famSchattenPow ℂ 3 v) := by
  unfold famSchattenNorm
  rw [← Real.rpow_mul (famSchattenPow_nonneg _ _), Real.sqrt_eq_rpow]
  norm_num

theorem schattenPow_S₀_le (z : ℂ) {e CM : ℝ}
    (h₁ : famSchattenPow ℂ 3 (fun i => D.W₀ P i (starRingEnd ℂ z)) ≤ e)
    (h₂ : famSchattenPow ℂ 3 (fun i => D.W₀ P i z) ≤ e)
    (hM : ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ CM) :
    schattenPow (3 / 2) (D.S₀ P z) ≤
      2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * CM ^ (3 / 2 : ℝ) * e := by
  have he : 0 ≤ e := (famSchattenPow_nonneg _ _).trans h₂
  have hCM : 0 ≤ CM := (norm_nonneg _).trans hM
  have hCM32 : 0 ≤ CM ^ (3 / 2 : ℝ) := Real.rpow_nonneg hCM _
  rw [S₀_eq_smul_sesqMatrix, schattenPow_smul (by norm_num), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have hH := schattenPow_sesqMatrix_le (𝕜 := ℂ) (p := 3) (q := 3) (r := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => D.W₀ P i (starRingEnd ℂ z))
    ((1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (fun j => D.W₀ P j z)
  rw [famSchattenNorm_three_rpow', famSchattenNorm_three_rpow'] at hH
  have hM' : ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ^ (3 / 2 : ℝ) ≤
      CM ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hM (by norm_num)
  have hs₁ : √(famSchattenPow ℂ 3 (fun i => D.W₀ P i (starRingEnd ℂ z))) ≤ √e :=
    Real.sqrt_le_sqrt h₁
  have hs₂ : √(famSchattenPow ℂ 3 (fun i => D.W₀ P i z)) ≤ √e := Real.sqrt_le_sqrt h₂
  have hee : √e * √e = e := Real.mul_self_sqrt he
  have h2π : 0 ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) := by positivity
  calc (2 * Real.pi) ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (sesqMatrix _ _ _)
      ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) *
          (2 * ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ^
            (3 / 2 : ℝ) * √(famSchattenPow ℂ 3 (fun i => D.W₀ P i (starRingEnd ℂ z))) *
              √(famSchattenPow ℂ 3 (fun i => D.W₀ P i z))) :=
        mul_le_mul_of_nonneg_left hH h2π
    _ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) * (2 * CM ^ (3 / 2 : ℝ) * √e * √e) := by
        refine mul_le_mul_of_nonneg_left ?_ h2π
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hM' two_pos.le) hs₁
          (Real.sqrt_nonneg _) (by positivity)) hs₂ (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * CM ^ (3 / 2 : ℝ) * e := by
        rw [mul_assoc (2 * CM ^ (3 / 2 : ℝ)), hee]; ring

theorem schattenPow_gramB (z : ℂ) :
    schattenPow (3 / 2) (D.gramB P z) = famSchattenPow ℂ 3 (fun i => D.Bcol P i z) := by
  have h := schattenPow_gram (𝕜 := ℂ) (s := 3 / 2) (by norm_num) (fun i => D.Bcol P i z)
  rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at h
  exact h

theorem schattenPow_excA_diag :
    schattenPow (3 / 2) (((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ)) =
      (8 * Real.pi) ^ (3 / 2 : ℝ) * ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) := by
  have h := schattenPow_diagonal_ofReal (𝕜 := ℂ) (p := 3 / 2) (by norm_num) (D.excA P)
  rw [schattenPow_smul (by norm_num), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact congrArg _ h

/-- The diagonal of `J′` at the marks (line 1787): `(S₀)_ii(z_i)` is controlled through
`‖W₀_i(z_i)‖² ≤ C ch_i`, and `w ≤ 2`. -/
theorem marks_le {C₀ CMp : ℝ} (hC₀ : 0 < C₀) (hCMp0 : 0 ≤ CMp) (hd : 0 < D.d) (hT : 0 < D.T)
    (hcol : ∀ z ∈ bandRect D.d, ∀ i,
      ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C₀ * D.colBound i z)
    (hM : ∀ z ∈ bandRect D.d,
      ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ CMp)
    {w : ℝ → ℝ} {ch : Fin N → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw2 : ∀ x, w x ≤ 2)
    (hwsupp : ∀ x, 11 / 20 * D.d < |x| → w x = 0) (hch : ∀ i, 0 ≤ ch i)
    (hchb : ∀ i, ∀ z ∈ halfRect D.d D.T (D.zm i), D.colBound i z ≤ ch i) :
    ∑ i, w (D.zm i) * (D.Jp P (D.zm i) i i).re ≤
      ∑ i, w (D.zm i) * (D.J₀ (D.zm i) i i).re + 16 * Real.pi * ∑ i, |D.excA P i| +
        4 * Real.pi * CMp * C₀ * ∑ i, ch i := by
  have hmark : ∀ i, w (D.zm i) * (D.Jp P (D.zm i) i i).re ≤
      w (D.zm i) * (D.J₀ (D.zm i) i i).re + 16 * Real.pi * |D.excA P i| +
        4 * Real.pi * CMp * C₀ * ch i := by
    intro i
    have hw := hw0 (D.zm i)
    have hw2' := hw2 (D.zm i)
    have hA : w (D.zm i) * (8 * Real.pi * D.excA P i) ≤ 16 * Real.pi * |D.excA P i| := by
      have h1 : 8 * Real.pi * D.excA P i ≤ 8 * Real.pi * |D.excA P i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      calc w (D.zm i) * (8 * Real.pi * D.excA P i)
          ≤ w (D.zm i) * (8 * Real.pi * |D.excA P i|) := mul_le_mul_of_nonneg_left h1 hw
        _ ≤ 2 * (8 * Real.pi * |D.excA P i|) := mul_le_mul_of_nonneg_right hw2' (by positivity)
        _ = 16 * Real.pi * |D.excA P i| := by ring
    have hS : w (D.zm i) * (D.S₀ P (D.zm i) i i).re ≤ 4 * Real.pi * CMp * C₀ * ch i := by
      have hchi := hch i
      by_cases hwz : w (D.zm i) = 0
      · rw [hwz, zero_mul]; positivity
      · have habs : |D.zm i| ≤ 11 / 20 * D.d := not_lt.1 fun h => hwz (hwsupp _ h)
        have hzb : ((D.zm i : ℝ) : ℂ) ∈ bandRect D.d := by
          refine ⟨?_, ?_⟩
          · simp only [Complex.ofReal_re]; linarith
          · simp only [Complex.ofReal_im, abs_zero]; positivity
        have hzh : ((D.zm i : ℝ) : ℂ) ∈ halfRect D.d D.T (D.zm i) := by
          refine ⟨hzb, ?_⟩
          simp only [Complex.ofReal_re]
          have : 0 < 2 / D.T := by positivity
          linarith
        have h2 : ‖D.W₀ P i (D.zm i)‖ ^ 2 ≤ C₀ * ch i := by
          have h3 := hcol _ hzb i
          have h4 := mul_le_mul_of_nonneg_left (hchb i _ hzh) hC₀.le
          linarith [sq_nonneg ‖D.Bcol P i (D.zm i)‖]
        have h4 : (D.S₀ P (D.zm i) i i).re ≤ 2 * Real.pi * CMp * (C₀ * ch i) := by
          refine (Complex.re_le_norm _).trans ((norm_S₀_self_le D P (D.zm i) i).trans ?_)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hM _ hzb) Real.two_pi_pos.le) h2
            (sq_nonneg _) (by positivity)
        calc w (D.zm i) * (D.S₀ P (D.zm i) i i).re
            ≤ w (D.zm i) * (2 * Real.pi * CMp * (C₀ * ch i)) := mul_le_mul_of_nonneg_left h4 hw
          _ ≤ 2 * (2 * Real.pi * CMp * (C₀ * ch i)) :=
              mul_le_mul_of_nonneg_right hw2' (by positivity)
          _ = 4 * Real.pi * CMp * C₀ * ch i := by ring
    rw [re_Jp_diag, mul_add, mul_add]
    linarith
  calc _ ≤ ∑ i, (w (D.zm i) * (D.J₀ (D.zm i) i i).re + 16 * Real.pi * |D.excA P i| +
        4 * Real.pi * CMp * C₀ * ch i) := Finset.sum_le_sum fun i _ => hmark i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]

/-- `Σ (B_i⁺)² ≤ C Σ ch_i` (line 1678) by the first part of (col). -/
theorem colSup_sum_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hcol : ∀ z ∈ bandRect D.d, ∀ i,
      ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C₀ * D.colBound i z)
    {ch : Fin N → ℝ} (hch : ∀ i, 0 ≤ ch i)
    (hchb : ∀ i, ∀ z ∈ halfRect D.d D.T (D.zm i), D.colBound i z ≤ ch i) :
    ∑ i, D.colSup P i ^ 2 ≤ C₀ * ∑ i, ch i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => colSup_sq_le D P (mul_nonneg hC₀.le (hch i)) fun z hz => ?_
  have h1 := hcol z hz.1 i
  have h2 := mul_le_mul_of_nonneg_left (hchb i z hz) hC₀.le
  linarith [sq_nonneg ‖D.W₀ P i z‖]

/-- `‖W₀(z)‖_{𝔖₃}³, ‖B(z)‖_{𝔖₃}³ ≤ √E · C Σ cb_i` on the band rectangle, from (col) with the
operator bound `E`. -/
theorem famSchattenPow_le {C₀ E : ℝ} (hC₀ : 0 < C₀) (hE : 0 ≤ E) {cb : Fin N → ℝ}
    (hcol : ∀ z ∈ bandRect D.d,
      (∀ i, ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C₀ * D.colBound i z) ∧
      ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 + ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤
        E * ∑ i, ‖c i‖ ^ 2)
    (hcbb : ∀ i, ∀ z ∈ bandRect D.d, D.colBound i z ≤ cb i) (z : ℂ) (hz : z ∈ bandRect D.d) :
    famSchattenPow ℂ 3 (fun i => D.W₀ P i z) ≤ √E * (C₀ * ∑ i, cb i) ∧
      famSchattenPow ℂ 3 (fun i => D.Bcol P i z) ≤ √E * (C₀ * ∑ i, cb i) := by
  obtain ⟨h1, h2⟩ := hcol z hz
  have hcb : ∀ i, C₀ * D.colBound i z ≤ C₀ * cb i := fun i =>
    mul_le_mul_of_nonneg_left (hcbb i z hz) hC₀.le
  refine ⟨famSchattenPow_three_le_of hE (fun c => ?_) ?_,
    famSchattenPow_three_le_of hE (fun c => ?_) ?_⟩
  · linarith [h2 c, sq_nonneg ‖∑ i, c i • D.Bcol P i z‖]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    beta_reduce
    linarith [h1 i, hcb i, sq_nonneg ‖D.Bcol P i z‖]
  · linarith [h2 c, sq_nonneg ‖∑ i, c i • D.W₀ P i z‖]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    beta_reduce
    linarith [h1 i, hcb i, sq_nonneg ‖D.W₀ P i z‖]

/-- The supremum `bSupE` (lines 1795–1800): the `𝔖_{3/2}` triangle inequality for
`J′ = J₀ + 8π diag(A′) + S₀`, Hölder for `S₀`, and `‖B^*B‖_{𝔖_{3/2}}^{3/2} = ‖B‖_{𝔖₃}³`. -/
theorem bSupE_rpow_le {CMp Cb J3 e : ℝ} (hCMp0 : 0 ≤ CMp) (hCb : 0 ≤ Cb) (hJ3 : 0 ≤ J3)
    (he0 : 0 ≤ e) (hd1 : D.d ≤ 1)
    (hM : ∀ z ∈ bandRect D.d,
      ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ CMp)
    (hJ3b : ∀ z ∈ upperRect D.d, schattenPow (3 / 2) (D.J₀ z) ≤ J3)
    (hfamW : ∀ z ∈ bandRect D.d, famSchattenPow ℂ 3 (fun i => D.W₀ P i z) ≤ e)
    (hfamB : ∀ z ∈ bandRect D.d, famSchattenPow ℂ 3 (fun i => D.Bcol P i z) ≤ e) :
    (D.bSupE P Cb).toReal ^ (3 / 2 : ℝ) ≤
      3 * (J3 + (8 * Real.pi) ^ (3 / 2 : ℝ) * ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) +
        2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * CMp ^ (3 / 2 : ℝ) * e +
          Cb ^ (3 / 2 : ℝ) * e + Cb ^ (3 / 2 : ℝ) * e) := by
  obtain ⟨aA, haA⟩ : ∃ aA, aA = (8 * Real.pi) ^ (3 / 2 : ℝ) * ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) :=
    ⟨_, rfl⟩
  have haA0 : 0 ≤ aA := by rw [haA]; positivity
  obtain ⟨aS, haS⟩ : ∃ aS, aS = 2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * CMp ^ (3 / 2 : ℝ) * e :=
    ⟨_, rfl⟩
  have haS0 : 0 ≤ aS := by rw [haS]; positivity
  rw [← haA, ← haS]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = J3 ^ (1 / (3 / 2) : ℝ) + aA ^ (1 / (3 / 2) : ℝ) +
      aS ^ (1 / (3 / 2) : ℝ) + Cb * e ^ (1 / (3 / 2) : ℝ) + Cb * e ^ (1 / (3 / 2) : ℝ) :=
    ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hX : ∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
      Cb * (schattenNorm (3 / 2) (D.gramB P z) +
        schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ Y := by
    intro z hz
    have hzb : z ∈ bandRect D.d := upperRect_subset_bandRect _ hz
    have hzb' : starRingEnd ℂ z ∈ bandRect D.d := conj_mem_bandRect hzb
    have him1 : z.im ≤ 1 := by have := hz.2.2; linarith
    have h1 := schattenNorm_add_le (𝕜 := ℂ) (p := 3 / 2) (by norm_num)
      (D.J₀ z + ((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ)) (D.S₀ P z)
    have h2 := schattenNorm_add_le (𝕜 := ℂ) (p := 3 / 2) (by norm_num) (D.J₀ z)
      (((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ))
    have h3 : schattenNorm (3 / 2) (D.J₀ z) ≤ J3 ^ (1 / (3 / 2) : ℝ) :=
      schattenNorm_le_of_schattenPow_le (hJ3b z hz)
    have h4 : schattenNorm (3 / 2) (((8 * Real.pi : ℝ) : ℂ) • diagonal fun i => (D.excA P i : ℂ))
        ≤ aA ^ (1 / (3 / 2) : ℝ) :=
      schattenNorm_le_of_schattenPow_le (by rw [schattenPow_excA_diag, haA])
    have h5 : schattenNorm (3 / 2) (D.S₀ P z) ≤ aS ^ (1 / (3 / 2) : ℝ) :=
      schattenNorm_le_of_schattenPow_le (by
        rw [haS]
        exact schattenPow_S₀_le D P z (hfamW _ hzb') (hfamW _ hzb) (hM z hzb))
    have hG1 : schattenNorm (3 / 2) (D.gramB P z) ≤ e ^ (1 / (3 / 2) : ℝ) :=
      schattenNorm_le_of_schattenPow_le (by rw [schattenPow_gramB]; exact hfamB z hzb)
    have hG2 : schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z)) ≤ e ^ (1 / (3 / 2) : ℝ) :=
      schattenNorm_le_of_schattenPow_le (by rw [schattenPow_gramB]; exact hfamB _ hzb')
    have hJp : schattenNorm (3 / 2) (D.Jp P z) ≤
        J3 ^ (1 / (3 / 2) : ℝ) + aA ^ (1 / (3 / 2) : ℝ) + aS ^ (1 / (3 / 2) : ℝ) := by
      have : D.Jp P z = D.J₀ z + ((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)) +
          D.S₀ P z := rfl
      rw [this]
      linarith
    have hn0 := schattenNorm_nonneg (3 / 2) (D.Jp P z)
    have h6 : z.im * schattenNorm (3 / 2) (D.Jp P z) ≤ schattenNorm (3 / 2) (D.Jp P z) :=
      mul_le_of_le_one_left hn0 him1
    have h7 := mul_le_mul_of_nonneg_left (add_le_add hG1 hG2) hCb
    rw [hY]
    linarith
  have hb : (D.bSupE P Cb).toReal ^ (3 / 2 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg (bSupE_toReal_le D P hY0 hX) (by norm_num)
  refine hb.trans ?_
  rw [hY]
  refine (rpow_sum_five_le (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity)).trans (le_of_eq ?_)
  rw [rpow_two_thirds_rpow hJ3, rpow_two_thirds_rpow haA0, rpow_two_thirds_rpow haS0,
    Real.mul_rpow hCb (by positivity), rpow_two_thirds_rpow he0]

theorem sqrt_mul_exp_mul {C₀ c' K S : ℝ} (hC₀ : 0 ≤ C₀) :
    √(C₀ * Real.exp (-(c' * K))) * (C₀ * S) =
      C₀ ^ (3 / 2 : ℝ) * (Real.exp (-(c' / 2 * K)) * S) := by
  rw [Real.sqrt_mul hC₀]
  have h1 : Real.exp (-(c' * K)) = Real.exp (-(c' / 2 * K)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : C₀ ^ (3 / 2 : ℝ) = √C₀ * C₀ := by
    rcases hC₀.eq_or_lt with h | h
    · subst h; simp
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add h,
      Real.rpow_one]
  rw [h1, Real.sqrt_sq (Real.exp_pos _).le, h2]
  ring

/-- The statement of `RealFormData.traceRem_le_band`. -/
theorem traceRem_le_band_aux : ∀ Cu Cψ CM : ℝ, ∃ C c₂ g₀ K₀ : ℝ, 0 < C ∧ 0 < c₂ ∧
    0 < g₀ ∧ ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu →
      D.Cutoffs Cψ P.ψ P.χ → D.g ≤ g₀ → K₀ ≤ D.K →
      (∀ z ∈ bandRect D.d,
        ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ CM) →
      ∀ (w : ℝ → ℝ) (K W Cb Sq J3 : ℝ) (cb ch : Fin N → ℝ),
        (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) → (∀ x, 11 / 20 * D.d < |x| → w x = 0) →
        0 ≤ K → 0 ≤ W → 0 ≤ Cb → 0 ≤ Sq → 0 ≤ J3 → (∀ i, 0 ≤ cb i) → (∀ i, 0 ≤ ch i) →
        (∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) →
        (∀ z ∈ upperRect D.d, schattenPow (3 / 2) (D.J₀ z) ≤ J3) →
        (∀ i, ∀ z ∈ bandRect D.d, D.colBound i z ≤ cb i) →
        (∀ i, ∀ z ∈ halfRect D.d D.T (D.zm i), D.colBound i z ≤ ch i) →
        D.traceRem P w K W Cb ≤
          (D.exc P).card * (∫ x, w x) + ∑ i, w (D.zm i) * (D.J₀ (D.zm i) i i).re +
            ∑ i, ∑ j ∈ Finset.Ioi i,
              divDiff (fun x : ℝ => w x * (D.Q x i j * D.Q x j i).re) (D.zm i) (D.zm j) +
            C * (∑ i, |D.excA P i| + (1 + K * D.T * W) * ∑ i, ch i) +
            C * K * W * (D.d ^ 5)⁻¹ * (Sq + (1 + Cb) ^ 2 *
              (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) + Real.exp (-(c₂ * D.K)) * ∑ i, cb i)) := by
  intro Cu Cψ CM
  obtain ⟨C₀, c', g₀, K₀, hC₀, hc', hg₀, hcol⟩ := elim_col Cu Cψ
  obtain ⟨CMp, hCMp⟩ : ∃ CMp, CMp = max CM 0 := ⟨_, rfl⟩
  have hCMp0 : 0 ≤ CMp := hCMp ▸ le_max_right _ _
  have hCMle : CM ≤ CMp := hCMp ▸ le_max_left _ _
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 3 + 3 * (8 * Real.pi) ^ (3 / 2 : ℝ) +
      3 * (2 * (2 * Real.pi) ^ (3 / 2 : ℝ) * CMp ^ (3 / 2 : ℝ) + 2) * C₀ ^ (3 / 2 : ℝ) :=
    ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 16 * Real.pi + 4 * Real.pi * CMp * C₀ + C₀ + 1 + C' := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have hCM0 : 0 ≤ 4 * Real.pi * CMp * C₀ := by positivity
  have hC16 : 16 * Real.pi ≤ C := by rw [hC]; linarith
  have hC4 : 4 * Real.pi * CMp * C₀ ≤ C := by rw [hC]; linarith
  have hCC₀ : C₀ ≤ C := by rw [hC]; linarith
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have hCC' : C' ≤ C := by rw [hC]; linarith
  refine ⟨C, c' / 2, g₀, K₀, by linarith, by positivity, hg₀, ?_⟩
  intro N D P hD hP hg hK hM w K W Cb Sq J3 cb ch hw0 hw2 hwsupp hK0 hW0 hCb hSq hJ3 hcb hch
    hSqb hJ3b hcbb hchb
  have hd : 0 < D.d := hD.d_pos
  have hT : 0 < D.T := lt_of_lt_of_le (by positivity) hD.T_ge
  have hcolz := hcol N D P hD hP hg hK
  have hM' : ∀ z ∈ bandRect D.d,
      ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ CMp :=
    fun z hz => (hM z hz).trans hCMle
  have hch0 : 0 ≤ ∑ i, ch i := Finset.sum_nonneg fun i _ => hch i
  have hcb0 : 0 ≤ ∑ i, cb i := Finset.sum_nonneg fun i _ => hcb i
  have hA0 : 0 ≤ ∑ i, |D.excA P i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hA30 : 0 ≤ ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) := Finset.sum_nonneg fun i _ => by positivity
  have hmarkS := marks_le D P hC₀ hCMp0 hd hT (fun z hz => (hcolz z hz).1) hM' hw0 hw2 hwsupp
    hch hchb
  have hcs := colSup_sum_le D P hC₀ (fun z hz => (hcolz z hz).1) hch hchb
  have hsq := sqSupE_toReal_le D hSq hSqb
  have hfam := famSchattenPow_le D P hC₀ (E := C₀ * Real.exp (-(c' * D.K))) (by positivity)
    hcolz hcbb
  have he0 : 0 ≤ √(C₀ * Real.exp (-(c' * D.K))) * (C₀ * ∑ i, cb i) := by positivity
  have hb := bSupE_rpow_le D P hCMp0 hCb hJ3 he0 hD.d_le hM' hJ3b (fun z hz => (hfam z hz).1)
    (fun z hz => (hfam z hz).2)
  rw [sqrt_mul_exp_mul hC₀.le] at hb
  have hbSup : (D.bSupE P Cb).toReal ^ (3 / 2 : ℝ) ≤
      C' * ((1 + Cb) ^ 2 * (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) +
        Real.exp (-(c' / 2 * D.K)) * ∑ i, cb i)) := by
    refine hb.trans ?_
    rw [hC']
    have hu : 1 ≤ (1 + Cb) ^ 2 := by nlinarith
    exact const_le hJ3 hA30 (by positivity) hu (rpow_three_halves_le_one_add_sq hCb)
      (by positivity) (by positivity) (by positivity)
  have hKTW : 0 ≤ K * D.T * W := by positivity
  have hm : 0 ≤ K * W * (D.d ^ 5)⁻¹ := by positivity
  have hR0 : 0 ≤ (1 + Cb) ^ 2 * (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) +
      Real.exp (-(c' / 2 * D.K)) * ∑ i, cb i) := by positivity
  have F2 : K * D.T * W * ∑ i, D.colSup P i ^ 2 ≤ K * D.T * W * (C₀ * ∑ i, ch i) :=
    mul_le_mul_of_nonneg_left hcs hKTW
  have F3 : K * W * (D.d ^ 5)⁻¹ * (D.sqSupE.toReal + (D.bSupE P Cb).toReal ^ (3 / 2 : ℝ)) ≤
      K * W * (D.d ^ 5)⁻¹ * (Sq + C' * ((1 + Cb) ^ 2 * (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) +
        Real.exp (-(c' / 2 * D.K)) * ∑ i, cb i))) :=
    mul_le_mul_of_nonneg_left (add_le_add hsq hbSup) hm
  have F4 : 16 * Real.pi * ∑ i, |D.excA P i| ≤ C * ∑ i, |D.excA P i| :=
    mul_le_mul_of_nonneg_right hC16 hA0
  have F5 : 4 * Real.pi * CMp * C₀ * ∑ i, ch i ≤ C * ∑ i, ch i :=
    mul_le_mul_of_nonneg_right hC4 hch0
  have F6 : K * D.T * W * (C₀ * ∑ i, ch i) ≤ K * D.T * W * (C * ∑ i, ch i) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCC₀ hch0) hKTW
  have F7 : Sq + C' * ((1 + Cb) ^ 2 * (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) +
        Real.exp (-(c' / 2 * D.K)) * ∑ i, cb i)) ≤
      C * (Sq + (1 + Cb) ^ 2 * (J3 + ∑ i, |D.excA P i| ^ (3 / 2 : ℝ) +
        Real.exp (-(c' / 2 * D.K)) * ∑ i, cb i)) := by
    have := mul_le_mul_of_nonneg_right hC1 hSq
    have := mul_le_mul_of_nonneg_right hCC' hR0
    linarith
  have F8 := mul_le_mul_of_nonneg_left F7 hm
  unfold RealFormData.traceRem
  linarith [hmarkS, F2, F3, F4, F5, F6, F8]

end LTSmallExp.Comparison.BandRem
