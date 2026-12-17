import LTSmallExp.Comparison.Reduction.BandSmallNorms

/-!
# Section 9: smallness of the band data, at the level of the sites

(Paper, lines 1576–1600, 1794.) For the sites `S` of a band, `BandSites.small_of_bounds`: the
hypotheses `S.SmallHyp κc d (K/2) (K/2 − 1) T` with `d = d₀' = g^{.03}`, `K = g^{−.039}` and the
tail bound `T = e^{−1/(2g)}·96(1 + 2/(10⁴K))³`, the bounds `‖F‖ ≤ C_F g^{−C_F} λ` of (fastF),
`‖𝒰ᵀ𝒰‖ ≤ C_U g^{−C_U}` of (cubes) and `|I_i| ≤ e^{−c'J} g^{−2} B` of the inner weights give
`RealFormData.Small g₀ K_c C_s` for the band data with `λ = g^M`, `M ≥ C_F + 1`, for small `g`:
* `K ≥ K_c(1 + log(1/d))`;
* `‖Q‖ ≤ C e^{−K/64}` (`BandSmall.exists_specNorm_Qm_le` with `R = K/2`);
* the terms of `J₀`: `2π‖F‖ ≤ 2πC_F g`, `C_J e^{−c_J K}‖𝒰ᵀ𝒰‖ ≤ C_J C_U e^{−c_J K} g^{−C_U}`,
  `C_J‖NᵀN‖ ≤ C e^{−K/64}`, `(C_J/d)‖PᵀP‖ ≤ (C/d)(e^{−1/(2g)} + e^{−K/16})` and
  `C_I max_i |I_i| ≤ C_I B e^{−c'J} g^{−2}`; each is at most `d/(5C_s)` for small `g`.

`c_J > 0` is needed: otherwise the term `C_J e^{−c_J K} 𝒰ᵀ𝒰` is not small. Hypotheses with a larger
`R'` or a smaller tail bound reduce to these by `BandSites.SmallHyp.mono`.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

namespace BandSmall

/-- A term `X ≤ A E` is at most `g^s/D` once `A D g^{−s} E ≤ 1`. -/
theorem le_rpow_div_of_mul_le {g s A E X D : ℝ} (hg : 0 < g) (hD : 0 < D) (hX : X ≤ A * E)
    (h : A * D * (g ^ (-s) * E) ≤ 1) : X ≤ g ^ s / D := by
  have hgs : 0 < g ^ s := Real.rpow_pos_of_pos hg s
  have e : g ^ s / D * (A * D * (g ^ (-s) * E)) = A * E := by
    rw [Real.rpow_neg hg.le]
    field_simp
  calc X ≤ A * E := hX
    _ = g ^ s / D * (A * D * (g ^ (-s) * E)) := e.symm
    _ ≤ g ^ s / D * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = g ^ s / D := mul_one _

theorem mem_Icc_of_abs_log_le {x : ℝ} (hx : 0 < x) (h : |Real.log x| ≤ 1 / 5) :
    1 / 2 ≤ x ∧ x ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hl2 := Real.log_two_gt_d9
  constructor
  · have : Real.log (1 / 2) ≤ Real.log x := by
      rw [one_div, Real.log_inv]
      linarith
    exact (Real.log_le_log_iff (by norm_num) hx).1 this
  · have : Real.log x ≤ Real.log 2 := by linarith
    exact (Real.log_le_log_iff hx (by norm_num)).1 this

theorem exp_sq_eq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem scal_Q {K : ℝ} (hK : 128 ≤ K) :
    Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3) ≤ 144 * Real.exp (-(K / 64)) := by
  have h1 : 32 / (K / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : (1 + 32 / (K / 2)) ^ 3 ≤ 2 ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have e : -(K / 2 / 32) = -(K / 64) := by ring
  rw [e]
  have := Real.exp_pos (-(K / 64))
  nlinarith

theorem scal_N {K : ℝ} (hK : 128 ≤ K) :
    (Real.exp (-(K / 2 / 64)) * (18 * (1 + 64 / (K / 2)) ^ 3)) ^ 2 ≤
      144 ^ 2 * Real.exp (-(K / 64)) := by
  have h1 : 64 / (K / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : (1 + 64 / (K / 2)) ^ 3 ≤ 2 ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h3 : 18 * (1 + 64 / (K / 2)) ^ 3 ≤ 144 := by linarith
  have h0 : 0 ≤ 18 * (1 + 64 / (K / 2)) ^ 3 := by positivity
  rw [mul_pow, exp_sq_eq, show 2 * -(K / 2 / 64) = -(K / 64) by ring, mul_comm]
  gcongr

theorem scal_P {K g : ℝ} (hK : 128 ≤ K) :
    Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * K)) ^ 3) *
        (1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3)) +
      Real.exp (-((K / 2 - 1) / 16)) * (18 * (1 + 16 / (K / 2)) ^ 3) *
        (Real.exp (-((K / 2 - 1) / 16)) * (18 * 17 ^ 3)) ≤
      768 * 145 * Real.exp (-(1 / (2 * g))) +
        Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(K / 16)) := by
  have hE := Real.exp_pos (-(1 / (2 * g)))
  have hT1 : 2 / (10 ^ 4 * K) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hT2 : (1 + 2 / (10 ^ 4 * K)) ^ 3 ≤ 2 ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hT : 96 * (1 + 2 / (10 ^ 4 * K)) ^ 3 ≤ 768 := by linarith
  have hQ := scal_Q hK
  have hQ1 : Real.exp (-(K / 64)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hX : 1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3) ≤ 145 := by nlinarith
  have hX0 : 0 ≤ 1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3) := by positivity
  have h16 : 16 / (K / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h16' : (1 + 16 / (K / 2)) ^ 3 ≤ 2 ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hY : 18 * (1 + 16 / (K / 2)) ^ 3 ≤ 144 := by linarith
  have hY0 : 0 ≤ 18 * (1 + 16 / (K / 2)) ^ 3 := by positivity
  have hEE : Real.exp (-((K / 2 - 1) / 16)) * Real.exp (-((K / 2 - 1) / 16)) =
      Real.exp (1 / 8) * Real.exp (-(K / 16)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hEE0 : 0 ≤ Real.exp (1 / 8) * Real.exp (-(K / 16)) := by positivity
  have hA : Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * K)) ^ 3) *
      (1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3)) ≤
      768 * 145 * Real.exp (-(1 / (2 * g))) := by
    calc Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * K)) ^ 3) *
          (1 + Real.exp (-(K / 2 / 32)) * (18 * (1 + 32 / (K / 2)) ^ 3))
        ≤ Real.exp (-(1 / (2 * g))) * 768 * 145 := by gcongr
      _ = 768 * 145 * Real.exp (-(1 / (2 * g))) := by ring
  have hB : Real.exp (-((K / 2 - 1) / 16)) * (18 * (1 + 16 / (K / 2)) ^ 3) *
      (Real.exp (-((K / 2 - 1) / 16)) * (18 * 17 ^ 3)) ≤
      Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(K / 16)) := by
    calc Real.exp (-((K / 2 - 1) / 16)) * (18 * (1 + 16 / (K / 2)) ^ 3) *
          (Real.exp (-((K / 2 - 1) / 16)) * (18 * 17 ^ 3))
        = (Real.exp (1 / 8) * Real.exp (-(K / 16))) * (18 * (1 + 16 / (K / 2)) ^ 3) *
            (18 * 17 ^ 3) := by rw [← hEE]; ring
      _ ≤ (Real.exp (1 / 8) * Real.exp (-(K / 16))) * 144 * (18 * 17 ^ 3) := by gcongr
      _ = Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(K / 16)) := by ring
  exact add_le_add hA hB

/-- `128 ≤ K` once `g^{.039} ≤ 1/128`. -/
theorem K128_of {g : ℝ} (hg0 : 0 < g) (hK : g ^ (39 / 1000 : ℝ) ≤ 1 / 128) :
    128 ≤ Scales.K g := by
  have h1 : Scales.K g * g ^ (39 / 1000 : ℝ) = 1 := by
    show g ^ (-(39 / 1000 : ℝ)) * g ^ (39 / 1000 : ℝ) = 1
    rw [← Real.rpow_add hg0]
    norm_num
  have h2 : 0 < g ^ (39 / 1000 : ℝ) := Real.rpow_pos_of_pos hg0 _
  by_contra hlt
  push Not at hlt
  have := mul_lt_mul_of_pos_right hlt h2
  linarith

/-- `K ≥ K_c(1 + log(1/d))` once `g^{.009} ≤ 1/(2|K_c| + 1)`. -/
theorem K_ge_of {g Kc : ℝ} (hg0 : 0 < g) (hd : Scales.d₀' g ≤ 1 / 10)
    (hKc : g ^ (9 / 1000 : ℝ) ≤ 1 / (2 * |Kc| + 1)) :
    Kc * (1 + Real.log (1 / Scales.d₀' g)) ≤ Scales.K g := by
  have hdpos : 0 < Scales.d₀' g := Scales.d₀'_pos hg0
  have hKpos : 0 < Scales.K g := Scales.K_pos hg0
  have hx : 1 / Scales.d₀' g = g ^ (9 / 1000 : ℝ) * Scales.K g := by
    show 1 / g ^ (30 / 1000 : ℝ) = g ^ (9 / 1000 : ℝ) * g ^ (-(39 / 1000 : ℝ))
    rw [← Real.rpow_add hg0, one_div, ← Real.rpow_neg hg0.le]
    norm_num
  set d := Scales.d₀' g with hd_def
  have hx1 : 1 ≤ 1 / d := by rw [le_div_iff₀ hdpos]; linarith
  have hl1 : 1 + Real.log (1 / d) ≤ 1 / d := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / d by positivity)
    linarith
  have hl0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg hx1
  have hA0 : 0 ≤ |Kc| := abs_nonneg Kc
  have hKc1 : (2 * |Kc| + 1) * g ^ (9 / 1000 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hKc (by positivity : (0 : ℝ) ≤ 2 * |Kc| + 1)
    rwa [mul_one_div_cancel (by positivity)] at h
  calc Kc * (1 + Real.log (1 / d)) ≤ |Kc| * (1 + Real.log (1 / d)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |Kc| * (1 / d) := mul_le_mul_of_nonneg_left hl1 hA0
    _ ≤ (2 * |Kc| + 1) * (1 / d) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = (2 * |Kc| + 1) * g ^ (9 / 1000 : ℝ) * Scales.K g := by rw [hx]; ring
    _ ≤ 1 * Scales.K g := mul_le_mul_of_nonneg_right hKc1 hKpos.le
    _ = Scales.K g := one_mul _

theorem exp_K_div_eq {g b : ℝ} :
    Real.exp (-(Scales.K g / b)) = Real.exp (-(1 / b * g ^ (-(39 / 1000 : ℝ)))) := by
  show Real.exp (-(g ^ (-(39 / 1000 : ℝ)) / b)) = _
  congr 1
  ring

/-- The term `Q`: `‖Q‖ ≤ d/C_s`. -/
theorem term_Q {g x A Cs : ℝ} (hg0 : 0 < g) (hCs : 0 < Cs) (hK : 128 ≤ Scales.K g) (hA : 0 ≤ A)
    (hx : x ≤ A * (Real.exp (-(Scales.K g / 2 / 32)) * (18 * (1 + 32 / (Scales.K g / 2)) ^ 3)))
    (hAQ : A * 144 * Cs * (g ^ (-(30 / 1000 : ℝ)) *
      Real.exp (-(1 / 64 * g ^ (-(39 / 1000 : ℝ))))) ≤ 1) :
    x ≤ Scales.d₀' g / Cs := by
  show x ≤ g ^ (30 / 1000 : ℝ) / Cs
  refine le_rpow_div_of_mul_le (A := A * 144)
    (E := Real.exp (-(1 / 64 * g ^ (-(39 / 1000 : ℝ))))) hg0 hCs ?_ hAQ
  rw [← exp_K_div_eq]
  calc x ≤ A * (Real.exp (-(Scales.K g / 2 / 32)) * (18 * (1 + 32 / (Scales.K g / 2)) ^ 3)) := hx
    _ ≤ A * (144 * Real.exp (-(Scales.K g / 64))) := mul_le_mul_of_nonneg_left (scal_Q hK) hA
    _ = A * 144 * Real.exp (-(Scales.K g / 64)) := by ring

/-- The term of (fastF): `2π‖F‖ ≤ d/(5C_s)`. -/
theorem term_F {g x CF M Cs : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hCF : 0 < CF) (hCs : 0 < Cs)
    (hM : CF + 1 ≤ M) (hx : x ≤ CF * g ^ (-CF) * g ^ M)
    (hAF : g ^ (97 / 100 : ℝ) ≤ 1 / (2 * Real.pi * CF * (5 * Cs))) :
    2 * Real.pi * x ≤ Scales.d₀' g / (5 * Cs) := by
  have h5 : (0 : ℝ) < 5 * Cs := by positivity
  have hgM : g ^ M ≤ g ^ (CF + 1) := Real.rpow_le_rpow_of_exponent_ge hg0 hg1 hM
  have hgg : g ^ (-CF) * g ^ (CF + 1) = g := by
    rw [← Real.rpow_add hg0, show -CF + (CF + 1) = 1 by ring, Real.rpow_one]
  have hF1 : x ≤ CF * g := by
    calc x ≤ CF * g ^ (-CF) * g ^ M := hx
      _ ≤ CF * g ^ (-CF) * g ^ (CF + 1) :=
        mul_le_mul_of_nonneg_left hgM (mul_nonneg hCF.le (Real.rpow_pos_of_pos hg0 _).le)
      _ = CF * g := by rw [mul_assoc, hgg]
  show 2 * Real.pi * x ≤ g ^ (30 / 1000 : ℝ) / (5 * Cs)
  refine le_rpow_div_of_mul_le (A := 2 * Real.pi * CF) (E := g) hg0 h5 ?_ ?_
  · calc 2 * Real.pi * x ≤ 2 * Real.pi * (CF * g) :=
          mul_le_mul_of_nonneg_left hF1 (by positivity)
      _ = 2 * Real.pi * CF * g := by ring
  · have e : g ^ (-(30 / 1000 : ℝ)) * g = g ^ (97 / 100 : ℝ) := by
      rw [show (97 / 100 : ℝ) = -(30 / 1000) + 1 by norm_num, Real.rpow_add hg0, Real.rpow_one]
    rw [e]
    calc 2 * Real.pi * CF * (5 * Cs) * g ^ (97 / 100 : ℝ)
        ≤ 2 * Real.pi * CF * (5 * Cs) * (1 / (2 * Real.pi * CF * (5 * Cs))) :=
          mul_le_mul_of_nonneg_left hAF (by positivity)
      _ = 1 := by field_simp

/-- The term of (cubes): `C_J e^{−c_J K}‖𝒰ᵀ𝒰‖ ≤ d/(5C_s)`. -/
theorem term_U {g x CJ cJ CU Cs : ℝ} (hg0 : 0 < g) (hCs : 0 < Cs) (hx : x ≤ CU * g ^ (-CU))
    (hAU : |CJ| * CU * (5 * Cs) *
      (g ^ (-CU - 30 / 1000) * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ))))) ≤ 1) :
    |CJ * Real.exp (-(cJ * Scales.K g))| * x ≤ Scales.d₀' g / (5 * Cs) := by
  have h5 : (0 : ℝ) < 5 * Cs := by positivity
  show |CJ * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ))))| * x ≤ g ^ (30 / 1000 : ℝ) / (5 * Cs)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine le_rpow_div_of_mul_le (A := |CJ| * CU * g ^ (-CU))
    (E := Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ))))) hg0 h5 ?_ ?_
  · calc |CJ| * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ)))) * x
        ≤ |CJ| * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ)))) * (CU * g ^ (-CU)) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = |CJ| * CU * g ^ (-CU) * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ)))) := by ring
  · have e : g ^ (-CU - 30 / 1000) = g ^ (-CU) * g ^ (-(30 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hg0, sub_eq_add_neg]
    calc |CJ| * CU * g ^ (-CU) * (5 * Cs) *
          (g ^ (-(30 / 1000 : ℝ)) * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ)))))
        = |CJ| * CU * (5 * Cs) *
            (g ^ (-CU - 30 / 1000) * Real.exp (-(cJ * g ^ (-(39 / 1000 : ℝ))))) := by
          rw [e]; ring
      _ ≤ 1 := hAU

/-- The term `NᵀN`: `C_J‖NᵀN‖ ≤ d/(5C_s)`. -/
theorem term_N {g x A CJ Cs : ℝ} (hg0 : 0 < g) (hCs : 0 < Cs) (hK : 128 ≤ Scales.K g)
    (hA : 0 ≤ A)
    (hx : x ≤ A * (Real.exp (-(Scales.K g / 2 / 64)) * (18 * (1 + 64 / (Scales.K g / 2)) ^ 3)) ^ 2)
    (hAN : |CJ| * (A * 144 ^ 2) * (5 * Cs) * (g ^ (-(30 / 1000 : ℝ)) *
      Real.exp (-(1 / 64 * g ^ (-(39 / 1000 : ℝ))))) ≤ 1) :
    |CJ| * x ≤ Scales.d₀' g / (5 * Cs) := by
  have h5 : (0 : ℝ) < 5 * Cs := by positivity
  show |CJ| * x ≤ g ^ (30 / 1000 : ℝ) / (5 * Cs)
  refine le_rpow_div_of_mul_le (A := |CJ| * (A * 144 ^ 2))
    (E := Real.exp (-(1 / 64 * g ^ (-(39 / 1000 : ℝ))))) hg0 h5 ?_ hAN
  rw [← exp_K_div_eq]
  calc |CJ| * x ≤ |CJ| * (A * (144 ^ 2 * Real.exp (-(Scales.K g / 64)))) :=
        mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left (scal_N hK) hA))
          (abs_nonneg _)
    _ = |CJ| * (A * 144 ^ 2) * Real.exp (-(Scales.K g / 64)) := by ring

/-- The term `PᵀP`: `(C_J/d)‖PᵀP‖ ≤ d/(5C_s)`. -/
theorem term_P {g x A CJ Cs : ℝ} (hg0 : 0 < g) (hCs : 0 < Cs) (hK : 128 ≤ Scales.K g)
    (hA : 0 ≤ A)
    (hx : x ≤ A * (Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3) *
        (1 + Real.exp (-(Scales.K g / 2 / 32)) * (18 * (1 + 32 / (Scales.K g / 2)) ^ 3)) +
      Real.exp (-((Scales.K g / 2 - 1) / 16)) * (18 * (1 + 16 / (Scales.K g / 2)) ^ 3) *
        (Real.exp (-((Scales.K g / 2 - 1) / 16)) * (18 * 17 ^ 3))))
    (hAP1 : |CJ| * (A * (768 * 145)) * (10 * Cs) *
      (g ^ (-(60 / 1000 : ℝ)) * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))) ≤ 1)
    (hAP2 : |CJ| * (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3))) * (10 * Cs) *
      (g ^ (-(60 / 1000 : ℝ)) * Real.exp (-(1 / 16 * g ^ (-(39 / 1000 : ℝ))))) ≤ 1) :
    |CJ / Scales.d₀' g| * x ≤ Scales.d₀' g / (5 * Cs) := by
  have h10 : (0 : ℝ) < 10 * Cs := by positivity
  have hdpos : 0 < Scales.d₀' g := Scales.d₀'_pos hg0
  have hde : Scales.d₀' g = g ^ (30 / 1000 : ℝ) := rfl
  have hEg : Real.exp (-(1 / (2 * g))) = Real.exp (-(1 / 2 * g ^ (-(1 : ℝ)))) := by
    rw [Real.rpow_neg_one]
    congr 1
    field_simp
  have hP' : x ≤ A * (768 * 145 * Real.exp (-(1 / (2 * g))) +
      Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(Scales.K g / 16))) :=
    hx.trans (mul_le_mul_of_nonneg_left (scal_P hK) hA)
  have hdi : |CJ / Scales.d₀' g| = |CJ| * g ^ (-(30 / 1000 : ℝ)) := by
    rw [abs_div, abs_of_pos hdpos, hde, Real.rpow_neg hg0.le, div_eq_mul_inv]
  have e6 : g ^ (-(30 / 1000 : ℝ)) * g ^ (-(30 / 1000 : ℝ)) = g ^ (-(60 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hg0]
    norm_num
  have hA1 : |CJ| * g ^ (-(30 / 1000 : ℝ)) * (A * (768 * 145 * Real.exp (-(1 / (2 * g))))) ≤
      g ^ (30 / 1000 : ℝ) / (10 * Cs) := by
    refine le_rpow_div_of_mul_le (A := |CJ| * (A * (768 * 145)) * g ^ (-(30 / 1000 : ℝ)))
      (E := Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))) hg0 h10 ?_ ?_
    · rw [← hEg]
      exact le_of_eq (by ring)
    · calc |CJ| * (A * (768 * 145)) * g ^ (-(30 / 1000 : ℝ)) * (10 * Cs) *
            (g ^ (-(30 / 1000 : ℝ)) * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ)))))
          = |CJ| * (A * (768 * 145)) * (10 * Cs) *
              ((g ^ (-(30 / 1000 : ℝ)) * g ^ (-(30 / 1000 : ℝ))) *
                Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))) := by ring
        _ = |CJ| * (A * (768 * 145)) * (10 * Cs) *
              (g ^ (-(60 / 1000 : ℝ)) * Real.exp (-(1 / 2 * g ^ (-(1 : ℝ))))) := by rw [e6]
        _ ≤ 1 := hAP1
  have hB1 : |CJ| * g ^ (-(30 / 1000 : ℝ)) *
      (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(Scales.K g / 16)))) ≤
      g ^ (30 / 1000 : ℝ) / (10 * Cs) := by
    refine le_rpow_div_of_mul_le
      (A := |CJ| * (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3))) * g ^ (-(30 / 1000 : ℝ)))
      (E := Real.exp (-(1 / 16 * g ^ (-(39 / 1000 : ℝ))))) hg0 h10 ?_ ?_
    · rw [← exp_K_div_eq]
      exact le_of_eq (by ring)
    · calc |CJ| * (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3))) * g ^ (-(30 / 1000 : ℝ)) *
            (10 * Cs) * (g ^ (-(30 / 1000 : ℝ)) * Real.exp (-(1 / 16 * g ^ (-(39 / 1000 : ℝ)))))
          = |CJ| * (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3))) * (10 * Cs) *
              ((g ^ (-(30 / 1000 : ℝ)) * g ^ (-(30 / 1000 : ℝ))) *
                Real.exp (-(1 / 16 * g ^ (-(39 / 1000 : ℝ))))) := by ring
        _ = |CJ| * (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3))) * (10 * Cs) *
              (g ^ (-(60 / 1000 : ℝ)) * Real.exp (-(1 / 16 * g ^ (-(39 / 1000 : ℝ))))) := by
            rw [e6]
        _ ≤ 1 := hAP2
  have hc0 : 0 ≤ |CJ| * g ^ (-(30 / 1000 : ℝ)) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hg0 _).le
  rw [hdi]
  calc |CJ| * g ^ (-(30 / 1000 : ℝ)) * x
      ≤ |CJ| * g ^ (-(30 / 1000 : ℝ)) * (A * (768 * 145 * Real.exp (-(1 / (2 * g))) +
          Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(Scales.K g / 16)))) :=
        mul_le_mul_of_nonneg_left hP' hc0
    _ = |CJ| * g ^ (-(30 / 1000 : ℝ)) * (A * (768 * 145 * Real.exp (-(1 / (2 * g))))) +
        |CJ| * g ^ (-(30 / 1000 : ℝ)) *
          (A * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3) * Real.exp (-(Scales.K g / 16)))) := by
        ring
    _ ≤ g ^ (30 / 1000 : ℝ) / (10 * Cs) + g ^ (30 / 1000 : ℝ) / (10 * Cs) := add_le_add hA1 hB1
    _ = Scales.d₀' g / (5 * Cs) := by rw [hde]; ring

/-- The term of the inner weights: `C_I max_i I_i ≤ d/(5C_s)`. -/
theorem term_I {g x CI BI c' Cs : ℝ} (hg0 : 0 < g) (hCs : 0 < Cs)
    (hx : x ≤ Real.exp (-(c' * Scales.J g)) * (g ^ (-(2 : ℝ)) * BI))
    (hAI : |CI| * BI * (5 * Cs) *
      (g ^ (-2 - 30 / 1000 : ℝ) * Real.exp (-(c' * g ^ (-(50 / 1000 : ℝ))))) ≤ 1) :
    |CI| * x ≤ Scales.d₀' g / (5 * Cs) := by
  have h5 : (0 : ℝ) < 5 * Cs := by positivity
  show |CI| * x ≤ g ^ (30 / 1000 : ℝ) / (5 * Cs)
  refine le_rpow_div_of_mul_le (A := |CI| * BI * g ^ (-(2 : ℝ)))
    (E := Real.exp (-(c' * g ^ (-(50 / 1000 : ℝ))))) hg0 h5 ?_ ?_
  · calc |CI| * x ≤ |CI| * (Real.exp (-(c' * Scales.J g)) * (g ^ (-(2 : ℝ)) * BI)) :=
          mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = |CI| * BI * g ^ (-(2 : ℝ)) * Real.exp (-(c' * g ^ (-(50 / 1000 : ℝ)))) := by
          rw [show Scales.J g = g ^ (-(50 / 1000 : ℝ)) from rfl]
          ring
  · have e : g ^ (-2 - 30 / 1000 : ℝ) = g ^ (-(2 : ℝ)) * g ^ (-(30 / 1000 : ℝ)) := by
      rw [← Real.rpow_add hg0, sub_eq_add_neg]
    calc |CI| * BI * g ^ (-(2 : ℝ)) * (5 * Cs) *
          (g ^ (-(30 / 1000 : ℝ)) * Real.exp (-(c' * g ^ (-(50 / 1000 : ℝ)))))
        = |CI| * BI * (5 * Cs) *
            (g ^ (-2 - 30 / 1000 : ℝ) * Real.exp (-(c' * g ^ (-(50 / 1000 : ℝ))))) := by
          rw [e]; ring
      _ ≤ 1 := hAI

/-- The triangle inequality for `J₀`. -/
theorem specNorm_J₀m_le {ι : Type*} [Fintype ι] (S : BandSites ι) (lam : ℝ) (κc : BandConsts) (z : ℂ) :
    specNorm (S.J₀m lam κc z) ≤
      2 * Real.pi * specNorm (S.Fm lam κc z) +
      |κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g))| * specNorm (S.UtU κc z) +
      |κc.CJ| * specNorm (S.NtN κc z) +
      |κc.CJ / Scales.d₀' S.g| * specNorm (S.PtP κc z) +
      |κc.CI| * specNorm (diagonal fun k => (S.innerW (S.site k) : ℂ)) := by
  unfold BandSites.J₀m
  refine (specNorm_add_le _ _).trans (add_le_add ((specNorm_add_le _ _).trans
    (add_le_add ((specNorm_add_le _ _).trans (add_le_add ((specNorm_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
  · refine (specNorm_smul_le _ _).trans (le_of_eq ?_)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  all_goals
    refine (specNorm_smul_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]

end BandSmall

namespace BandSites

/-- Weakening `R'` and the tail bound. -/
theorem SmallHyp.mono {ι : Type*} {S : BandSites ι} {κc : BandConsts} {d R R'₁ R'₂ Tt₁ Tt₂ : ℝ}
    (h : S.SmallHyp κc d R R'₁ Tt₁) (hR' : R'₂ ≤ R'₁) (hTt : Tt₁ ≤ Tt₂) :
    S.SmallHyp κc d R R'₂ Tt₂ := by
  obtain ⟨cp, tl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.split
  exact ⟨h.vec, h.W_nonneg, h.W_meas, h.disk, h.conc, h.sep, cp, tl, h1, h2, h3, h4, h5,
    fun y => (h6 y).trans hTt, fun j hj y hy k => hR'.trans (h7 j hj y hy k), h8⟩

/-- **Smallness of the band data, at the level of the sites** (lines 1576–1600, 1794): for any
thresholds `g₀, K_c, C_s` and `M ≥ C_F + 1`, for `g` small, the sites of a band with coupling `g`
satisfying `SmallHyp` with `R = K/2`, `R' = K/2 − 1` and the tail bound
`e^{−1/(2g)}·96(1 + 2/(10⁴K))³`, the bounds of (fastF) and (cubes) and `|I_i| ≤ e^{−c'J}g^{−2}B`
have band data with `λ = g^M` satisfying `Small g₀ K_c C_s`. -/
theorem small_of_bounds (κc : BandConsts) (hCξ : 0 < κc.Cξ) (hcJ : 0 < κc.cJ)
    {CF CU BI c' M g₀ Kc Cs : ℝ} (hCF : 0 < CF) (hBI : 0 ≤ BI) (hc' : 0 < c')
    (hM : CF + 1 ≤ M) (hg₀ : 0 < g₀) (hCs : 0 < Cs) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (S : BandSites ι), S.g = g → S.ext.g = g →
      S.ext.K = Scales.K g →
      S.SmallHyp κc (Scales.d₀' g) (Scales.K g / 2) (Scales.K g / 2 - 1)
        (Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3)) →
      (∀ z ∈ bandRect (Scales.d₀' g), specNorm (S.Fm (g ^ M) κc z) ≤ CF * g ^ (-CF) * g ^ M) →
      (∀ z ∈ bandRect (Scales.d₀' g), specNorm (S.UtU κc z) ≤ CU * g ^ (-CU)) →
      (∀ k : Fin S.nAct, |S.innerW (S.site k)| ≤
        Real.exp (-(c' * Scales.J g)) * (g ^ (-(2 : ℝ)) * BI)) →
      (S.bandData (g ^ M) κc).Small g₀ Kc Cs := by
  obtain ⟨CQ, hCQ, hQ⟩ := BandSmall.exists_specNorm_Qm_le
  obtain ⟨CN, hCN, hN⟩ := BandSmall.exists_specNorm_NtN_le
  obtain ⟨CP, hCP, hP⟩ := BandSmall.exists_specNorm_PtP_le
  have hd10 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (30 / 1000 : ℝ) ≤ 1 / 10 :=
    eventually_rpow_le (by norm_num) (by norm_num)
  have hK128 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (39 / 1000 : ℝ) ≤ 1 / 128 :=
    eventually_rpow_le (by norm_num) (by norm_num)
  have hKc : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (9 / 1000 : ℝ) ≤ 1 / (2 * |Kc| + 1) :=
    eventually_rpow_le (by norm_num) (by positivity)
  have hAF : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (97 / 100 : ℝ) ≤ 1 / (2 * Real.pi * CF * (5 * Cs)) :=
    eventually_rpow_le (by norm_num) (by positivity)
  have hAQ := eventually_mul_rpow_exp_le (CQ * κc.Cξ ^ 2 * 144 * Cs) (-(30 / 1000))
    (a := 39 / 1000) (b := 1 / 64) (ε := 1) (by norm_num) (by norm_num) one_pos
  have hAU := eventually_mul_rpow_exp_le (|κc.CJ| * CU * (5 * Cs)) (-CU - 30 / 1000)
    (a := 39 / 1000) (b := κc.cJ) (ε := 1) (by norm_num) hcJ one_pos
  have hAN := eventually_mul_rpow_exp_le (|κc.CJ| * (CN * κc.Cξ ^ 2 * 144 ^ 2) * (5 * Cs))
    (-(30 / 1000)) (a := 39 / 1000) (b := 1 / 64) (ε := 1) (by norm_num) (by norm_num) one_pos
  have hAP1 := eventually_mul_rpow_exp_le
    (|κc.CJ| * (CP * κc.Cξ ^ 2 * (768 * 145)) * (10 * Cs)) (-(60 / 1000))
    (a := 1) (b := 1 / 2) (ε := 1) one_pos (by norm_num) one_pos
  have hAP2 := eventually_mul_rpow_exp_le
    (|κc.CJ| * (CP * κc.Cξ ^ 2 * (Real.exp (1 / 8) * 144 * (18 * 17 ^ 3))) * (10 * Cs))
    (-(60 / 1000)) (a := 39 / 1000) (b := 1 / 16) (ε := 1) (by norm_num) (by norm_num) one_pos
  have hAI := eventually_mul_rpow_exp_le (|κc.CI| * BI * (5 * Cs))
    (-2 - 30 / 1000) (a := 50 / 1000) (b := c') (ε := 1) (by norm_num) hc' one_pos
  filter_upwards [hd10, hK128, hKc, hAF, hAQ, hAU, hAN, hAP1, hAP2, hAI,
    Ioo_mem_nhdsGT (lt_min hg₀ one_pos)] with g hd hK hKcg hAFg hAQg hAUg hANg hAP1g hAP2g hAIg hg
  obtain ⟨hg0, hgm⟩ := hg
  have hg1 : g ≤ 1 := (hgm.trans_le (min_le_right _ _)).le
  have hgg₀ : g ≤ g₀ := (hgm.trans_le (min_le_left _ _)).le
  intro ι _ S hSg hSeg hSeK hSH hFS hUS hIS
  have hd' : Scales.d₀' g ≤ 1 / 10 := hd
  have hKK := BandSmall.K128_of hg0 hK
  have hR2 : 2 ≤ Scales.K g / 2 := by linarith
  have hR'1 : 1 ≤ Scales.K g / 2 - 1 := by linarith
  have hKpos : 0 < Scales.K g := Scales.K_pos hg0
  have hTt0 : 0 ≤ Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3) := by
    positivity
  have hdd : (S.bandData (g ^ M) κc).d = Scales.d₀' g := by
    show Scales.d₀' S.g = Scales.d₀' g
    rw [hSg]
  refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show S.ext.g ≤ g₀
    rw [hSeg]
    exact hgg₀
  · show Kc * (1 + Real.log (1 / Scales.d₀' S.g)) ≤ S.ext.K
    rw [hSg, hSeK]
    exact BandSmall.K_ge_of hg0 hd' hKcg
  · rw [hdd] at hz ⊢
    show specNorm (S.Qm κc z) ≤ Scales.d₀' g / Cs
    exact BandSmall.term_Q hg0 hCs hKK (by positivity)
      (hQ ι S κc _ _ _ _ hSH hCξ.le hd' hR2 z hz) hAQg
  · rw [hdd] at hz ⊢
    show specNorm (S.J₀m (g ^ M) κc z) ≤ Scales.d₀' g / Cs
    have hJ := BandSmall.specNorm_J₀m_le S (g ^ M) κc z
    rw [hSg] at hJ
    have hT1 := BandSmall.term_F hg0 hg1 hCF hCs hM (hFS z hz) hAFg
    have hT2 := BandSmall.term_U (CJ := κc.CJ) (cJ := κc.cJ) hg0 hCs (hUS z hz) hAUg
    have hT3 := BandSmall.term_N (CJ := κc.CJ) hg0 hCs hKK (by positivity)
      (hN ι S κc _ _ _ _ hSH hCξ.le hd' hR2 z hz) hANg
    have hT4 := BandSmall.term_P (CJ := κc.CJ) hg0 hCs hKK (by positivity)
      (hP ι S κc _ _ _ _ hSH hCξ.le hd' hR2 hR'1 hTt0 z hz) hAP1g hAP2g
    have hdiag : specNorm (diagonal fun k => (S.innerW (S.site k) : ℂ)) ≤
        Real.exp (-(c' * Scales.J g)) * (g ^ (-(2 : ℝ)) * BI) := by
      refine specNorm_diagonal_le (by positivity) fun k => ?_
      show ‖((S.innerW (S.site k) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hIS k
    have hT5 := BandSmall.term_I (CI := κc.CI) hg0 hCs hdiag hAIg
    calc _ ≤ _ := hJ
      _ ≤ Scales.d₀' g / (5 * Cs) + Scales.d₀' g / (5 * Cs) + Scales.d₀' g / (5 * Cs) +
          Scales.d₀' g / (5 * Cs) + Scales.d₀' g / (5 * Cs) :=
        add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5
      _ = Scales.d₀' g / Cs := by ring

end BandSites

end LTSmallExp.Comparison
