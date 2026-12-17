import LTSmallExp.Trace.Bessel
import LTFixedRank.Bessel.Bounds
import LTSmallExp.Trace.ConnectionFormula

/-!
# The continuation of `K₀`, `K₁` in the logarithmic variable

Paper, lines 486–495 (the slit-plane continuation of `K₀`, `K₁` and their values on the cut);
blueprint `docs/blueprint/trace.md`, §2 and §3.1–3.5.

With `Φ_g(w) = π⁻¹ ∫_0^π g(θ) e^{w cos θ} dθ` (`w ∈ ℂ`, entire) put `I₀ = Φ_1`, `I₁ = Φ_cos`,
`R = Φ_{log ∘ sin}` and `R₁ = Φ_{cos · log ∘ sin} = R'`. On `(0, ∞)`
`K₀(t) = -log t · I₀(t) - 2R(t) + a I₀(t)` with the real constant
`a = (K₀(1) + 2R(1))/I₀(1)` (connection formula, from the ODE `t y'' + y' - t y = 0` and the
Wronskian), and `t (K₀ I₁ + K₁ I₀)(t) = 1`. In the variable `ζ = log t` the functions
`F(ζ) = -ζ I₀(e^ζ) - 2R(e^ζ) + a I₀(e^ζ)` and
`F₁(ζ) = ζ I₁(e^ζ) + e^{-ζ} I₀(e^ζ) + 2R₁(e^ζ) - a I₁(e^ζ)` are entire, `F(ρ) = K₀(e^ρ)`,
`F₁(ρ) = K₁(e^ρ)`, `F' = -e^ζ F₁`, and the shifts by `iπ` give the values on the cut:
`F(ρ + iπ) = K₀(e^ρ) - iπ I₀(e^ρ)`, `F₁(ρ + iπ) = -K₁(e^ρ) - iπ I₁(e^ρ)`.
-/

open Complex MeasureTheory

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0 besselK1)

/-- `I₀(w) = π⁻¹ ∫_0^π e^{w cos θ} dθ` for complex `w`. -/
def besselI0C (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, cexp (w * Real.cos θ)

/-- `I₁(w) = π⁻¹ ∫_0^π cos θ e^{w cos θ} dθ` for complex `w`. -/
def besselI1C (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ : ℂ) * cexp (w * Real.cos θ)

/-- `R(w) = π⁻¹ ∫_0^π log(sin θ) e^{w cos θ} dθ`. -/
def besselRC (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Real.log (Real.sin θ) : ℂ) * cexp (w * Real.cos θ)

/-- `R₁(w) = R'(w) = π⁻¹ ∫_0^π cos θ log(sin θ) e^{w cos θ} dθ`. -/
def besselR1C (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ * Real.log (Real.sin θ) : ℂ) * cexp (w * Real.cos θ)

/-- The constant `a = (K₀(1) + 2R(1))/I₀(1)` of the connection formula. -/
def besselConst : ℝ :=
  (besselK0 1 + 2 * (besselRC 1).re) / besselI0 1

/-- `F(ζ) = -ζ I₀(e^ζ) - 2R(e^ζ) + a I₀(e^ζ)`, the entire continuation of `ρ ↦ K₀(e^ρ)`. -/
def besselF (ζ : ℂ) : ℂ :=
  -ζ * besselI0C (cexp ζ) - 2 * besselRC (cexp ζ) + besselConst * besselI0C (cexp ζ)

/-- `F₁(ζ) = ζ I₁(e^ζ) + e^{-ζ} I₀(e^ζ) + 2R₁(e^ζ) - a I₁(e^ζ)`, the entire continuation of
`ρ ↦ K₁(e^ρ)`. -/
def besselF1 (ζ : ℂ) : ℂ :=
  ζ * besselI1C (cexp ζ) + cexp (-ζ) * besselI0C (cexp ζ) + 2 * besselR1C (cexp ζ) -
    besselConst * besselI1C (cexp ζ)

/-! ### The four functions as parametric integrals `Φ_g` -/

theorem besselI0C_eq_phi : besselI0C = Conn.phi fun _ => 1 := by
  funext w
  simp only [besselI0C, Conn.phi, one_mul]

theorem besselI1C_eq_phi : besselI1C = Conn.phi Conn.gI1 := rfl

theorem besselRC_eq_phi : besselRC = Conn.phi Conn.gR := rfl

theorem besselR1C_eq_phi : besselR1C = Conn.phi Conn.gR1 := rfl

/-! ### Complex `I₀`, `I₁` -/

theorem besselI0C_ofReal (x : ℝ) : besselI0C x = besselI0 x := by
  rw [besselI0C_eq_phi, Conn.phi_one_ofReal]

theorem besselI1C_ofReal (x : ℝ) : besselI1C x = besselI1 x :=
  Conn.phi_gI1_ofReal x

theorem hasDerivAt_besselI0C (w : ℂ) : HasDerivAt besselI0C (besselI1C w) w := by
  rw [besselI0C_eq_phi]
  exact Conn.hasDerivAt_phi_one w

theorem differentiable_besselI0C : Differentiable ℂ besselI0C := by
  rw [besselI0C_eq_phi]
  exact Conn.differentiable_phi Conn.intervalIntegrable_one

theorem differentiable_besselI1C : Differentiable ℂ besselI1C :=
  Conn.differentiable_phi Conn.intervalIntegrable_gI1

theorem besselI0C_neg (w : ℂ) : besselI0C (-w) = besselI0C w := by
  rw [besselI0C_eq_phi, Conn.phi_neg]

theorem besselI1C_neg (w : ℂ) : besselI1C (-w) = -besselI1C w := by
  have e : (fun θ => Conn.gI1 (Real.pi - θ)) = fun θ => -Conn.gI1 θ := by
    funext θ
    simp only [Conn.gI1, Real.cos_pi_sub, Complex.ofReal_neg]
  rw [besselI1C_eq_phi, Conn.phi_neg, e, Conn.phi_neg_left]

theorem besselI0C_conj (w : ℂ) : besselI0C ((starRingEnd ℂ) w) = (starRingEnd ℂ) (besselI0C w) := by
  rw [besselI0C_eq_phi]
  exact Conn.phi_conj (fun _ => map_one _) w

theorem besselI1C_conj (w : ℂ) : besselI1C ((starRingEnd ℂ) w) = (starRingEnd ℂ) (besselI1C w) :=
  Conn.phi_conj (fun _ => Complex.conj_ofReal _) w

/-- Strip bound (blueprint 2.4): `Re e^{w cos θ} ≥ cos(1) e^{Re w cos θ}` for `|Im w| ≤ 1`. -/
theorem cos_one_mul_besselI0_le_norm {w : ℂ} (him : |w.im| ≤ 1) :
    Real.cos 1 * besselI0 w.re ≤ ‖besselI0C w‖ := by
  rw [besselI0C_eq_phi]
  exact (Conn.cos_one_mul_besselI0_le_re_phi_one him).trans (Complex.re_le_norm _)

/-- Blueprint 2.4: `|I₀(w) - I₁(w)| ≤ I₀(Re w) - I₁(Re w)`. -/
theorem norm_besselI0C_sub_besselI1C_le (w : ℂ) :
    ‖besselI0C w - besselI1C w‖ ≤ besselI0 w.re - besselI1 w.re := by
  rw [besselI0C_eq_phi, besselI1C_eq_phi]
  exact Conn.norm_phi_one_sub_phi_gI1_le w

/-! ### Complex `R`, `R₁` -/

theorem hasDerivAt_besselRC (w : ℂ) : HasDerivAt besselRC (besselR1C w) w :=
  Conn.hasDerivAt_phi_gR w

theorem differentiable_besselRC : Differentiable ℂ besselRC :=
  Conn.differentiable_phi Conn.intervalIntegrable_gR

theorem differentiable_besselR1C : Differentiable ℂ besselR1C :=
  Conn.differentiable_phi Conn.intervalIntegrable_gR1

theorem besselRC_neg (w : ℂ) : besselRC (-w) = besselRC w := by
  have e : (fun θ => Conn.gR (Real.pi - θ)) = Conn.gR := by
    funext θ
    simp only [Conn.gR, Real.sin_pi_sub]
  rw [besselRC_eq_phi, Conn.phi_neg, e]

theorem besselR1C_neg (w : ℂ) : besselR1C (-w) = -besselR1C w := by
  have e : (fun θ => Conn.gR1 (Real.pi - θ)) = fun θ => -Conn.gR1 θ := by
    funext θ
    simp only [Conn.gR1, Real.sin_pi_sub, Real.cos_pi_sub, Complex.ofReal_neg, neg_mul]
  rw [besselR1C_eq_phi, Conn.phi_neg, e, Conn.phi_neg_left]

theorem besselRC_conj (w : ℂ) : besselRC ((starRingEnd ℂ) w) = (starRingEnd ℂ) (besselRC w) :=
  Conn.phi_conj (fun _ => Complex.conj_ofReal _) w

theorem besselR1C_conj (w : ℂ) :
    besselR1C ((starRingEnd ℂ) w) = (starRingEnd ℂ) (besselR1C w) :=
  Conn.phi_conj (fun _ => by simp only [map_mul, Complex.conj_ofReal]) w

theorem besselConst_eq : besselConst = Conn.connConst := by
  rw [besselConst, Conn.connConst, Conn.realR, besselRC_eq_phi, Complex.ofReal_one]

/-! ### The connection formula and the Wronskian -/

/-- The Wronskian `t (K₀ I₁ + K₁ I₀)(t) = 1` (blueprint 3.4; paper, line 495). -/
theorem mul_besselK0_besselI1_add {t : ℝ} (ht : 0 < t) :
    t * (besselK0 t * besselI1 t + besselK1 t * besselI0 t) = 1 :=
  Conn.mul_besselK0_besselI1_add' ht

/-! ### The entire functions `F`, `F₁` -/

theorem hasDerivAt_besselF (ζ : ℂ) : HasDerivAt besselF (-(cexp ζ * besselF1 ζ)) ζ := by
  have he := Complex.hasDerivAt_exp ζ
  have h0 := (hasDerivAt_besselI0C (cexp ζ)).comp ζ he
  have hR := (hasDerivAt_besselRC (cexp ζ)).comp ζ he
  have h := (((hasDerivAt_id' ζ).neg.mul h0).sub (hR.const_mul 2)).add
    (h0.const_mul (besselConst : ℂ))
  convert h using 1
  · funext y
    simp only [besselF, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
      Function.comp_apply]
  · have hne := Complex.exp_ne_zero ζ
    simp only [besselF1, Complex.exp_neg, Function.comp_apply, Pi.neg_apply]
    field_simp
    ring

theorem differentiable_besselF : Differentiable ℂ besselF :=
  fun ζ => (hasDerivAt_besselF ζ).differentiableAt

theorem differentiable_besselF1 : Differentiable ℂ besselF1 := by
  have h1 : Differentiable ℂ fun ζ => besselI1C (cexp ζ) :=
    differentiable_besselI1C.comp Complex.differentiable_exp
  have h0 : Differentiable ℂ fun ζ => besselI0C (cexp ζ) :=
    differentiable_besselI0C.comp Complex.differentiable_exp
  have hR1 : Differentiable ℂ fun ζ => besselR1C (cexp ζ) :=
    differentiable_besselR1C.comp Complex.differentiable_exp
  have hen : Differentiable ℂ fun ζ : ℂ => cexp (-ζ) :=
    Complex.differentiable_exp.comp differentiable_neg
  exact (((differentiable_id.mul h1).add (hen.mul h0)).add (hR1.const_mul 2)).sub
    (h1.const_mul _)

/-- The connection formula (blueprint 3.3'): `F(ρ) = K₀(e^ρ)`. -/
theorem besselF_ofReal (ρ : ℝ) : besselF ρ = besselK0 (Real.exp ρ) := by
  rw [Conn.besselK0_eq (Real.exp_pos ρ), Real.log_exp, besselF, ← Complex.ofReal_exp,
    besselI0C_ofReal, besselRC_eq_phi, Conn.phi_gR_ofReal, besselConst_eq]
  push_cast
  ring

/-- `F₁(ρ) = K₁(e^ρ)`. -/
theorem besselF1_ofReal (ρ : ℝ) : besselF1 ρ = besselK1 (Real.exp ρ) := by
  have hexp : cexp (-(ρ : ℂ)) = ((Real.exp ρ)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg]
  rw [Conn.besselK1_eq (Real.exp_pos ρ), Real.log_exp, besselF1, hexp, ← Complex.ofReal_exp,
    besselI0C_ofReal, besselI1C_ofReal, besselR1C_eq_phi, Conn.phi_gR1_ofReal, besselConst_eq]
  push_cast
  ring

theorem besselF_conj (ζ : ℂ) : besselF ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (besselF ζ) := by
  simp only [besselF, Complex.exp_conj, besselI0C_conj, besselRC_conj, map_add, map_sub,
    map_mul, map_neg, Complex.conj_ofReal, map_ofNat]

theorem besselF1_conj (ζ : ℂ) : besselF1 ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (besselF1 ζ) := by
  have h : cexp (-(starRingEnd ℂ) ζ) = (starRingEnd ℂ) (cexp (-ζ)) := by
    rw [← map_neg, Complex.exp_conj]
  simp only [besselF1, h, Complex.exp_conj, besselI0C_conj, besselI1C_conj, besselR1C_conj,
    map_add, map_sub, map_mul, Complex.conj_ofReal, map_ofNat]

private theorem cexp_add_pi_mul_I (ζ : ℂ) : cexp (ζ + Real.pi * I) = -cexp ζ := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Shift by `iπ` (blueprint 3.5). -/
theorem besselF_add_pi_mul_I (ζ : ℂ) :
    besselF (ζ + Real.pi * I) = besselF ζ - Real.pi * I * besselI0C (cexp ζ) := by
  simp only [besselF, cexp_add_pi_mul_I, besselI0C_neg, besselRC_neg]
  ring

/-- Shift by `iπ` (blueprint 3.5). -/
theorem besselF1_add_pi_mul_I (ζ : ℂ) :
    besselF1 (ζ + Real.pi * I) = -besselF1 ζ - Real.pi * I * besselI1C (cexp ζ) := by
  have h : cexp (-(ζ + Real.pi * I)) = -cexp (-ζ) := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg (Real.pi * I), Complex.exp_pi_mul_I]
    ring
  simp only [besselF1, cexp_add_pi_mul_I, h, besselI0C_neg, besselI1C_neg, besselR1C_neg]
  ring

/-- Values on the cut (paper, line 494): `F(ρ + iπ) = K₀(e^ρ) - iπ I₀(e^ρ)`. -/
theorem besselF_ofReal_add_pi_mul_I (ρ : ℝ) :
    besselF (ρ + Real.pi * I) = besselK0 (Real.exp ρ) - Real.pi * I * besselI0 (Real.exp ρ) := by
  rw [besselF_add_pi_mul_I, besselF_ofReal, ← Complex.ofReal_exp, besselI0C_ofReal]

/-- Values on the cut (paper, line 494): `F₁(ρ + iπ) = -K₁(e^ρ) - iπ I₁(e^ρ)`. -/
theorem besselF1_ofReal_add_pi_mul_I (ρ : ℝ) :
    besselF1 (ρ + Real.pi * I) =
      -besselK1 (Real.exp ρ) - Real.pi * I * besselI1 (Real.exp ρ) := by
  rw [besselF1_add_pi_mul_I, besselF1_ofReal, ← Complex.ofReal_exp, besselI1C_ofReal]

/-! ### Small arguments and the left edge -/

theorem besselI0C_zero : besselI0C 0 = 1 := by
  have h := besselI0C_ofReal 0
  rwa [Complex.ofReal_zero, Conn.besselI0_zero', Complex.ofReal_one] at h

theorem besselI1C_zero : besselI1C 0 = 0 := by
  have h := besselI1C_ofReal 0
  rwa [Complex.ofReal_zero, Conn.besselI1_zero', Complex.ofReal_zero] at h

theorem besselR1C_zero : besselR1C 0 = 0 := by
  have h := besselR1C_neg 0
  rw [neg_zero] at h
  linear_combination h / 2

/-- Blueprint 2.5: for `|w| ≤ 1`, each of `|I₀(w) - 1|`, `|I₁(w)|`, `|R(w) - R(0)|`, `|R₁(w)|`
is at most `2C|w|`. -/
theorem exists_norm_besselC_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
    ‖besselI0C w - 1‖ ≤ 2 * ‖w‖ * C ∧ ‖besselI1C w‖ ≤ 2 * ‖w‖ * C ∧
      ‖besselRC w - besselRC 0‖ ≤ 2 * ‖w‖ * C ∧ ‖besselR1C w‖ ≤ 2 * ‖w‖ * C := by
  obtain ⟨C₀, hC₀, h₀⟩ := Conn.exists_norm_phi_sub_phi_zero_le Conn.intervalIntegrable_one
  obtain ⟨C₁, hC₁, h₁⟩ := Conn.exists_norm_phi_sub_phi_zero_le Conn.intervalIntegrable_gI1
  obtain ⟨C₂, hC₂, h₂⟩ := Conn.exists_norm_phi_sub_phi_zero_le Conn.intervalIntegrable_gR
  obtain ⟨C₃, hC₃, h₃⟩ := Conn.exists_norm_phi_sub_phi_zero_le Conn.intervalIntegrable_gR1
  refine ⟨C₀ + C₁ + C₂ + C₃, by positivity, fun w hw => ?_⟩
  have hmono : ∀ c : ℝ, c ≤ C₀ + C₁ + C₂ + C₃ →
      2 * ‖w‖ * c ≤ 2 * ‖w‖ * (C₀ + C₁ + C₂ + C₃) :=
    fun c hc => mul_le_mul_of_nonneg_left hc (by positivity)
  have e0 := h₀ w hw
  have e1 := h₁ w hw
  have e2 := h₂ w hw
  have e3 := h₃ w hw
  rw [← besselI0C_eq_phi, besselI0C_zero] at e0
  rw [← besselI1C_eq_phi, besselI1C_zero, sub_zero] at e1
  rw [← besselRC_eq_phi] at e2
  rw [← besselR1C_eq_phi, besselR1C_zero, sub_zero] at e3
  exact ⟨e0.trans (hmono _ (by linarith)), e1.trans (hmono _ (by linarith)),
    e2.trans (hmono _ (by linarith)), e3.trans (hmono _ (by linarith))⟩

private theorem norm_le_norm_add_sub_add (a b c : ℂ) : ‖a‖ ≤ ‖a + b - c‖ + ‖b‖ + ‖c‖ := by
  have e : a = (a + b - c) - b + c := by ring
  calc ‖a‖ = ‖(a + b - c) - b + c‖ := congrArg _ e
    _ ≤ ‖(a + b - c) - b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖a + b - c‖ + ‖b‖ + ‖c‖ := by linarith [norm_sub_le (a + b - c) b]

/-- The left edge (blueprint 3.9, left): for `L ≥ L₁` and `|y| ≤ π`,
`|F(-L + iy)| ≥ L/2` and `|F₁(-L + iy)| ≤ 2e^L`. -/
theorem besselF_left_edge : ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ y : ℝ, |y| ≤ Real.pi →
    L / 2 ≤ ‖besselF (-L + y * I)‖ ∧ ‖besselF1 (-L + y * I)‖ ≤ 2 * Real.exp L := by
  obtain ⟨C, hC, hsmall⟩ := exists_norm_besselC_le
  obtain ⟨A, hA_def⟩ : ∃ A, |besselConst| = A := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B, ‖besselRC 0‖ = B := ⟨_, rfl⟩
  have hA : 0 ≤ A := hA_def ▸ abs_nonneg _
  have hB : 0 ≤ B := hB_def ▸ norm_nonneg _
  have hpi := Real.pi_pos
  have hK₁ : 0 ≤ A + 2 * B + 2 * C * (A + Real.pi) + 2 * C + 4 * C := by positivity
  have hK₂ : 0 ≤ 2 * C * (Real.pi + A) + 2 * C + 2 * C + 4 * C := by positivity
  refine ⟨2 * (A + 2 * B + 2 * C * (A + Real.pi) + 2 * C + 4 * C) +
      (2 * C * (Real.pi + A) + 2 * C + 2 * C + 4 * C) + 1, by linarith, fun L hL y hy => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hexpL := Real.add_one_le_exp L
  generalize hζ : (-(L : ℂ) + (y : ℂ) * I) = ζ
  have hζre : ζ.re = -L := by
    rw [← hζ]
    simp
  have hζn : ‖ζ‖ ≤ L + Real.pi := by
    rw [← hζ]
    calc ‖-(L : ℂ) + (y : ℂ) * I‖ ≤ ‖(-L : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = L + |y| := by simp [abs_of_nonneg hL0]
      _ ≤ L + Real.pi := by linarith
  obtain ⟨w, hw⟩ : ∃ w, cexp ζ = w := ⟨_, rfl⟩
  have hwn : ‖w‖ = Real.exp (-L) := by rw [← hw, Complex.norm_exp, hζre]
  have he1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hepos : 0 < Real.exp (-L) := Real.exp_pos _
  have hLe : L * Real.exp (-L) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos L)]
    linarith
  have hw1 : ‖w‖ ≤ 1 := hwn ▸ he1
  obtain ⟨hI0, hI1, hR, hR1⟩ := hsmall w hw1
  rw [hwn] at hI0 hI1 hR hR1
  have hnA : ‖(besselConst : ℂ)‖ = A := by
    rw [Complex.norm_real, Real.norm_eq_abs, hA_def]
  constructor
  · have hdecomp : besselF ζ = ((besselConst : ℂ) - 2 * besselRC 0 - ζ) +
        ((besselConst : ℂ) - ζ) * (besselI0C w - 1) - 2 * (besselRC w - besselRC 0) := by
      rw [besselF, hw]
      ring
    have h1 : L - A - 2 * B ≤ ‖(besselConst : ℂ) - 2 * besselRC 0 - ζ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      have hre : ((besselConst : ℂ) - 2 * besselRC 0 - ζ).re =
          besselConst - 2 * (besselRC 0).re + L := by
        simp [hζre]
      rw [hre]
      have h5 := neg_abs_le besselConst
      have h6 := Complex.re_le_norm (besselRC 0)
      rw [hA_def] at h5
      rw [hB_def] at h6
      linarith
    have h2 : ‖((besselConst : ℂ) - ζ) * (besselI0C w - 1)‖ ≤
        2 * C * (A + Real.pi) + 2 * C := by
      rw [norm_mul]
      have hn : ‖(besselConst : ℂ) - ζ‖ ≤ A + L + Real.pi := by
        have := norm_sub_le (besselConst : ℂ) ζ
        rw [hnA] at this
        linarith
      calc ‖(besselConst : ℂ) - ζ‖ * ‖besselI0C w - 1‖
          ≤ (A + L + Real.pi) * (2 * Real.exp (-L) * C) :=
            mul_le_mul hn hI0 (norm_nonneg _) (by positivity)
        _ = 2 * C * ((A + Real.pi) * Real.exp (-L)) + 2 * C * (L * Real.exp (-L)) := by ring
        _ ≤ 2 * C * ((A + Real.pi) * 1) + 2 * C * 1 := by gcongr
        _ = 2 * C * (A + Real.pi) + 2 * C := by ring
    have h3 : ‖2 * (besselRC w - besselRC 0)‖ ≤ 4 * C := by
      rw [norm_mul, Complex.norm_two]
      calc 2 * ‖besselRC w - besselRC 0‖ ≤ 2 * (2 * Real.exp (-L) * C) := by gcongr
        _ ≤ 2 * (2 * 1 * C) := by gcongr
        _ = 4 * C := by ring
    have h4 := norm_le_norm_add_sub_add ((besselConst : ℂ) - 2 * besselRC 0 - ζ)
      (((besselConst : ℂ) - ζ) * (besselI0C w - 1)) (2 * (besselRC w - besselRC 0))
    rw [← hdecomp] at h4
    linarith
  · have hdecomp : besselF1 ζ = (ζ - besselConst) * besselI1C w + cexp (-ζ) +
        cexp (-ζ) * (besselI0C w - 1) + 2 * besselR1C w := by
      rw [besselF1, hw]
      ring
    have hen : ‖cexp (-ζ)‖ = Real.exp L := by
      rw [Complex.norm_exp, Complex.neg_re, hζre, neg_neg]
    have h1 : ‖(ζ - besselConst) * besselI1C w‖ ≤ 2 * C * (Real.pi + A) + 2 * C := by
      rw [norm_mul]
      have hn : ‖ζ - (besselConst : ℂ)‖ ≤ L + Real.pi + A := by
        have := norm_sub_le ζ (besselConst : ℂ)
        rw [hnA] at this
        linarith
      calc ‖ζ - (besselConst : ℂ)‖ * ‖besselI1C w‖
          ≤ (L + Real.pi + A) * (2 * Real.exp (-L) * C) :=
            mul_le_mul hn hI1 (norm_nonneg _) (by positivity)
        _ = 2 * C * ((Real.pi + A) * Real.exp (-L)) + 2 * C * (L * Real.exp (-L)) := by ring
        _ ≤ 2 * C * ((Real.pi + A) * 1) + 2 * C * 1 := by gcongr
        _ = 2 * C * (Real.pi + A) + 2 * C := by ring
    have h2 : ‖cexp (-ζ) * (besselI0C w - 1)‖ ≤ 2 * C := by
      rw [norm_mul, hen]
      calc Real.exp L * ‖besselI0C w - 1‖ ≤ Real.exp L * (2 * Real.exp (-L) * C) := by gcongr
        _ = 2 * C * (Real.exp L * Real.exp (-L)) := by ring
        _ = 2 * C := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h3 : ‖2 * besselR1C w‖ ≤ 4 * C := by
      rw [norm_mul, Complex.norm_two]
      calc 2 * ‖besselR1C w‖ ≤ 2 * (2 * Real.exp (-L) * C) := by gcongr
        _ ≤ 2 * (2 * 1 * C) := by gcongr
        _ = 4 * C := by ring
    have h4 : ‖besselF1 ζ‖ ≤ ‖(ζ - besselConst) * besselI1C w‖ + ‖cexp (-ζ)‖ +
        ‖cexp (-ζ) * (besselI0C w - 1)‖ + ‖2 * besselR1C w‖ := by
      rw [hdecomp]
      exact norm_add₄_le
    rw [hen] at h4
    linarith

end LTSmallExp.Trace
